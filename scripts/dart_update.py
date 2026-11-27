"""Collect periodic OpenDART financial statements into data/dart."""
import argparse
import datetime as dt
import http.client
import io
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
import zipfile

STOCKS = {
    "005930": "삼성전자",
    "000660": "SK하이닉스",
    "064760": "티씨케이",
    "166090": "하나머티리얼즈",
    "058470": "리노공업",
    "222800": "심텍",
    "353200": "대덕전자",
    "009150": "삼성전기"
}

ALIASES = {
    "005935": "005930"
}

ACCOUNT_IDS = {
    "Revenue",
    "CostOfSales",
    "GrossProfit",
    "SellingGeneralAdministrativeExpense",
    "OperatingIncomeLoss",
    "ProfitLossBeforeTax",
    "ProfitLoss",
    "ProfitLossAttributableToOwnersOfParent",
    "BasicEarningsLossPerShare",
    "DilutedEarningsLossPerShare",
    "Assets",
    "Liabilities",
    "Equity",
    "EquityAttributableToOwnersOfParent",
    "CurrentAssets",
    "CurrentLiabilities",
    "NoncurrentAssets",
    "NoncurrentLiabilities",
    "CashAndCashEquivalents",
    "Inventories",
    "TradeAndOtherCurrentReceivables",
    "TradeReceivables",
    "PropertyPlantAndEquipment",
    "IntangibleAssetsOtherThanGoodwill",
    "Goodwill",
    "ShorttermBorrowings",
    "LongtermBorrowings",
    "BondsIssued",
    "RetainedEarnings",
    "CashFlowsFromUsedInOperatingActivities",
    "CashFlowsFromUsedInInvestingActivities",
    "CashFlowsFromUsedInFinancingActivities",
    "PurchaseOfPropertyPlantAndEquipment",
    "PurchaseOfIntangibleAssets",
    "DepreciationExpense",
    "AmortisationExpense",
    "FinanceIncome",
    "FinanceCosts",
    "IncomeTaxExpenseContinuingOperations"
}

ACCOUNT_NAMES = {
    "매출",
    "매출액",
    "수익",
    "영업수익",
    "매출원가",
    "매출총이익",
    "매출총손익",
    "판매비와관리비",
    "판매비및관리비",
    "영업이익",
    "영업손익",
    "영업이익(손실)",
    "법인세비용차감전순이익",
    "법인세비용차감전순손익",
    "법인세비용차감전계속사업이익",
    "당기순이익",
    "당기순손익",
    "당기순이익(손실)",
    "분기순이익",
    "반기순이익",
    "지배기업소유주지분순이익",
    "지배기업의소유주에게귀속되는당기순이익",
    "지배기업의소유주에게귀속되는당기순이익(손실)",
    "지배기업소유주지분",
    "지배기업의소유주에게귀속되는자본",
    "기본주당이익",
    "기본주당순이익",
    "희석주당이익",
    "희석주당순이익",
    "자산총계",
    "부채총계",
    "자본총계",
    "유동자산",
    "비유동자산",
    "유동부채",
    "비유동부채",
    "현금및현금성자산",
    "현금및현금성자산의증가",
    "단기금융상품",
    "단기금융자산",
    "재고자산",
    "매출채권",
    "매출채권및기타채권",
    "유형자산",
    "무형자산",
    "영업권",
    "단기차입금",
    "장기차입금",
    "유동성장기부채",
    "사채",
    "이익잉여금",
    "영업활동현금흐름",
    "영업활동으로인한현금흐름",
    "투자활동현금흐름",
    "투자활동으로인한현금흐름",
    "재무활동현금흐름",
    "재무활동으로인한현금흐름",
    "유형자산의취득",
    "유형자산취득",
    "무형자산의취득",
    "무형자산취득",
    "감가상각비",
    "무형자산상각비",
    "금융수익",
    "금융비용",
    "법인세비용"
}

KEEP_FIELDS = [
    "sj_div",
    "account_id",
    "account_nm",
    "account_detail",
    "thstrm_nm",
    "thstrm_amount",
    "thstrm_add_amount",
    "frmtrm_nm",
    "frmtrm_amount",
    "frmtrm_q_nm",
    "frmtrm_q_amount",
    "frmtrm_add_amount",
    "bfefrmtrm_nm",
    "bfefrmtrm_amount",
    "currency",
    "ord"
]


# OpenDART's own company profile example and the repository's dart-test use this ID.
# Other companies are matched automatically against the corporation code archive.
KNOWN_CODES = {"005930": {"corp_code": "00126380", "corp_name": "삼성전자"}}

# SK hynix 2017 Q1: the amendment changes only directors' and auditors' remuneration.
# https://dart.fss.or.kr/dsaf001/main.do?rcpNo=20170814002171
REVIEWED_NONFINANCIAL_AMENDMENTS = {"20170814002171": "20170515003473"}

KST = dt.timezone(dt.timedelta(hours=9))
REPORTS = {
    ("분기보고서", "03"): ("Q1", "11013"),
    ("반기보고서", "06"): ("Q2", "11012"),
    ("분기보고서", "09"): ("Q3", "11014"),
    ("사업보고서", "12"): ("FY", "11011"),
}
COMPANY_FIELDS = ("corp_name", "corp_name_eng", "stock_code", "induty_code",
                  "est_dt", "acc_mt", "hm_url")
FILING_TITLE = re.compile(
    r"(?:\[기재정정\]\s*)?(사업보고서|반기보고서|분기보고서)\s*\((\d{4})\.(\d{2})\)"
)


class CollectionError(Exception):
    pass


class StopRun(CollectionError):
    pass


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def request_timed_out(signum, frame):
    raise TimeoutError("OpenDART request exceeded its total time budget")


class Dart:
    def __init__(self, key, deadline):
        self.key = key
        self.deadline = deadline
        self.opener = urllib.request.build_opener(NoRedirect())
        self.calls = 0
        self.failures = 0

    def request(self, endpoint, **params):
        query = urllib.parse.urlencode({"crtfc_key": self.key, **params})
        request = urllib.request.Request(
            "https://opendart.fss.or.kr/api/" + endpoint + "?" + query,
            headers={"Accept": "*/*", "User-Agent": "Personal-DART-Collector/2.0"},
        )
        context = " ".join(f"{key}={value}" for key, value in params.items()
                           if key in {"corp_code", "bsns_year", "reprt_code", "fs_div", "page_no"})
        archive = endpoint == "corpCode.xml"
        attempts = 1 if archive else 3
        for attempt in range(1, attempts + 1):
            remaining = self.deadline - time.monotonic()
            if remaining <= 0:
                raise StopRun("Time budget reached. Re-run to resume.")
            self.calls += 1
            print(f"GET {endpoint} {context} (attempt {attempt})")
            limit = min(60 if archive else 20, remaining)
            # GitHub's Linux runner supports a wall-clock deadline across headers and body.
            if hasattr(signal, "ITIMER_REAL"):
                signal.signal(signal.SIGALRM, request_timed_out)
                signal.setitimer(signal.ITIMER_REAL, limit)
            try:
                with self.opener.open(request, timeout=min(10, limit)) as response:
                    if archive:
                        print("Corporation code response headers received; reading ZIP")
                    body = response.read(20_000_001)
                    if len(body) > 20_000_000:
                        raise CollectionError(f"{endpoint}: response exceeds size limit")
                self.failures = 0
                time.sleep(0.20)
                return body
            except urllib.error.HTTPError as exc:
                with exc:
                    reason = f"HTTP {exc.code}"
                if exc.code in {301, 302, 303, 307, 308, 401, 403}:
                    raise StopRun(f"{endpoint}: {reason}") from None
                if exc.code not in {408, 429, 500, 502, 503, 504}:
                    raise CollectionError(f"{endpoint}: {reason}") from None
            except (OSError, http.client.HTTPException) as exc:
                reason = type(exc).__name__
            finally:
                if hasattr(signal, "ITIMER_REAL"):
                    signal.setitimer(signal.ITIMER_REAL, 0)
            print(f"{endpoint}: {reason}")
            if attempt < attempts:
                time.sleep(2 ** (attempt - 1))
        self.failures += 1
        if self.failures >= 3:
            raise StopRun("Three consecutive requests exhausted retries.")
        raise CollectionError(f"{endpoint}: retries exhausted ({reason})")

    def json(self, endpoint, **params):
        try:
            result = json.loads(self.request(endpoint, **params))
        except (ValueError, UnicodeError):
            raise CollectionError(f"{endpoint}: invalid JSON") from None
        if not isinstance(result, dict):
            raise CollectionError(f"{endpoint}: invalid payload")
        status = result.get("status")
        if status in {"010", "011", "012", "020", "800", "901"}:
            raise StopRun(f"{endpoint}: DART status {status}")
        if status not in {"000", "013"}:
            safe_status = status if isinstance(status, str) and re.fullmatch(r"\d{3}", status) else "unknown"
            raise CollectionError(f"{endpoint}: DART status {safe_status}")
        return result


def load_json(path, default):
    if not path.exists():
        return default
    result = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(result, dict):
        raise CollectionError(f"Invalid existing database file: {path}")
    return result


def save_json(path, value):
    if load_json(path, None) == value:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(value, ensure_ascii=False, sort_keys=True,
                                    separators=(",", ":")) + "\n", encoding="utf-8")
    temporary.replace(path)


def recent_filing_codes(api, mapping, targets, today):
    # Search around the latest regular filing deadline for December year-end issuers.
    deadlines = [dt.date(year, month, day)
                 for year in (today.year - 1, today.year)
                 for month, day in ((3, 31), (5, 15), (8, 14), (11, 14))]
    deadline = max(day for day in deadlines if day <= today)
    start = deadline - dt.timedelta(days=10)
    end = min(today, deadline + dt.timedelta(days=4))
    for page in range(1, 21):
        result = api.json("list.json", bgn_de=start.strftime("%Y%m%d"),
                          end_de=end.strftime("%Y%m%d"), pblntf_ty="A",
                          last_reprt_at="Y", sort="date", sort_mth="desc",
                          page_no=page, page_count=100)
        if result["status"] == "013":
            break
        for row in result["list"]:
            symbol = (row.get("stock_code") or "").strip()
            corp_code = (row.get("corp_code") or "").strip()
            if symbol in STOCKS and re.fullmatch(r"\d{8}", corp_code):
                if symbol not in mapping:
                    print(f"Matched {symbol} using the OpenDART disclosure list")
                mapping.setdefault(symbol, {"corp_code": corp_code, "corp_name": row.get("corp_name")})
        if set(targets) <= mapping.keys() or page >= result["total_page"]:
            break


def corp_mapping(api, mapping, targets, today):
    missing = set(targets) - mapping.keys()
    if not missing:
        return mapping
    try:
        raw = api.request("corpCode.xml")
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            xml = ET.fromstring(archive.read("CORPCODE.xml"))
    except StopRun:
        raise
    except (CollectionError, zipfile.BadZipFile, KeyError, ET.ParseError):
        print("Corporation code archive unavailable; scanning recent periodic disclosures")
        recent_filing_codes(api, mapping, missing, today)
        return mapping
    # Cache codes for the watchlist so adding an existing target needs no extra download.
    for item in xml.findall("list"):
        symbol = (item.findtext("stock_code") or "").strip()
        corp_code = (item.findtext("corp_code") or "").strip()
        if symbol in STOCKS and re.fullmatch(r"\d{8}", corp_code):
            mapping[symbol] = {"corp_code": corp_code, "corp_name": item.findtext("corp_name")}
    return mapping


def get_disclosures(api, corp_code, first_year, today):
    filings = {}
    page = 1
    while True:
        result = api.json("list.json", corp_code=corp_code, bgn_de=f"{first_year}0101",
                          end_de=today.strftime("%Y%m%d"), pblntf_ty="A",
                          last_reprt_at="N", sort="date", sort_mth="desc",
                          page_no=page, page_count=100)
        if result["status"] == "013":
            return filings
        rows = result.get("list")
        if not isinstance(rows, list) or not rows:
            raise CollectionError("Missing disclosure rows")
        for row in rows:
            title = row.get("report_nm", "").strip()
            match = FILING_TITLE.fullmatch(title)
            if not match:
                continue
            kind, year_text, month = match.groups()
            year = int(year_text)
            report = REPORTS.get((kind, month))
            if not report or not first_year <= year <= today.year:
                continue
            quarter, report_code = report
            receipt = row.get("rcept_no", "")
            if not re.fullmatch(r"\d{14}", receipt):
                raise CollectionError("Invalid disclosure receipt")
            label = f"{year}-{quarter}"
            if receipt > filings.get(label, {}).get("filing_id", ""):
                filings[label] = {
                    "year": year, "quarter": quarter, "report_code": report_code,
                    "filing_id": receipt, "filing_date": row.get("rcept_dt"),
                    "filing_name": title,
                }
        total = result.get("total_page")
        if not isinstance(total, int) or not page <= total <= 1000:
            raise CollectionError("Invalid disclosure pagination")
        if page == total:
            return filings
        page += 1


def important_account(record):
    identifier = re.sub(r"^(?:ifrs-full_|ifrs_|dart_)", "", record.get("account_id") or "")
    name = re.sub(r"\s+", "", record.get("account_nm") or "")
    return identifier in ACCOUNT_IDS or name in ACCOUNT_NAMES


def get_financial(api, corp_code, filing, previous):
    for division in ("CFS", "OFS"):
        if division == "OFS" and previous.get("fs_div") == "CFS":
            break
        result = api.json("fnlttSinglAcntAll.json", corp_code=corp_code,
                          bsns_year=filing["year"], reprt_code=filing["report_code"],
                          fs_div=division)
        if result["status"] == "013":
            continue
        rows = result.get("list")
        if not isinstance(rows, list) or not rows:
            raise CollectionError("Missing financial rows")
        receipt = rows[0].get("rcept_no", "")
        if not re.fullmatch(r"\d{14}", receipt) or any(row.get("rcept_no") != receipt for row in rows):
            raise CollectionError("Invalid or inconsistent financial receipt")
        if receipt < filing["filing_id"] and (
            filing["filing_name"].startswith("[기재정정]") or previous.get("filing_id")
        ):
            if REVIEWED_NONFINANCIAL_AMENDMENTS.get(filing["filing_id"]) != receipt:
                raise CollectionError(
                    f"Financial receipt {receipt} precedes filing {filing['filing_id']}"
                )
            print(f"Verified non-financial amendment {filing['filing_id']}; using financial receipt {receipt}")
        records = [
            {key: row[key] for key in KEEP_FIELDS if row.get(key) not in (None, "")}
            for row in rows if important_account(row)
        ]
        if not records:
            raise CollectionError("No matching financial accounts")
        return {**filing, "fs_div": division, "rcept_no": receipt, "records": records}
    raise CollectionError("Financial statements unavailable")


def save_samsung_annual_summary(output, company):
    if company["symbol"] != "005930":
        return
    rows = []
    for year in range(2021, 2026):
        report = company["financial"].get(f"{year}-FY", {})
        if report.get("fs_div") != "CFS":
            return
        amounts = {}
        for statement in ("IS", "CIS"):
            for record in report["records"]:
                if record.get("sj_div") != statement:
                    continue
                account = re.sub(r"^(?:ifrs-full_|ifrs_|dart_)", "", record.get("account_id") or "")
                amount = record.get("thstrm_amount", "")
                if (account in {"Revenue", "OperatingIncomeLoss", "GrossProfit"}
                        and record.get("currency") == "KRW" and re.fullmatch(r"-?\d+", amount)):
                    amounts.setdefault(account, int(amount))
        if len(amounts) != 3:
            return
        rows.append({
            "year": year,
            "revenue": amounts["Revenue"],
            "operatingProfit": amounts["OperatingIncomeLoss"],
            "grossProfit": amounts["GrossProfit"],
            "filingDate": report["filing_date"],
            "filingId": report["filing_id"],
        })
    save_json(output / "summary" / "005930-annual.json", {
        "symbol": "005930", "source": "OpenDART", "currency": "KRW", "basis": "CFS", "rows": rows,
    })


class Database:
    def __init__(self, output, publish):
        self.output = output
        self.publish = publish
        self.mapping = load_json(output / "corp-mapping.json", {})
        self.index = load_json(output / "index.json", {
            "schemaVersion": 1, "source": "OpenDART", "aliases": ALIASES, "companies": [],
        })

    def checkpoint(self, result):
        path = self.output / f"{result['symbol']}.json"
        old = load_json(path, {})
        if {k: v for k, v in old.items() if k != "updatedAt"} == result:
            return
        saved = {**result, "updatedAt": dt.datetime.now(KST).isoformat(timespec="seconds")}
        entry = {key: saved[key] for key in ("symbol", "name", "corp_code", "updatedAt")}
        entry.update(file=path.name, reports=len(saved["financial"]))
        entries = {item["symbol"]: item for item in self.index["companies"]}
        entries[result["symbol"]] = entry
        self.index["companies"] = [entries[symbol] for symbol in sorted(entries)]
        self.index["aliases"] = {**self.index.get("aliases", {}), **ALIASES}
        save_json(path, saved)
        save_samsung_annual_summary(self.output, saved)
        save_json(self.output / "corp-mapping.json", self.mapping)
        save_json(self.output / "index.json", self.index)
        if self.publish:
            subprocess.run(["git", "add", "--", str(self.output)], check=True, timeout=30)
            subprocess.run(["git", "commit", "-m", f"Update OpenDART data for {result['symbol']}"],
                           check=True, timeout=30)
            subprocess.run(["git", "push", "origin", "HEAD:refs/heads/main"],
                           check=True, timeout=60)
        print(f"Checkpoint {path.name}: {entry['reports']} reports, {path.stat().st_size} bytes")


def collect_company(api, db, symbol, first_year, today, full_refresh):
    corp_code = db.mapping[symbol]["corp_code"]
    old = load_json(db.output / f"{symbol}.json", {})
    if old and (old.get("schemaVersion") != 1 or old.get("corp_code") != corp_code
                or not isinstance(old.get("financial"), dict)):
        raise CollectionError("Existing company file has incompatible metadata")
    company = old.get("company", {})
    if not company or full_refresh:
        info = api.json("company.json", corp_code=corp_code)
        if info["status"] != "000":
            raise CollectionError("Company profile unavailable")
        if info.get("stock_code") != symbol:
            raise CollectionError("Company profile stock code does not match the target")
        company = {key: info.get(key) for key in COMPANY_FIELDS}
    if company.get("acc_mt") != "12":
        raise CollectionError("Only December fiscal year ends are supported")
    filings = get_disclosures(api, corp_code, first_year, today)
    if not filings:
        raise CollectionError("No periodic filings found")
    financial = dict(old.get("financial", {}))
    result = {**old, "schemaVersion": 1, "symbol": symbol, "name": STOCKS[symbol],
              "corp_code": corp_code, "source": "OpenDART", "company": company,
              "financial": financial}
    result.pop("updatedAt", None)
    errors = updated = skipped = pending = 0
    try:
        for label, filing in sorted(filings.items(), reverse=True):
            previous = financial.get(label, {})
            previous_id = previous.get("filing_id", "")
            if previous_id > filing["filing_id"] or (
                previous_id == filing["filing_id"] and not full_refresh
            ):
                skipped += 1
                continue
            try:
                report = get_financial(api, corp_code, filing, previous)
            except StopRun:
                raise
            except CollectionError as exc:
                print(f"{symbol} {label} FAILED: {exc}")
                errors += 1
                continue
            if report != previous:
                financial[label] = report
                updated += 1
                pending += 1
            print(f"{symbol} {label}: {report['fs_div']}, {len(report['records'])} accounts")
            if pending >= 10:
                db.checkpoint(result)
                pending = 0
        if not errors and all(label in financial for label in filings):
            result["financial"] = {
                label: value for label, value in financial.items() if int(label[:4]) >= first_year
            }
    finally:
        # A failed request leaves earlier good reports intact.
        if pending or (financial and not errors and updated == 0):
            db.checkpoint(result)
        elif updated and result["financial"] != financial:
            db.checkpoint(result)
    print(f"{symbol}: {len(filings)} filings, {updated} updated, {skipped} skipped, {errors} errors")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--symbols", default="", help="Comma or space separated stock codes")
    parser.add_argument("--full-refresh", action="store_true")
    parser.add_argument("--publish", action="store_true", help="Commit checkpoints to main")
    parser.add_argument("--output", type=Path, default=Path("data/dart"))
    args = parser.parse_args()
    symbols = re.split(r"[\s,]+", args.symbols.strip()) if args.symbols.strip() else list(STOCKS)
    targets = list(dict.fromkeys(ALIASES.get(symbol, symbol) for symbol in symbols))
    if any(symbol not in STOCKS for symbol in targets):
        parser.error("Select stock codes from the watchlist")
    key = os.environ.get("DART_API_KEY", "").strip()
    if not re.fullmatch(r"[a-fA-F0-9]{40}", key):
        parser.error("DART_API_KEY is missing or invalid")
    today = dt.datetime.now(KST).date()
    api = Dart(key, time.monotonic() + 23 * 60)
    errors = 0
    try:
        db = Database(args.output, args.publish)
        db.mapping.update({symbol: KNOWN_CODES[symbol] for symbol in targets
                           if symbol in KNOWN_CODES and symbol not in db.mapping})
        # Finish companies with known IDs before any bulk archive download.
        ordered_targets = sorted(targets, key=lambda symbol: symbol not in db.mapping)
        missing = [symbol for symbol in ordered_targets if symbol not in db.mapping]
        for symbol in ordered_targets:
            if time.monotonic() >= api.deadline:
                raise StopRun("Time budget reached. Re-run to resume.")
            if symbol in missing:
                db.mapping = corp_mapping(api, db.mapping, missing, today)
                missing = []
            print(f"Collecting {symbol} {STOCKS[symbol]}")
            try:
                if symbol not in db.mapping:
                    raise CollectionError("Corporation code not found")
                errors += collect_company(api, db, symbol, today.year - 9, today, args.full_refresh)
            except StopRun:
                raise
            except CollectionError as exc:
                print(f"{symbol} FAILED: {exc}")
                errors += 1
    except (CollectionError, subprocess.SubprocessError) as exc:
        print(f"Stopped: {exc}")
        errors += 1
    finally:
        print(f"Summary: {len(targets)} selected companies, {api.calls} HTTP attempts, {errors} errors")
    return int(bool(errors))


if __name__ == "__main__":
    raise SystemExit(main())
