"""Check release documentation links, source-line citations and Lean review commands."""
import argparse
from functools import lru_cache
from pathlib import Path
import re
import subprocess
import unicodedata
from urllib.parse import unquote, urlsplit


LINK = re.compile(r"""]\(\s*(?:<([^>]+)>|([^\s()]+))(?:\s+["'][^)]*["'])?\s*\)""")
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})")
LINES = re.compile(r"L([0-9]+)(?:-L([0-9]+))?")


def public_documents(root):
    guides = sorted((root / "docs").rglob("*.md"))
    entries = sorted(root.glob("README*.md"))
    entries.extend(sorted((root / "lean").glob("README*.md")))
    return [p for p in entries + guides if p.is_file()]


def links(document):
    fence = None
    for number, line in enumerate(document.read_text(encoding="utf-8").splitlines(), 1):
        marker = FENCE.match(line)
        if marker:
            token = marker[1]
            if fence is None:
                fence = token
            elif token[0] == fence[0] and len(token) >= len(fence) and line[marker.end():].strip() == "":
                fence = None
            continue
        if fence is None:
            for match in LINK.finditer(line):
                yield number, match[1] or match[2]


@lru_cache(maxsize=None)
def source_length(path):
    return len(path.read_text(encoding="utf-8").splitlines())


@lru_cache(maxsize=None)
def paper_pages(pdf):
    text = subprocess.check_output(
        ["pdftotext", "-layout", "-enc", "UTF-8", str(pdf), "-"], encoding="utf-8"
    )
    return unicodedata.normalize("NFKC", text).rstrip("\f").split("\f")


def check_link(root, document, url):
    parsed = urlsplit(url)
    if parsed.scheme or parsed.netloc:
        return
    rel = unquote(parsed.path)
    path = (document.parent / rel).resolve() if rel else document
    try:
        path.relative_to(root)
    except ValueError:
        return "path leaves the repository"
    if not path.exists():
        return "target is missing"
    fragment = unquote(parsed.fragment)
    if path.suffix == ".pdf" and fragment:
        match = re.fullmatch(r"page=([1-9][0-9]*)", fragment)
        if not match or int(match[1]) > len(paper_pages(path)):
            return "invalid PDF page"
    span = LINES.fullmatch(fragment)
    if span:
        if not path.is_file():
            return "line anchor points to a directory"
        lo, hi = int(span[1]), int(span[2] or span[1])
        if not 1 <= lo <= hi <= source_length(path):
            return f"line anchor falls outside lines 1–{source_length(path)}"



def review_commands(document):
    # Review commands in the guides ask Lean for the names audited by PaperClaims.
    command = re.compile(r"^\s*#(?:check|print axioms)\s+(Multiflow\.[A-Za-z0-9_.]+)\s*$")
    for number, line in enumerate(document.read_text(encoding="utf-8").splitlines(), 1):
        match = command.match(line)
        if match:
            yield number, match[1]


def lean_sessions(document):
    """Lean input passed to the interpreter by the shell examples."""
    return re.findall(r"<<'LEAN'\n(.*?)^LEAN$", document.read_text(encoding="utf-8"), re.M | re.S)


def check_walkthrough(document):
    text = document.read_text(encoding="utf-8")
    blocks = list(re.finditer(r"^```lean\n(.*?)\n```$", text, re.M | re.S))
    if not blocks:
        raise ValueError(f"{document.name}: missing Lean excerpts")
    for block in blocks:
        citation = text[:block.start()].rstrip().splitlines()[-1]
        ref = re.search(r"\]\(([^()#]+\.lean)#L(\d+)-L(\d+)\)$", citation)
        if not ref:
            raise ValueError(f"{document.name}: each Lean excerpt needs a source line range")
        source = (document.parent / ref[1]).read_text(encoding="utf-8").splitlines()
        excerpt = source[int(ref[2]) - 1:int(ref[3])]
        if block[1].splitlines() != excerpt:
            raise ValueError(f"{document.name}: excerpt differs from {ref[1]}#L{ref[2]}-L{ref[3]}")
    return len(blocks)


def check_index(document, pdf):
    heading = re.compile(r"^[ \t]*(?:Theorem|Lemma|Corollary|Definition|Proposition|Remark) "
                         r"([A-Z0-9]+\.\d+) \(", re.M)
    expected = [(number, f"../paper/pdf/{pdf.name}#page={page}")
                for page, body in enumerate(paper_pages(pdf), 1) for number in heading.findall(body)]
    if not expected:
        raise ValueError("No numbered statements found in the English paper")
    rows = re.findall(r"^\| \[((?:\d+|[A-Z])\.\d+)\s+[^\]]+\]\(([^)]+)\)",
                      document.read_text(encoding="utf-8"), re.M)
    if rows != expected:
        missing = [r for r in expected if r not in rows]
        extra = [r for r in rows if r not in expected]
        raise ValueError(f"{document.name}: numbered rows differ in content or order. Missing {missing}, extra {extra}")
    return len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--run-lean-examples", action="store_true",
                        help="run the documented Lean queries after lake build")
    args = parser.parse_args()
    root = args.root.resolve()
    documents = public_documents(root)
    entry = (root / "lean/PaperClaims.lean").read_text(encoding="utf-8")
    audited = set(re.findall(r"``(Multiflow\.[A-Za-z0-9_.]+)", entry))
    errors = []
    count = 0
    commands = 0
    for document in documents:
        for line, url in links(document):
            count += 1
            error = check_link(root, document, url)
            if error:
                errors.append(f"{document.relative_to(root)}:{line}: {url} ({error})")
        for line, name in review_commands(document):
            commands += 1
            if name not in audited:
                errors.append(f"{document.relative_to(root)}:{line}: {name} is absent from the paper axiom audit")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Checked {count} Markdown links and {commands} references to PaperClaims audit entries in {len(documents)} guides.")
    for lang, suffix in (("en", ".md"), ("zh", ".zh-CN.md")):
        quotes = check_walkthrough(root / "docs" / ("MAIN_THEOREM" + suffix))
        statements = check_index(root / "docs" / ("LEMMA_INDEX" + suffix), root / "paper/pdf/multiflow-en.pdf")
        print(f"{lang}: {quotes} exact Lean excerpts and {statements} numbered paper statements match their sources.")
    english = lean_sessions(root / "docs/VERIFY.md")
    if not english or english != lean_sessions(root / "docs/VERIFY.zh-CN.md"):
        raise ValueError("The two verification guides must run the same Lean examples")
    if args.run_lean_examples:
        for source in english:
            subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, input=source,
                           text=True, check=True)
        print(f"Ran all {len(english)} Lean examples from the verification guides.")


if __name__ == "__main__":
    main()
