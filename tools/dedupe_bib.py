"""Move bibliography entries shared between files into bib/main.bib.

An entry moves to main.bib when its key appears in main.bib already or in
two or more chapter files. Chapter-file copies of keys that are then in
main.bib are removed. Prints what it moved and removed.
"""
import re
from pathlib import Path

BIB = Path(__file__).resolve().parent.parent / "bib"
ENTRY = re.compile(r"(?=^@)", re.M)
KEY = re.compile(r"@\w+\{([^,]+),")


def entries(text):
    out = []
    for e in ENTRY.split(text):
        m = KEY.match(e)
        if m:
            out.append((m.group(1).strip(), e.strip()))
    return out


main_path = BIB / "main.bib"
main = entries(main_path.read_text())
main_keys = {k for k, _ in main}
chapter_files = sorted(p for p in BIB.glob("*.bib") if p.name != "main.bib")
seen = {}
for p in chapter_files:
    for k, e in entries(p.read_text()):
        seen.setdefault(k, []).append((p, e))
shared = {k for k, v in seen.items() if len(v) > 1 or k in main_keys}
added = []
for k in sorted(shared - main_keys):
    main.append((k, seen[k][0][1]))
    added.append(k)
main_path.write_text("\n\n".join(e for _, e in main) + "\n")
for p in chapter_files:
    kept = [(k, e) for k, e in entries(p.read_text()) if k not in shared]
    removed = [k for k, _ in entries(p.read_text()) if k in shared]
    p.write_text("\n\n".join(e for _, e in kept) + ("\n" if kept else ""))
    if removed:
        print(f"{p.name}: removed {', '.join(removed)}")
print("added to main.bib:", ", ".join(added) or "nothing")
