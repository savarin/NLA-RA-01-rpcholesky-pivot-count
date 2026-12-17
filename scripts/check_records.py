#!/usr/bin/env python3
"""Check that a result repository's records follow the template's standard.

Usage, from the repository root:   uv run scripts/check_records.py [another repository to check]

It checks the layout (allowed folders, one Comparator configuration, review names) and the README: the title, the
opening paragraph's catalog sentence, the six sections and their fixed sentences, the counts against the files, and
that nothing a Verification run covers has changed since its commit (this script and record_run.py are not covered:
they check and record, and decide nothing about the proof). It prints one line per check and exits 1 if any
fails. In the template itself (title `# math`) the catalog checks are skipped. A formalization of a published
theorem (a folder name with no catalog ID) has no paper/, a Source row and source table in place of the paper's, and
"Attribution and audience" in place of "Novelty and audience".
"""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
CATALOGS = {"NLA": "OpenProblemsInNLA"}
SECTIONS = ["Status", "Main results", "How to check it", "Verification", "Novelty and audience", "License"]
TOP = {".github", ".gitignore", "BLUEPRINT.md", "comparator.json", "formalization.yaml", "lake-manifest.json",
       "lakefile.toml", "lean-toolchain", "lean", "LICENSE", "paper", "README.md", "reviews", "scripts",
       "TEMPLATE.md", "verification", "certificates"}
PAPER = {"README.md", "paper.tex", "paper.pdf", "refs.bib", "style.sty", "figures"}
SCRIPTS = {"build.py", "check_boundary.py", "check_records.py", "negative_control.sh", "negative-control.json",
           "record_run.py", "run_comparator.sh", "checks"}
KINDS = "referee|mathematics-check|reader-test|statement-review|lean-review|records-audit"
REVIEW = re.compile(rf"^\d{{4}}-\d{{2}}-\d{{2}}-(ai|human)-({KINDS})(-(\d+|round-one))?(\.md)?$")
COMMANDS = ["lake exe cache get && lake build", "uv run scripts/check_boundary.py", "bash scripts/run_comparator.sh",
            "bash scripts/negative_control.sh"]
COVERED = ["lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "comparator.json", "scripts",
           "certificates"]
NUMBERS = "zero one two three four five six seven eight nine ten eleven twelve".split()
LINKS = {
    "paper_tail_this": "AI checks only; the last read this revision: [reviews/](reviews/README.md)",
    "statement": "; imports only Mathlib; the boundary check passes",
    "proof": "proved, using only the three standard axioms; [BLUEPRINT.md](BLUEPRINT.md) maps each paper step",
    "proof_formal": "proved, using only the three standard axioms; [BLUEPRINT.md](BLUEPRINT.md) maps each source step",
    "supporting": "Supporting facts have files of their own, listed in [BLUEPRINT.md](BLUEPRINT.md).",
    "checks": "[scripts/checks/](scripts/checks/README.md).",
    "verification": "Each check on record, with its revision and date; full records in [verification/](verification/).",
    "license": "Apache-2.0; see [LICENSE](LICENSE).",
}

failures = []


def check(ok, what):
    print(("ok    " if ok else "FAIL  ") + what)
    if not ok:
        failures.append(what)


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True)


def tracked():
    out = git("ls-files")
    if out.returncode:
        return [str(p.relative_to(ROOT)) for p in ROOT.rglob("*") if p.is_file() and ".lake" not in p.parts]
    return out.stdout.split()


def strip_comments(text):
    return re.sub(r"<!--.*?-->", "", text, flags=re.S)


def lean_code_lines(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        else:
            if not depth or text[i] == "\n":
                out.append(text[i])
            i += 1
    return sum(1 for line in "".join(out).splitlines() if line.strip() and not line.strip().startswith("--"))


def table(section, header):
    lines = section.splitlines()
    for k, line in enumerate(lines):
        if line.strip() == header:
            rows = []
            for row in lines[k + 2:]:
                if not row.startswith("|"):
                    break
                rows.append([c.strip() for c in row.strip().strip("|").split("|")])
            return rows
    return None


def yaml_folded(text, parent, key):
    """The folded value of `key:` inside the top-level block `parent:`, without a YAML library."""
    lines, inside, value, indent = text.splitlines(), False, None, None
    for line in lines:
        if not line.startswith(" ") and line.strip():
            inside = line.startswith(parent + ":")
            if value is not None:
                break
            continue
        if not inside:
            continue
        if value is None:
            m = re.match(rf"^(\s+){key}:\s*(>-|>|\|)?\s*(.*)$", line)
            if m:
                indent, value = len(m.group(1)), [m.group(3).strip('"')] if m.group(3) else []
            continue
        if line.strip() and len(line) - len(line.lstrip()) <= indent:
            break
        value.append(line.strip())
    return " ".join(v for v in (value or []) if v)


def layout(files, template, formal=False):
    tops = {f.split("/")[0] for f in files}
    check(tops <= TOP, f"top-level entries are the template's: extra {sorted(tops - TOP) or 'none'}")
    configs = [f for f in files if "/" not in f and f.startswith("comparator") and f.endswith(".json")]
    check(configs == ["comparator.json"], f"one Comparator configuration: {configs}")
    if formal:
        check("paper" not in tops, "no paper/: the theorem's source is published")
    paper = {f.split("/")[1] for f in files if f.startswith("paper/")}
    check(paper <= PAPER, f"paper/ holds only the paper: extra {sorted(paper - PAPER) or 'none'}")
    listed = (ROOT / "scripts/checks/README.md").read_text() if (ROOT / "scripts/checks/README.md").exists() else ""
    extra = {f.split("/")[1] for f in files if f.startswith("scripts/") and f.count("/") >= 1} - SCRIPTS
    unlisted = sorted(e for e in extra if e not in listed)
    check(not unlisted, f"extra files in scripts/ are named in scripts/checks/README.md: unlisted {unlisted or 'none'}")
    checks = {f.split("/")[2] for f in files if f.startswith("scripts/checks/") and f.count("/") >= 2} - {"README.md"}
    unlisted = sorted(c for c in checks if c not in listed)
    check(not unlisted, f"every file in scripts/checks/ has a line in its README: unlisted {unlisted or 'none'}")
    top = {f.split("/")[1] for f in files if f.startswith("reviews/") and f.count("/") == 1} - {"README.md"}
    folders = {f.split("/")[1] for f in files if f.startswith("reviews/") and f.count("/") >= 2} - {"revisions"}
    bad = sorted(n for n in top if not (n.endswith(".md") and REVIEW.match(n)))
    bad += sorted(n + "/" for n in folders if n.endswith(".md") or not REVIEW.match(n))
    check(not bad, f"reviews/ holds README.md, revisions/ and <date>-ai-<kind>[-<n>] reviews: {bad or 'all do'}")
    orphans = sorted(n for n in folders if REVIEW.match(n) and n + ".md" not in top)
    check(not orphans, f"every review folder has its review: {orphans or 'all do'}")
    if not template:
        check(any(f.startswith("verification/") for f in files), "verification/ holds the run records")


def readme(text, files, template, ident, catalog, formal=False):
    config = json.loads((ROOT / "comparator.json").read_text())
    names = config["theorem_names"]
    body = strip_comments(text)
    title = body.splitlines()[0]
    if template:
        check(title == "# math", "title of the template")
    elif formal:
        check(title.startswith("# ") and len(title) > 2, "title names the theorem")
    else:
        check(title.startswith(f"# {ident}: "), f"title reads `# {ident}: <the catalog's title>`")
    sections = [h.replace("Novelty", "Attribution") if formal else h for h in SECTIONS]
    heads = re.findall(r"^## (.+)$", body, flags=re.M)
    check(heads == sections, f"sections in order: {heads}")
    parts = re.split(r"^## .+$", body, flags=re.M)
    intro, sec = parts[0], dict(zip(heads, parts[1:]))
    if formal:
        check("This formalizes " in " ".join(intro.split()), "opening paragraph says \"This formalizes …\"")
    elif not template:
        want = f"This answers problem {ident.split('-', 1)[1]} of {catalog}"
        check(want in " ".join(intro.split()), f"opening paragraph says \"{want}\"")
    if heads != sections:
        return

    status = sec["Status"]
    rows = table(status, "| Part | State |") or []
    labels = [r[0] for r in rows]
    first = "Source" if formal else "Paper"
    check(labels[:3] == [first, "Lean statement, `lean/Challenge.lean`", "Lean proof"]
          and labels[3:] in ([], ["Proof data"]), f"Status rows: {labels}")
    if formal and len(rows) >= 3:
        check(rows[0][1].endswith("[reviews/](reviews/README.md)") and "statement review" in rows[0][1],
              "Source row: the source, then its statement review, linking reviews/")
    if not formal and len(rows) >= 3:
        paper = rows[0][1]
        sha = hashlib.sha256((ROOT / "paper/paper.tex").read_bytes()).hexdigest()[:8]
        head = re.match(r"^(final|placeholder), \d+ pages \(`paper/paper\.tex`, SHA-256 `([0-9a-f]{8})…`\)\. "
                        r"No human review\. (.*)$", paper)
        check(bool(head) and head.group(2) == sha, f"Paper row: fixed form, and SHA-256 {sha}… of paper/paper.tex")
        if head:
            tail = head.group(3)
            earlier = re.match(r"^AI checks only; the last read `[0-9a-f]{8}…`, and reviews/ lists every change since: "
                               r"\[reviews/\]\(reviews/README\.md\)$", tail)
            fixed = tail == LINKS["paper_tail_this"] or earlier
            if template:
                fixed = fixed or tail == "No checks yet: [reviews/](reviews/README.md)"
            check(bool(fixed), "Paper row names the revision the last check read")
        count = NUMBERS[len(names)] if len(names) < len(NUMBERS) else str(len(names))
        noun = "theorem" if len(names) == 1 else "theorems"
        check(rows[1][1] == f"{count} {noun}{LINKS['statement']}", f"Lean statement row: \"{count} {noun}…\"")
        check(rows[2][1] == LINKS["proof"], "Lean proof row: fixed form")
    if formal and len(rows) >= 3:
        count = NUMBERS[len(names)] if len(names) < len(NUMBERS) else str(len(names))
        noun = "theorem" if len(names) == 1 else "theorems"
        check(rows[1][1] == f"{count} {noun}{LINKS['statement']}", f"Lean statement row: \"{count} {noun}…\"")
        check(rows[2][1] == LINKS["proof_formal"], "Lean proof row: fixed form")
    lemmas = table(status, f"| {first} | Lean file | Proof |")
    check(lemmas is not None, f"{first.lower()}-to-Lean table present")
    if lemmas:
        proofs = all(r[2] in ("proved", "proved, with the certificate", "paper only") for r in lemmas)
        check(proofs, "Proof column: proved, proved, with the certificate, or paper only")
        check(all((r[1] == "none") == (r[2] == "paper only") for r in lemmas), "paper-only rows have no Lean file")
        check((formal or lemmas[-1][0].startswith("Theorem")) and "`lean/Solution.lean`" in lemmas[-1][1],
              "main theorem last, with lean/Solution.lean")
        paths = [p for r in lemmas for p in re.findall(r"`(lean/[^`]+\.lean)`", r[1])]
        missing = [p for p in paths if p not in files]
        check(not missing, f"every Lean file in the table exists: missing {missing or 'none'}")
    check(LINKS["supporting"] in status, "closing line on supporting facts")

    main = sec["Main results"].strip().splitlines()
    space = names[0].rsplit(".", 1)[0]
    lead = (f"Stated in [lean/Challenge.lean](lean/Challenge.lean), namespace `{space}`; "
            "one line for each theorem Comparator checks.")
    check(bool(main) and main[0] == lead, "Main results lead line names the namespace")
    bullets = re.findall(r"^- `([^`]+)`:", sec["Main results"], flags=re.M)
    short = sorted(n.rsplit(".", 1)[1] for n in names)
    check(sorted(bullets) == short, f"one bullet per Comparator theorem: {bullets}")

    how = " ".join(sec["How to check it"].split())
    challenge = (ROOT / "lean/Challenge.lean").read_text()
    code, total = lean_code_lines(challenge), len(challenge.splitlines())
    m = re.search(r"`lean/Challenge\.lean` is the only file to trust: (\d+) lines of Lean code \((\d+) with "
                  r"comments\) that .+?\. Everything else is checked by machine:", how)
    check(bool(m) and (int(m.group(1)), int(m.group(2))) == (code, total),
          f"trust sentence gives {code} lines of code ({total} with comments)")
    block = [ln.strip() for ln in sec["How to check it"].splitlines() if ln.startswith("    ")]
    commands = [ln.split("#")[0].strip() for ln in block]
    check(commands[:4] == COMMANDS and all("#" in ln for ln in block),
          "the four commands, in order, each with its comment")
    check(len(block) >= 4 and "# must reject" in block[3], "negative control says what it must reject")
    check(len(commands) == 4 or ("certificates" in {f.split("/")[0] for f in files} and len(commands) == 5),
          "a fifth command only for a certificate")
    check(LINKS["checks"] in how, "line pointing to scripts/checks/")

    ver = sec["Verification"]
    check(LINKS["verification"] in " ".join(ver.split()), "Verification lead line")
    runs = table(ver, "| Revision | Toolchain | Build | Boundary check | Comparator | Negative control | Date |")
    check(bool(runs), "Verification table with the seven columns")
    toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":")[-1]
    for r in runs or []:
        if r[0].startswith("Palomar"):
            continue
        commit = r[0].split()[0]
        known = re.fullmatch(r"[0-9a-f]{7,40}", commit) and git("cat-file", "-e", commit + "^{commit}").returncode == 0
        check(bool(known), f"run revision {commit} is a commit here")
        check(r[1] == toolchain, f"run toolchain {r[1]} matches lean-toolchain")
        check(bool(re.fullmatch(r"\d{4}-\d{2}-\d{2}", r[6])), f"run date {r[6]}")
        check("jobs" in r[2] and r[3].startswith("passed") and "passed" in r[4] and "rejected" in r[5],
              f"run {commit}: build, boundary, Comparator and negative-control cells report their results")
        check((ROOT / "verification" / f"{r[6]}-{commit[:7]}" / "run.json").exists(),
              f"run {commit}: records in verification/{r[6]}-{commit[:7]}/")
    m = re.search(r"No Lean source, Lake file, toolchain, Comparator configuration or check script has changed since "
                  r"([0-9a-f]{7,40}), so its runs cover every later commit\.", " ".join(ver.split()))
    check(bool(m), "closing sentence names the commit")
    if m:
        changed = git("diff", "--name-only", m.group(1), "--", *COVERED, ":(exclude)scripts/check_records.py",
                      ":(exclude)scripts/record_run.py").stdout.split()
        check(not changed, f"nothing covered has changed since {m.group(1)}: {changed or 'none'}")

    if formal:
        att = " ".join(sec["Attribution and audience"].split())
        check(bool(re.match(r"^The theorem is .+?'s \(.+?\); this repository adds a Lean proof", att)),
              "Attribution opens with the theorem's author and source")
        notes = yaml_folded((ROOT / "formalization.yaml").read_text(), "automation", "notes")
        said = re.search(r"([A-Z][^.]*? formalizes it in Lean\. .*?has not been examined in depth by human experts\.)", att)
        check(bool(said) and said.group(1) in notes, "AI disclosure, word for word as in automation.notes")
        check("The Lean proof is for readers who know " in att, "audience sentence")
        check(sec["License"].strip().startswith(LINKS["license"]), "License line")
        return
    nov = " ".join(sec["Novelty and audience"].split())
    if not template:
        tag = ident.split("-", 1)[1]
        check(nov.startswith(f"Before this proof the catalog listed {tag} as partially resolved; "),
              "Novelty opens with the catalog's status before and after")
        notes = yaml_folded((ROOT / "formalization.yaml").read_text(), "automation", "notes")
        said = re.search(r"([A-Z][^.]*? constructs the proof\. .*?the novelty of its ideas has not been established\.)", nov)
        check(bool(said) and said.group(1) in notes, "AI disclosure, word for word as in automation.notes")
        check("The paper is for readers who know " in nov, "audience sentence")
    check(sec["License"].strip().startswith(LINKS["license"]), "License line")


def main():
    files = tracked()
    text = (ROOT / "README.md").read_text()
    template = strip_comments(text).splitlines()[0].strip() == "# math"
    m = re.match(r"^([A-Z]+)-([A-Z]{2}-\d{2})", ROOT.name)
    ident = f"{m.group(1)}-{m.group(2)}" if m else ROOT.name
    catalog = CATALOGS.get(m.group(1), m.group(1)) if m else ""
    formal = not template and not m
    layout(files, template, formal)
    readme(text, files, template, ident, catalog, formal)
    print(f"{len(failures)} failed" if failures else "all records checks pass")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
