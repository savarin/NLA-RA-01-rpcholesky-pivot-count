# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the
argument; this folder is the answer.

One file per audit, named `<yyyy-mm-dd>-ai-<kind>[-<n>].md` after what was checked. Each says, in this order:

1. **Verdict**, in one line: correct, correct after fixes, or gap found.
2. **What was read**: the file, its revision and its SHA-256.
3. **Who**: the reviewer, and whether they took any part in writing the text they checked.
4. **What was checked**, step by step, and how: by hand, numerically, or in Lean.
5. **What was not checked**, said plainly.

An example verdict line:

> Correct. Read `paper/paper.tex` at `1b4fde1` (SHA-256 `3f2a…`); every step re-derived by hand;
> the remark in Section 3 not checked.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [Referee report 1](2026-12-12-ai-referee-1.md), 12-12 | written proof, before the paper | correct |
| [Referee report 2, line by line](2026-12-12-ai-referee-2.md), 12-12 | the same | correct |
| [Mathematics check](2026-12-13-ai-mathematics-check.md), 12-13, by the agent that assembled the revision | merged paper (`e8f9a869…`) | correct after fixes |
| [Reader test, round one](2026-12-13-ai-reader-test-round-one.md), 12-13, by the same agent | merged paper | 5 gaps, fixed |
| [Reader test 1](2026-12-13-ai-reader-test-1.md), 12-13 | round two, first cut (`17722d51…`) | 2 gaps, fixed |
| [Reader test 2](2026-12-13-ai-reader-test-2.md), 12-13 | round two (`ccf03f9e…`) | pass |

Since round two the paper gained one paragraph after Theorem 1.2 (reworded on 12-14), which no
audit read, lost its page breaks, and had its Lean tags and its sentence on Lean status updated.
No human has reviewed any revision.

The audited revisions are kept byte for byte in [revisions/](revisions/), so each hash above can be
checked: `merged-e8f9a869.tex`, `round-two-first-cut-17722d51.tex` and `round-two-ccf03f9e.tex`.
The last was rebuilt from the later round-two copy by removing the paragraph added after
Theorem 1.2; its SHA-256 matches. Comments in these copies may name working files this repository
does not hold. The written proof the two 12-12 reviews read (`RA-01.tex`) is not included.

The two 12-12 referee reports were named `2026-12-12-ai-review.md` and `2026-12-12-trace-review.md` until 2026-12-16,
when the file names were brought in line with the template; their contents are unchanged.
