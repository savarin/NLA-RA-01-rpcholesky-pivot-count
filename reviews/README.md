# Reviews

Independent audits of the written proof in `paper/`. Catalogs and registries ask who checked the
argument; this folder is the answer.

One file per audit, named `<yyyy-mm-dd>-<reviewer>.md`. Each says, in this order:

1. **Verdict**, in one line: correct, correct after fixes, or gap found.
2. **What was read**: the file, its revision and its SHA-256.
3. **Who**: the reviewer, and that they took no part in writing the proof.
4. **What was checked**, step by step, and how: by hand, numerically, or in Lean.
5. **What was not checked**, said plainly.

An example verdict line:

> Correct. Read `paper/paper.tex` at `1b4fde1` (SHA-256 `3f2a…`); every step re-derived by hand;
> the remark in Section 3 not checked.

## Audits in this folder

| Audit | Read | Verdict |
|---|---|---|
| [AI review](2026-12-12-claude-subagent.md), 12-12 | written proof, before the paper | correct |
| [Line-by-line review](2026-12-12-trace-review.md), 12-12 | the same | correct |
| [Mathematics check](2026-12-13-codex-mathematics-check.md), 12-13 | merged paper (`e8f9a869…`) | correct after fixes |
| [Reader test, round one](2026-12-13-codex-reader-test-round-one.md), 12-13 | merged paper | 5 gaps, fixed |
| [Reader test 1](2026-12-13-codex-reader-test-1.md), 12-13 | round two, first cut (`17722d51…`) | 2 gaps, fixed |
| [Reader test 2](2026-12-13-codex-reader-test-2.md), 12-13 | round two (`ccf03f9e…`) | pass |

Since round two the paper gained one paragraph after Theorem 1.2, which no audit read, lost its
page breaks, and had its Lean tags and its sentence on Lean status updated. No human has reviewed
any revision.
