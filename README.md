# NLA-RA-01: optimal pivot count for RPCholesky trace approximation

Randomly pivoted Cholesky, run for min(n, ⌈19r/ε⌉) steps on any n × n positive-semidefinite
matrix, leaves an expected residual trace at most 1 + ε times the best rank-r trace error, for
every rank 1 ≤ r ≤ n and tolerance 0 < ε < 1. This answers problem RA-01 of OpenProblemsInNLA,
which asks whether some constant C makes min(n, ⌈Cr/ε⌉) steps enough; this proof gives 19. The [paper](paper/paper.pdf) proves it,
and the Lean proof in `lean/` checks it. The constant 19 is enough; it is not claimed to be the
smallest.

## Status

| Part | State |
|---|---|
| Paper | final, 14 pages (`paper/paper.tex`, SHA-256 `ffb89bed…`). Checked by AI agents only, each on an earlier revision: a line-by-line review of the written proof before the paper; the merging agent's check of the 33 changed passages of the merged paper (`e8f9a869…`); three reader tests, of which the last passed on round two (`ccf03f9e…`). No human review. Which revision each audit read: [reviews/README.md](reviews/README.md) |
| Lean statement, `lean/Challenge.lean` | written, with C = 19; the boundary check passes (1ac2feb, 2026-12-14) |
| Lean proof | proved, using only the three standard axioms (1ac2feb, 2026-12-14) |

| Paper | Lean file | Proof |
|---|---|---|
| Lemma 2.1, Reduction | `lean/Proof/Reduction.lean` | proved |
| Lemma 3.1, Occupation bound | `lean/Proof/OccupationBound.lean` | proved |
| Lemma 4.1, Conditional mean | `lean/Proof/ConditionalMean.lean` | proved |
| Lemma 5.1, Gaussian sum | `lean/Proof/GaussianSum.lean` | proved |
| Proposition 1.3, Likelihood bound | `lean/Proof/LikelihoodBound.lean` | proved |
| Lemma 6.1, Tail bound | `lean/Proof/TailBound.lean` | proved |
| Theorem 1.2 | `lean/Solution.lean`, proved in `lean/Proof/Main.lean` | proved |

Supporting facts have files of their own, listed in [BLUEPRINT.md](BLUEPRINT.md).

## Main results

- `NLA.RA01.rpcholesky_universal_pivot_count`, stated in [lean/Challenge.lean](lean/Challenge.lean):
  for every complex Hermitian positive-semidefinite `n × n` matrix `A`, every integer
  `1 ≤ r ≤ n` and every `0 < ε < 1`, `k = min n ⌈19 r / ε⌉` steps of RPCholesky give
  `𝔼 tr R_k ≤ (1 + ε) τ_r(A)`, where `τ_r(A)` is the sum of the eigenvalues after the `r` largest.

The catalog asks only for some constant; `Proof.exists_universal_pivot_count` derives that form.

## How to check it

`lean/Challenge.lean` is the only file to trust: 28 lines of Lean code (72 with comments) that define the pivot update,
the expected residual trace and the eigenvalue tail, then state the theorem. Everything else is
checked by machine:

    lake exe cache get && lake build
    python3 scripts/check_boundary.py
    bash scripts/negative_control.sh      # must reject ⌈19r⌉ steps in place of ⌈19r/ε⌉

## Verification

Each check on record, with its revision and date. No Lean source, Lake file, toolchain, Comparator
configuration or check script has changed since 1ac2feb, so its run also covers every later commit.

| Revision | Toolchain | Build | Boundary check | Negative control | Date |
|---|---|---|---|---|---|
| 1ac2feb (finished proof) | v4.37.0-rc1 | 6,295 jobs, 26 s; all 31 project modules rebuilt | full: passed; axioms propext, Classical.choice, Quot.sound | baseline accepted; ⌈19 r⌉ rejected (LOCAL=1, no sandbox) | 2026-12-14 |

## Novelty and audience

Before this proof the catalog listed RA-01 as partially resolved: the best general bounds added
to r/ε a term growing with the rank. The catalog now lists it as solved (pull request #443). The
proof builds on a manuscript the catalog records (cited in the paper) and makes no priority claim.
GPT 6.3 Astra constructs the proof. Claude Opus 5.5 formalizes it in Lean. The author directs the research, verification and exposition. The
proof has not been examined in depth by human experts; the novelty of its ideas has not been
established. It has been checked by AI agents; see [reviews/](reviews/README.md). The paper is for readers who know Schur complements, the Kullback–Leibler
divergence and complex Gaussian vectors.

## License

Apache-2.0; see [LICENSE](LICENSE).
