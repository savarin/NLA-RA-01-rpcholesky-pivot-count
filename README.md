# NLA-RA-01: Optimal pivot count for RPCholesky trace approximation

Let A be an n × n positive-semidefinite matrix, 1 ≤ r ≤ n and 0 < ε < 1. Randomly pivoted Cholesky, run for
min(n, ⌈19r/ε⌉) steps, leaves an expected residual trace at most 1 + ε times τ_r(A), the sum of all but the r largest
eigenvalues. The constant 19 is enough; it is not claimed to be the smallest. If A has rank r, then τ_r(A) = 0, and
the bound says these steps factor A exactly. This answers problem RA-01 of OpenProblemsInNLA, which asks whether some
constant C makes min(n, ⌈Cr/ε⌉) steps enough; the best earlier general bounds added to r/ε a term growing with the
rank.

## Status

| Part | State |
|---|---|
| Paper | final, 14 pages (`paper/paper.tex`, SHA-256 `ffb89bed…`). No human review. AI checks only; the last read `ccf03f9e…`, and reviews/ lists every change since: [reviews/](reviews/README.md) |
| Lean statement, `lean/Challenge.lean` | one theorem; imports only Mathlib; the boundary check passes |
| Lean proof | proved, using only the three standard axioms; [BLUEPRINT.md](BLUEPRINT.md) maps each paper step |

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

Stated in [lean/Challenge.lean](lean/Challenge.lean), namespace `NLA.RA01`; one line for each theorem Comparator checks.

- `rpcholesky_universal_pivot_count`: for every complex Hermitian positive-semidefinite `n × n` matrix `A`, every
  integer `1 ≤ r ≤ n` and every `0 < ε < 1`, `k = min n ⌈19 r / ε⌉` steps of RPCholesky give
  `𝔼 tr R_k ≤ (1 + ε) τ_r(A)`, where `τ_r(A)` is the sum of the eigenvalues after the `r` largest.

The catalog asks only for some constant; `Proof.exists_universal_pivot_count` derives that form.

## How to check it

`lean/Challenge.lean` is the only file to trust: 28 lines of Lean code (72 with comments) that define the pivot step,
the expected residual trace and the eigenvalue tail, and state the theorem. Everything else is checked by machine:

    lake exe cache get && lake build         # about 25 s for the project after the cache
    uv run scripts/check_boundary.py         # the one target, imports and axioms
    bash scripts/run_comparator.sh           # Comparator; Linux, or LOCAL=1 on macOS
    bash scripts/negative_control.sh         # must reject ⌈19r⌉ steps in place of ⌈19r/ε⌉

Further checks, each described in its README: [scripts/checks/](scripts/checks/README.md).

## Verification

Each check on record, with its revision and date; full records in [verification/](verification/).

| Revision | Toolchain | Build | Boundary check | Comparator | Negative control | Date |
|---|---|---|---|---|---|---|
| c9223ef | v4.37.0-rc1 | 6,295 jobs, 25 s; peak 4.5 GiB | passed; only the three standard axioms | Lean kernel: passed, 75 s; peak 3.4 GiB | baseline accepted; ⌈19r⌉ steps rejected, 108 s | 2026-12-16 |

No Lean source, Lake file, toolchain, Comparator configuration or check script has changed since c9223ef, so its
runs cover every later commit.

## Novelty and audience

Before this proof the catalog listed RA-01 as partially resolved; it now lists it as Lean verified (pull request
#446). The proof adapts Heidary's manuscript, recorded in the catalog and cited in the paper; it makes no priority
claim. GPT 6.3 Astra constructs the proof. Claude Opus 5.5 formalizes it in Lean. The author directs the research,
verification and exposition. The proof has not been examined in depth by human experts; the novelty of its ideas has
not been established. It has been checked by AI agents; see [reviews/](reviews/README.md). The paper is for readers
who know Schur complements, the Kullback–Leibler divergence and complex Gaussian vectors.

## License

Apache-2.0; see [LICENSE](LICENSE).
