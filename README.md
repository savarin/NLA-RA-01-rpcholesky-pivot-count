# NLA-RA-01: optimal pivot count for RPCholesky trace approximation

Problem RA-01 of OpenProblemsInNLA asks: is there one constant C such that randomly pivoted
Cholesky (RPCholesky), run for min(n, ⌈C r / ε⌉) steps on any n × n positive-semidefinite matrix,
leaves an expected residual trace at most (1 + ε) times the best rank-r trace error? This
repository answers yes, with C = 19, and holds the answer twice:

    paper/   the proof for people: paper/paper.pdf, 14 pages
    lean/    the statement for Lean, and the start of its proof

The two halves share names. Each lemma in the paper names its Lean file: Lemma 6.1, "Tail bound",
lives in `lean/Proof/TailBound.lean`. `BLUEPRINT.md` lists every pair. The constant 19 is enough;
whether it is optimal is not claimed.

## Status

| Part | State |
|---|---|
| Paper | final; two readability passes, merged and re-checked; two independent AI readers found no step to reconstruct; the proof it presents passed two independent AI reviews (`reviews/`); no human review |
| Lean statement, `lean/Challenge.lean` | written, with C = 19; the statement-only boundary check passes |
| Lean proof | outline complete: Theorem 1.2 follows from Lemmas 2.1 and 6.1, and Proposition 1.3 from Lemmas 3.1, 4.1 and 5.1; 16 steps open, each listed in `BLUEPRINT.md` |

| Paper | Lean file | Proof |
|---|---|---|
| Theorem 1.2 | `lean/Proof/Main.lean` | proved from Lemmas 2.1 and 6.1 |
| Proposition 1.3, Likelihood bound | `lean/Proof/LikelihoodBound.lean` | proved from 3.1, 4.1 and 5.1; three facts about B₀ open |
| Lemma 2.1, Reduction | `lean/Proof/Reduction.lean` | proved; its support fact open |
| Lemma 3.1, Occupation bound | `lean/Proof/OccupationBound.lean` | stated, open |
| Lemma 4.1, Conditional mean | `lean/Proof/ConditionalMean.lean` | stated, open |
| Lemma 5.1, Gaussian sum | `lean/Proof/GaussianSum.lean` | stated, open (needs complex Gaussian vectors, not in Mathlib) |
| Lemma 6.1, Tail bound | `lean/Proof/TailBound.lean` | assembled; phases (a) and (d) proved from open steps, (b) and (c) open |

## Main results

- `NLA.RA01.rpcholesky_universal_pivot_count`, stated in [lean/Challenge.lean](lean/Challenge.lean):
  for every complex Hermitian positive-semidefinite `n × n` matrix `A`, every integer
  `1 ≤ r ≤ n` and every `0 < ε < 1`, `k = min n ⌈19 r / ε⌉` steps of RPCholesky give
  `𝔼 tr R_k ≤ (1 + ε) τ_r(A)`, where `τ_r(A)` is the sum of the eigenvalues after the `r` largest.

The catalog asks only for some constant; `Proof.exists_universal_pivot_count` derives that form.

## What is here

The tree of the `math` template, filled in for RA-01:

    paper/paper.tex        the paper; paper.pdf is built from it
    paper/figures/         phases.tex (the proof by step count)
    lean/Challenge.lean    the statement alone, with one proof hole
    lean/Solution.lean     the same statement, proved from the library
    lean/Proof/            Defs, TraceFacts, Reduction, TailBound, Main
    comparator.json        checks NLA.RA01.rpcholesky_universal_pivot_count; the three standard axioms
    scripts/               the boundary check, the negative control and Comparator
    reviews/               the two reviews of the proof this paper ports

## Trust boundary

`lean/Challenge.lean` is the only Lean file a reader has to trust: it imports only Mathlib,
defines inline the three terms it uses (`pivotStep`, `expectedResidualTrace`, `tailEigenvalueSum`)
and leaves one proof hole. `lean/Solution.lean` repeats it word for word and proves it from
`lean/Proof/`; once the open statements are proved, Comparator checks that it uses only
`propext`, `Quot.sound` and `Classical.choice`.

## Build and verify

    lake exe cache get
    lake build
    python3 scripts/check_boundary.py --challenge-only   # while proofs are open
    python3 scripts/check_boundary.py                    # once they are closed
    bash scripts/negative_control.sh                     # requires ⌈19 r⌉ steps to be rejected
    cd paper && latexmk -pdf paper.tex

## Verification

| Revision | Toolchain | Build | Boundary check | Negative control | Date |
|---|---|---|---|---|---|
| before the first RA-01 commit | v4.37.0-rc1 | not yet run | not yet run | not yet (proofs open) | 2026-12-13 |
| 140de02 (Lean as committed) | v4.37.0-rc1 | 5,543 jobs, 14.9 s; 16 steps open | statement only: passed | not yet (proofs open) | 2026-12-13 |

## Novelty and audience

The catalog lists RA-01 as partially resolved: the best general bounds before this one add to
r/ε a term growing with the rank. The proof builds on a manuscript the catalog records (cited in
the paper) and makes no priority claim. It has been checked by two independent AI reviews, not
yet by human experts, and its novelty has not been established. The paper is for readers who know
Schur complements, the Kullback–Leibler divergence and complex Gaussian vectors.

## Template

Made from the `math` template. Fixes to the template arrive with `git pull template main`.

## License

Apache-2.0; see [LICENSE](LICENSE).
