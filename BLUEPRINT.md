# Blueprint

The plan for the Lean proof. Each paper lemma maps to one Lean file; lemmas not yet stated in Lean
have a planned file name, which the paper prints as "Lean: planned".

## Target

`NLA.RA01.rpcholesky_universal_pivot_count` in `lean/Challenge.lean`: for every complex Hermitian
positive-semidefinite `n × n` matrix `A`, every integer `1 ≤ r ≤ n` and every `0 < ε < 1`,
RPCholesky run for `k = min n ⌈19 r / ε⌉` steps gives `𝔼 tr R_k ≤ (1 + ε) τ_r(A)`. Source:
OpenProblemsInNLA, RA-01, catalog revision `a80a92e7`. The catalog asks whether some universal
`C ≥ 1` exists; the Lean statement names `C = 19`, and `Proof.exists_universal_pivot_count`
derives the catalog's existential form.

## Proof route

The paper is `paper/paper.tex`, a port of the reviewed proof `RA-01.tex` (SHA-256 `64281a49…`).
Expectations over the adaptive pivots are finite sums: `expectation f k R` applies `f` after `k`
steps and averages over each pivot with weight `R_jj / tr R`.

**Reduction (Lemma 2.1).** Each step keeps `0 ⪯ R' ⪯ R` and lowers the rank by one, so the trace
is nonincreasing and `R_k = 0` once `k ≥ rank A`. Supported pivot sets have `A_SS ≻ 0`.

**Occupation bound (Lemma 3.1).** `μ(S)² ≤ 4^{r-1} det M_S ∏ (M_S)_jj`, by an entropy estimate
down the tree of pivot orders (KL divergence, log-sum inequality, Schur complements, Hadamard).

**Conditional mean (Lemma 4.1).** `det M_S ≤ e^r ν(S)` and `tr((B₀)_SS⁻¹ M_S) ≤ r`, with
`B₀ = A (A + (τ/r) I)⁻¹`.

**Gaussian sum (Lemma 5.1).** `∑_S ∏_{i∈S} (M_S)_ii ≤ (8e²)^r` for `0 ⪯ B ⪯ I`, `tr B ≤ 2r`, via
one circular complex Gaussian shared by all sets. The step most likely to need new Mathlib
infrastructure; a permanent identity `𝔼 ∏|g_i|² = per B_SS` may be the easier route in Lean.

**Likelihood bound (Proposition 1.3).** The three lemmas give `∑_S μ(S)² / ν(S) ≤ e^{7r}`.

**Tail bound (Lemma 6.1).** With `t = r/τ` and `P(R) = det(I + tR)`: `𝔼 √P(R_r) ≤ e^{5r}`,
`𝔼 P(R_{2r}) ≤ e^{8r}`, `𝔼 tr R_{10r} ≤ 9τ`, then the drift `u ↦ u - u²/(9r)` gives
`𝔼 tr R_{10r + ⌈9r/ε⌉} ≤ (1 + ε) τ` when `rank A > r`.

**Theorem 1.2 (Main).** `rank A ≤ r` or `n ≤ ⌈19r/ε⌉`: exhaustion. Otherwise
`10r + ⌈9r/ε⌉ ≤ ⌈19r/ε⌉`, monotonicity, and the Tail bound.

## Key lemmas

Status as of 2026-12-13 06:25 PST. Every file below compiled in its current form (module builds,
06:21 and 06:23); the final whole-library build after the last `TraceFacts` edit, the boundary
check and the axiom report were not run, because Lean builds were paused.

| Paper | Lean file | Declaration | Status |
|---|---|---|---|
| Lemma 2.1, *Reduction* | `lean/Proof/Reduction.lean` | `pivotStep_posSemidef`, `sub_pivotStep_posSemidef`, `rank_pivotStep_lt`, `expectedResidualTrace_antitone`, `expectedResidualTrace_eq_zero_of_rank_le`, `pivotLaw_nonneg` | proved |
| Lemma 2.1, support | `lean/Proof/Reduction.lean` | `principal_posDef_of_pivotLaw_pos` (supported `S` has `A_SS ≻ 0`) | stated, open |
| Lemma 3.1, *Occupation bound* | `lean/Proof/OccupationBound.lean` | `occupation_bound`; `rootMean_posDef` (`M_S ≻ 0`) | stated, open |
| Lemma 4.1, *Conditional mean* | `lean/Proof/ConditionalMean.lean` | `conditionalMean_det_le`, `conditionalMean_trace_le`; `principal_ridgeMatrix_posDef` | stated, open |
| Lemma 5.1, *Gaussian sum* | `lean/Proof/GaussianSum.lean` | `gaussian_sum` | stated, open |
| Proposition 1.3, *Likelihood bound* | `lean/Proof/LikelihoodBound.lean` | `likelihood_bound` | proved from 3.1, 4.1, 5.1 and the `B₀` facts |
| `0 ⪯ B₀ ⪯ I`, `tr B₀ ≤ 2r` (proof of 1.3) | `lean/Proof/LikelihoodBound.lean` | `ridgeMatrix_posSemidef`, `one_sub_ridgeMatrix_posSemidef`, `trace_ridgeMatrix_le` | stated, open |
| Lemma 6.1, *Tail bound* | `lean/Proof/TailBound.lean` | `expectedResidualTrace_tail_bound` | proved from phases (c) and (d) |
| 6.1 (a) `𝔼 √P(R_r) ≤ e^{5r}` | `lean/Proof/TailBound.lean` | `expectation_sqrt_potential_le` | proved from 1.3 and (a0)–(a1) |
| 6.1 (a0)–(a1) | `lean/Proof/TailBound.lean` | `setResidual_posSemidef`, `expectation_eq_sum_pivotLaw`, `sum_volumeLaw_potential_le` | stated, open |
| 6.1 (b) `𝔼 P(R_{2r}) ≤ e^{8r}` | `lean/Proof/TailBound.lean` | `expectation_potential_le` | stated, open |
| 6.1 (c) `𝔼 tr R_{10r} ≤ 9τ` | `lean/Proof/TailBound.lean` | `expectedResidualTrace_ten_mul_le` | stated, open |
| 6.1 (d) drift | `lean/Proof/TailBound.lean` | `expectedResidualTrace_drift`, `drift_tangent`, `drift_recurrence` | proved from (d0) |
| 6.1 (d0) one-step drift | `lean/Proof/TailBound.lean` | `expectedResidualTrace_one_le` | stated, open |
| Facts about the trace (supporting) | `lean/Proof/TraceFacts.lean` | `expectedResidualTrace_eq_expectation`, `tailEigenvalueSum_nonneg`, `esymmEigenvalues_pos`, `tailEigenvalueSum_pos` | proved |
| Expectations (supporting) | `lean/Proof/Expectation.lean` | `expectation_succ_eq`, `expectation_mono`, `expectation_affine_trace` | proved |
| Step count (supporting) | `lean/Proof/Main.lean` | `Proof.steps_le` | proved |
| Theorem 1.2 | `lean/Proof/Main.lean` | `Proof.rpcholesky_universal_pivot_count`, `Proof.exists_universal_pivot_count` | proved from 2.1, 6.1 and `τ_r ≥ 0` |
| The statement | `lean/Challenge.lean`, restated in `lean/Solution.lean` | `NLA.RA01.rpcholesky_universal_pivot_count` | reduced to the 16 open statements |
| Shared definitions | `lean/Proof/Defs.lean` | `pivotStep`, `expectedResidualTrace`, `tailEigenvalueSum`, `expectation`, `principal`, `orderWeight`, `pivotLaw` (μ), `esymmEigenvalues`, `volumeLaw` (ν) | |

Section 3's `Γ`, `a_i` and `M` are `occupationStep`, `completionStepProb`, `occupationMean`
(`rootMean A S = M_S`); `B₀` is `ridgeMatrix`; Section 6's `P` and `R(S)` are `potential` and
`setResidual`. The 16 open statements are the declarations in the nine rows marked "stated, open" above.

## Negative control

`scripts/negative-control.json` drops the `/ ε` from the step count, `⌈19 r / ε⌉` becoming
`⌈19 r⌉`: the heart of RA-01 is that `O(r/ε)` pivots suffice, with no further rank term. The
changed statement is false. For `A = diag(1, δ I_m)` with `m = 10⁸`, `δ = 1/m` and `r = 1`,
`τ = 1`, and 19 pivots miss the first index with probability about `2⁻¹⁹`; an exact computation
gives `𝔼 tr R_19 ≈ 1 + 1.7·10⁻⁶ > (1 + ε) τ` for small `ε`. The control can run only once the
proofs are closed: its baseline needs Comparator to accept the Solution, and open statements bring
in `sorryAx`.

## Pitfalls

- The skeleton this was migrated from (`nla-ra01`) used the namespace `RA01` for the library, so
  inside `namespace NLA.RA01` the name `RA01.x` resolved to `NLA.RA01.x` and needed `_root_`. The
  template's `Proof` namespace removes the clash.
- Its `lake-manifest.json` carried another project's package name (`«hlawka-schatten»`) while its
  lakefile said `nla-ra01`; here both say `nla-ra-01`.
- Mathlib's `IsHermitian.eigenvalues₀` is decreasing and zero-based, so `τ_r` sums indices `j ≥ r`.
- Lean divides by zero to zero; the recursion only divides by `tr R` when `R ≠ 0`, and for
  positive-semidefinite `R ≠ 0` the trace is positive.
- The Challenge was changed from `∃ C, 1 ≤ C ∧ …` to the explicit `C = 19`, so that the one
  trusted file certifies the constant the paper claims. The existential form is kept as a
  corollary in `Main.lean`.

## Code mapping

    lean/Challenge.lean           the statement, Mathlib only
            │ restated word for word by
    lean/Solution.lean ──► Main ──► TailBound ──► LikelihoodBound ──► ConditionalMean ──► OccupationBound
                                      │                 └──► GaussianSum ──► Defs           │
                                      └──► Expectation ──► Reduction ◄─────────────────────┘
                                                               └──► TraceFacts ──► Defs
