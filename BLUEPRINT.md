# Blueprint

The plan for the Lean proof, written before the proof. Each paper lemma maps to one Lean file;
supporting facts have files of their own.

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
one circular complex Gaussian shared by all sets. Mathlib has no complex Gaussian vectors, so Lean
integrates against the density `exp(−‖z‖²)` directly. Each set's covariance increment is lifted
back to the shared input through the right inverse `Lᴴ(LLᴴ)⁻¹` of its rows, so `B` is never
inverted. Summing the products before integrating gives `8ʳ`; the affine lower bound for the
exponential gives `e^{2r}`.

**Likelihood bound (Proposition 1.3).** The three lemmas give `∑_S μ(S)² / ν(S) ≤ e^{7r}`.

**Tail bound (Lemma 6.1).** With `t = r/τ` and `P(R) = det(I + tR)`: `𝔼 √P(R_r) ≤ e^{5r}`,
`𝔼 P(R_{2r}) ≤ e^{8r}`, `𝔼 tr R_{10r} ≤ 9τ`, then the drift `u ↦ u - u²/(9r)` gives
`𝔼 tr R_{10r + ⌈9r/ε⌉} ≤ (1 + ε) τ` when `rank A > r`.

**Theorem 1.2 (Main).** `rank A ≤ r` or `n ≤ ⌈19r/ε⌉`: exhaustion. Otherwise
`10r + ⌈9r/ε⌉ ≤ ⌈19r/ε⌉`, monotonicity, and the Tail bound.

## Key lemmas

| Paper | Lean file | Declaration | Status |
|---|---|---|---|
| Lemma 2.1, *Reduction* | `lean/Proof/Reduction.lean` | `pivotStep_posSemidef`, `sub_pivotStep_posSemidef`, `rank_pivotStep_lt`, `expectedResidualTrace_antitone`, `expectedResidualTrace_eq_zero_of_rank_le`, `pivotLaw_nonneg` | proved |
| Lemma 2.1, support | `lean/Proof/Reduction.lean` | `principal_posDef_of_pivotLaw_pos` (supported `S` has `A_SS ≻ 0`) | proved |
| Determinant bounds (supporting) | `lean/Proof/Determinant.lean`, `lean/Proof/DiagonalBound.lean` | `det_tangent`, `det_le_keep_diag`, `det_child_le` | proved |
| One occupation level (supporting) | `lean/Proof/OccupationStep.lean` | `good_occupation_child` | proved |
| Lemma 3.1, *Occupation bound* | `lean/Proof/OccupationBound.lean` | `occupation_bound`; `rootMean_posDef` (`M_S ≻ 0`) | proved |
| Terminal completion (supporting) | `lean/Proof/Terminal.lean`, `lean/Proof/MeanDet.lean` | `terminal_decomp`, `root_weight_bound`, `esymm_le_weight` | proved |
| Lemma 4.1, *Conditional mean* | `lean/Proof/ConditionalMean.lean` | `conditionalMean_det_le`, `conditionalMean_trace_le`; `principal_ridgeMatrix_posDef` | proved |
| Gaussian integrals (supporting) | `lean/Proof/GaussianScalar.lean`, `lean/Proof/GaussianChange.lean`, `lean/Proof/GaussianCovariance.lean`, `lean/Proof/GaussianLower.lean`, `lean/Proof/GaussianUpper.lean` | `integral_one_coordinate`, `integral_rowLoss`, `common_factor`, `comparison_factor`, `lower_moment`, `upper_moments` | proved |
| Lemma 5.1, *Gaussian sum* | `lean/Proof/GaussianSum.lean` | `gaussian_sum` | proved |
| Proposition 1.3, *Likelihood bound* | `lean/Proof/LikelihoodBound.lean` | `likelihood_bound` | proved |
| `0 ⪯ B₀ ⪯ I`, `tr B₀ ≤ 2r` (proof of 1.3) | `lean/Proof/LikelihoodBound.lean` | `ridgeMatrix_posSemidef`, `one_sub_ridgeMatrix_posSemidef`, `trace_ridgeMatrix_le` | proved |
| Potential and volume (supporting) | `lean/Proof/Potential.lean`, `lean/Proof/Volume.lean` | `det_potential_block`, `damped_weight_bound` | proved |
| Contraction (supporting) | `lean/Proof/Contraction.lean`, `lean/Proof/Iteration.lean` | `expectation_potential_contract`, `expectation_iter_rpow` | proved |
| Lemma 6.1, *Tail bound* | `lean/Proof/TailBound.lean` | `expectedResidualTrace_tail_bound` | proved |
| 6.1 (a) `𝔼 √P(R_r) ≤ e^{5r}` | `lean/Proof/TailBound.lean` | `expectation_sqrt_potential_le` | proved |
| 6.1 (a0)–(a1) | `lean/Proof/SetResidual.lean`, `lean/Proof/TailBound.lean` | `setResidual_posSemidef`, `expectation_eq_sum_pivotLaw` (SetResidual); `sum_volumeLaw_potential_le` (TailBound) | proved |
| 6.1 (b) `𝔼 P(R_{2r}) ≤ e^{8r}` | `lean/Proof/TailBound.lean` | `expectation_potential_le` | proved |
| 6.1 (c) `𝔼 tr R_{10r} ≤ 9τ` | `lean/Proof/TailBound.lean` | `expectedResidualTrace_ten_mul_le` | proved |
| 6.1 (d) drift | `lean/Proof/TailBound.lean` | `expectedResidualTrace_drift`, `drift_tangent`, `drift_recurrence` | proved |
| 6.1 (d0) one-step drift | `lean/Proof/TraceDrift.lean` | `expectedResidualTrace_one_le` | proved |
| Eigenbasis calculus (supporting) | `lean/Proof/Spectral.lean` | `ridge_spectral` | proved |
| Trace tails (supporting) | `lean/Proof/TraceOrder.lean` | `tailEigenvalueSum_mono` | proved |
| Facts about the trace (supporting) | `lean/Proof/TraceFacts.lean` | `expectedResidualTrace_eq_expectation`, `tailEigenvalueSum_nonneg`, `esymmEigenvalues_pos`, `tailEigenvalueSum_pos` | proved |
| Expectations (supporting) | `lean/Proof/Expectation.lean` | `expectation_succ_eq`, `expectation_mono`, `expectation_affine_trace` | proved |
| Step count (supporting) | `lean/Proof/Main.lean` | `Proof.steps_le` | proved |
| Theorem 1.2 | `lean/Proof/Main.lean` | `Proof.rpcholesky_universal_pivot_count`, `Proof.exists_universal_pivot_count` | proved |
| The statement | `lean/Challenge.lean`, restated in `lean/Solution.lean` | `NLA.RA01.rpcholesky_universal_pivot_count` | proved |
| Shared definitions | `lean/Proof/Defs.lean` | `pivotStep`, `expectedResidualTrace`, `tailEigenvalueSum`, `expectation`, `principal`, `orderWeight`, `pivotLaw` (μ), `esymmEigenvalues`, `volumeLaw` (ν) | |

Section 3's `Γ`, `a_i` and `M` are `occupationStep`, `completionStepProb`, `occupationMean`
(`rootMean A S = M_S`); `B₀` is `ridgeMatrix`; Section 6's `P` and `R(S)` are `potential` and
`setResidual`. Facts that are not paper lemmas have rows marked "supporting".

## Negative control

`scripts/negative-control.json` drops the `/ ε` from the step count, `⌈19 r / ε⌉` becoming
`⌈19 r⌉`: the heart of RA-01 is that `O(r/ε)` pivots suffice, with no further rank term. The
changed statement is false. For `A = diag(1, δ I_m)` with `m = 10⁸`, `δ = 1/m` and `r = 1`,
`τ = 1`, and 19 pivots miss the first index with probability about `2⁻¹⁹`; an exact computation
gives `𝔼 tr R_19 ≈ 1 + 1.7·10⁻⁶ > (1 + ε) τ` for small `ε`.

## Pitfalls

- The skeleton this was migrated from (`nla-ra01`) used the namespace `RA01` for the library, so
  inside `namespace NLA.RA01` the name `RA01.x` resolved to `NLA.RA01.x` and needed `_root_`. The
  template's `Proof` namespace removes the clash.
- Its `lake-manifest.json` carried another project's package name (`«hlawka-schatten»`) while its
  lakefile said `nla-ra01`; here both say `nla-ra-01`.
- Mathlib's `IsHermitian.eigenvalues₀` is decreasing and zero-based, so `τ_r` sums indices `j ≥ r`.
- Lean divides by zero to zero. The recursion divides by `tr R` only when `R ≠ 0`, and for
  positive-semidefinite `R ≠ 0` the trace is positive. The ridge matrix `B₀` divides `τ` by `r`: at
  `r = 0` Lean reads `τ/r` as 0, and `tr B₀ ≤ 2r` fails already for `A = [1]`. So
  `trace_ridgeMatrix_le` assumes `1 ≤ r`, as the paper does throughout, and `likelihood_bound`
  treats `r = 0` on its own.
- `principal_posDef_of_pivotLaw_pos` never uses its assumption `rank A > |S|`: a positive pivot
  weight already makes the principal determinant nonzero. The assumption stays, named `_hrank`, so
  the statement still matches the paper's.
- The Challenge was changed from `∃ C, 1 ≤ C ∧ …` to the explicit `C = 19`, so that the one
  trusted file certifies the constant the paper claims. The existential form is kept as a
  corollary in `Main.lean`.

## Code mapping

    lean/Challenge.lean            the statement, Mathlib only
            │ restated word for word by
    lean/Solution.lean ──► lean/Proof.lean ──► Main (1.2)

Each line: a file ──► the files it imports.

    Main (1.2)            ──► TailBound (6.1)
    TailBound (6.1)       ──► LikelihoodBound (1.3) · Iteration · Volume
    LikelihoodBound (1.3) ──► ConditionalMean (4.1) · GaussianSum (5.1)
    ConditionalMean (4.1) ──► MeanDet ──► Terminal ──► OccupationBound (3.1) · Potential
    OccupationBound (3.1) ──► OccupationStep ──► DiagonalBound ──► Determinant · Reduction (2.1)
                          ──► TraceOrder
    GaussianSum (5.1)     ──► GaussianLower ──► GaussianUpper · GaussianCovariance
    GaussianUpper         ──► GaussianChange ──► GaussianScalar · Spectral
    GaussianCovariance    ──► GaussianChange · Determinant · Potential
    Iteration             ──► Contraction ──► Potential
    Volume                ──► Potential
    Potential             ──► SetResidual · TraceDrift
    SetResidual           ──► Expectation
    TraceDrift            ──► Expectation · TraceOrder
    TraceOrder            ──► Reduction (2.1) · Spectral
    Expectation           ──► Reduction (2.1)
    Determinant           ──► Spectral
    Reduction (2.1)       ──► TraceFacts ──► Defs
    Spectral              ──► TraceFacts
