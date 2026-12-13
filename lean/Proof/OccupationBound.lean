/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Reduction

/-!
# Occupation bound (paper, Lemma 3.1)

Fix a supported `r`-set `S`. A node of the tree of orders of `S` is a residual `R` (after pivoting
on a prefix) with the remaining labels `J ⊆ S`. There `Γ = R_JJ / tr R`, extended by zeros; the
weight of the next label `i ∈ J` is `Γ_ii`; `Z` (`orderWeight`) is the sum of the products of the
weights over all completions in `J`; and the order conditional on completing `S` moves to `i` with
probability `a_i = Γ_ii Z_i / Z`. The conditional mean `M` of the sum of `Γ` over the remaining
steps satisfies `M = ∑_i a_i (Γ + M_i)` (`occupationMean`). At the root, `M_S = rootMean A S`, and

    μ(S)² ≤ 4^{r-1} det M_S ∏_{j ∈ S} (M_S)_jj.

The paper proves it by an entropy estimate down the tree (KL divergence, log-sum inequality, Schur
complements, Hadamard's inequality). Open in Lean.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- `Γ = R_JJ / tr R` at a node with residual `R` and remaining labels `J`, extended by zeros
outside `J × J`. -/
noncomputable def occupationStep (R : Matrix (Fin n) (Fin n) ℂ) (J : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => if a ∈ J ∧ b ∈ J then R a b / trace R else 0

/-- `a_i = Γ_ii Z_i / Z`: the probability that the next label is `i`, for the law of the order
conditional on completing `J` (`d + 1 = |J|`). -/
noncomputable def completionStepProb (d : ℕ) (R : Matrix (Fin n) (Fin n) ℂ) (J : Finset (Fin n))
    (i : Fin n) : ℝ :=
  (R i i).re / (trace R).re * orderWeight d (pivotStep R i) (J.erase i) / orderWeight (d + 1) R J

/-- The paper's `M`: the mean, under the order conditional on completing `J`, of the sum of `Γ`
over the remaining steps, each `Γ` extended by zeros in deleted positions. It satisfies
`M = ∑_{i ∈ J} a_i N_i` with `N_i = Γ + M_i`, and `M = 0` at a leaf. Used with `d = |J|`. -/
noncomputable def occupationMean :
    ℕ → Matrix (Fin n) (Fin n) ℂ → Finset (Fin n) → Matrix (Fin n) (Fin n) ℂ
  | 0, _, _ => 0
  | d + 1, R, J => ∑ i ∈ J, ((completionStepProb d R J i : ℝ) : ℂ) •
      (occupationStep R J + occupationMean d (pivotStep R i) (J.erase i))

/-- `M_S`: the conditional mean at the root of the tree of orders of `S`. -/
noncomputable def rootMean (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  occupationMean S.card A S

/-- Section 3: `M` is positive definite on `J`, since `Γ` is; at the root, `(M_S)_SS ≻ 0` for a
supported `S`. -/
theorem rootMean_posDef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {S : Finset (Fin n)}
    (hrank : S.card < A.rank) (hμ : 0 < pivotLaw A S) :
    (principal (rootMean A S) S).PosDef := by
  sorry

/-- **Lemma 3.1 (Occupation bound).** For a supported `r`-set `S`,
`μ(S)² ≤ 4^{r-1} det M_S ∏_{j ∈ S} (M_S)_jj`. -/
theorem occupation_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    {S : Finset (Fin n)} (hS : S.card = r) (hrank : r < A.rank) (hμ : 0 < pivotLaw A S) :
    pivotLaw A S ^ 2 ≤
      4 ^ (r - 1) * (det (principal (rootMean A S) S)).re *
        ∏ j ∈ S, (rootMean A S j j).re := by
  sorry

end Proof
