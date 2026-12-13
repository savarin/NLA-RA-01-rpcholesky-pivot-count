/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.OccupationBound

/-!
# Conditional mean (paper, Lemma 4.1)

For every supported `r`-set `S`, with the ridge matrix `B₀ = A (A + (τ/r) I)⁻¹`, `τ = τ_r(A)`,

    det M_S ≤ e^r ν(S),        tr((B₀)_SS⁻¹ M_S) ≤ r.

The paper proves both by writing every residual on the tree as `X_J U X_J^* + E` (terminal
completion), AM–GM against `W = X^*X + (c/r) K`, and the orthogonal projection formula (ridge
comparison `C_S ⪯ (B₀)_SS`). The comparison also gives `(B₀)_SS ≻ 0`. Open in Lean.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- The ridge matrix `B₀ = A (A + (τ/r) I)⁻¹`, `τ = τ_r(A)`. -/
noncomputable def ridgeMatrix (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (r : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A * (A + ((tailEigenvalueSum A hA r / r : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹

/-- **Lemma 4.1 (Conditional mean), first claim.** `det M_S ≤ e^r ν(S)` for a supported `r`-set. -/
theorem conditionalMean_det_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    {S : Finset (Fin n)} (hS : S.card = r) (hrank : r < A.rank) (hμ : 0 < pivotLaw A S) :
    (det (principal (rootMean A S) S)).re ≤ Real.exp r * volumeLaw A hA.1 S := by
  sorry

/-- **Lemma 4.1 (Conditional mean), second claim.** `tr((B₀)_SS⁻¹ M_S) ≤ r` for a supported
`r`-set. -/
theorem conditionalMean_trace_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    {S : Finset (Fin n)} (hS : S.card = r) (hrank : r < A.rank) (hμ : 0 < pivotLaw A S) :
    (trace ((principal (ridgeMatrix A hA.1 r) S)⁻¹ * principal (rootMean A S) S)).re ≤ r := by
  sorry

/-- From the proof of Lemma 4.1: `C_S ⪯ (B₀)_SS` with `C_S ≻ 0`, so `(B₀)_SS ≻ 0` on a supported
`r`-set. -/
theorem principal_ridgeMatrix_posDef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    {S : Finset (Fin n)} (hS : S.card = r) (hrank : r < A.rank) (hμ : 0 < pivotLaw A S) :
    (principal (ridgeMatrix A hA.1 r) S).PosDef := by
  sorry

end Proof
