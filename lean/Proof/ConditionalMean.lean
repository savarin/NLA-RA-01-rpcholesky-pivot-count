/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.MeanDet
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Conditional mean (paper, Lemma 4.1)

For every supported `r`-set `S`, with the ridge matrix `B₀ = A (A + (τ/r) I)⁻¹`, `τ = τ_r(A)`,

    det M_S ≤ e^r ν(S),        tr((B₀)_SS⁻¹ M_S) ≤ r.

Terminal completion gives a common weight W with tr(W M_S) ≤ r. A determinant comparison
gives the first bound. The Schur complement of a positive block matrix gives the second
by showing that W dominates the inverse of the principal ridge block.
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

/-- With a positive regularizer, B₀ dominates a positive scalar multiple of A.
This suffices for definiteness on supported blocks without using the determinant estimate. -/
lemma ridge_lower {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    (hξ : 0 < tailEigenvalueSum A hA.1 r / r) :
    ∃ c : ℝ, 0 < c ∧ (ridgeMatrix A hA.1 r - (c : ℂ) • A).PosSemidef := by
  let ξ := tailEigenvalueSum A hA.1 r / r
  let c := ((trace A).re + ξ)⁻¹
  have ht : 0 < (trace A).re + ξ := add_pos_of_nonneg_of_pos (re_trace_nonneg hA) hξ
  refine ⟨c, inv_pos.mpr ht, ?_⟩
  let x := hA.1.eigenvalues
  let U := hA.1.eigenvectorUnitary
  have hc : (c : ℂ) • A = inBasis U (fun i => c * x i) := by
    rw [inBasis_smul, inBasis_self hA.1]
  rw [hc, ridgeMatrix, ridge_spectral hA hξ, ← inBasis_sub]
  refine inBasis_psd _ _ fun i => sub_nonneg.mpr ?_
  have hx : x i ≤ (trace A).re := by
    rw [hA.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    change x i ≤ ∑ j, x j
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  change ((trace A).re + ξ)⁻¹ * x i ≤ x i / (x i + ξ)
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (hA.eigenvalues_nonneg i)
    (add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hξ) (by gcongr)

/-- From the proof of Lemma 4.1: `C_S ⪯ (B₀)_SS` with `C_S ≻ 0`, so `(B₀)_SS ≻ 0` on a supported
`r`-set. -/
theorem principal_ridgeMatrix_posDef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    {S : Finset (Fin n)} (hS : S.card = r) (hrank : r < A.rank) (hμ : 0 < pivotLaw A S) :
    (principal (ridgeMatrix A hA.1 r) S).PosDef := by
  have hp := principal_posDef_of_pivotLaw_pos hA (hS ▸ hrank) hμ
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · have : IsEmpty ↥S := by rw [Finset.card_eq_zero.mp (hS.trans h0)]; infer_instance
    exact posDef_iff_dotProduct_mulVec.mpr ⟨Subsingleton.elim _ _,
      fun x hx => (hx (Subsingleton.elim _ _)).elim⟩
  obtain ⟨c, hc, hdiff⟩ := ridge_lower hA
    (div_pos (tailEigenvalueSum_pos hA hrank) (by exact_mod_cast hr))
  have hd := hdiff.submatrix ((↑) : S → Fin n)
  rw [submatrix_sub, submatrix_smul] at hd
  have he := (hp.smul (Complex.zero_lt_real.mpr hc)).add_posSemidef hd
  change ((c : ℂ) • principal A S +
    (principal (ridgeMatrix A hA.1 r) S - (c : ℂ) • principal A S)).PosDef at he
  rwa [add_sub_cancel] at he

/-- For a positive regularizer the Schur complement gives
`B_SS⁻¹ ⪯ Xᴴ X + ξ G⁻¹`. Use the columns P of the identity selected by S and
Y = (A + ξ I) P G⁻¹, so B Y = X and Pᴴ B Y = I. -/
lemma ridge_inverse_le_weight {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {S : Finset (Fin n)} (hp : (principal A S).PosDef) {r : ℕ}
    (hb : (principal (ridgeMatrix A hA.1 r) S).PosDef)
    (hξ : 0 < tailEigenvalueSum A hA.1 r / r) :
    (meanWeight A S (tailEigenvalueSum A hA.1 r / r) -
      (principal (ridgeMatrix A hA.1 r) S)⁻¹).PosSemidef := by
  let ξ := tailEigenvalueSum A hA.1 r / r
  let B := ridgeMatrix A hA.1 r
  let H := A + (ξ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  let P := columns (1 : Matrix (Fin n) (Fin n) ℂ) S
  let K := (principal A S)⁻¹
  let X := extensionMatrix A S
  let Y := H * P * K
  have hB : B.PosSemidef := by
    unfold B ridgeMatrix
    rw [ridge_spectral hA hξ]
    exact inBasis_psd _ _ fun i => div_nonneg (hA.eigenvalues_nonneg i)
      (add_nonneg (hA.eigenvalues_nonneg i) hξ.le)
  have hH : H.PosDef :=
    PosDef.posSemidef_add hA (PosDef.one.smul (Complex.zero_lt_real.mpr hξ))
  have hBH : B * H = A := by
    change A * H⁻¹ * H = A
    rw [Matrix.mul_assoc, pd_inv_mul hH, Matrix.mul_one]
  have hP : ∀ D : Matrix (Fin n) (Fin n) ℂ, D * P = columns D S :=
    fun D => mul_submatrix_one (Equiv.refl _) ((↑) : S → Fin n) D
  have hP' : ∀ D : Matrix (Fin n) S ℂ,
      Pᴴ * D = D.submatrix ((↑) : S → Fin n) id := by
    intro D
    unfold P
    rw [columns_adjoint isHermitian_one]
    exact one_submatrix_mul _ (Equiv.refl _) D
  have hBY : B * Y = X := by
    unfold Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBH, hP]
    rfl
  have hPX : Pᴴ * X = 1 := (hP' X).trans (extension_rows hp)
  have hpp : Pᴴ * (B * P) = principal B S := by rw [hP, hP']; rfl
  have hyp : Yᴴ * (B * P) = 1 := by
    have h := congrArg Matrix.conjTranspose hPX
    rw [← hBY, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hB.1.eq, conjTranspose_one, Matrix.mul_assoc] at h
    exact h
  have hy : Y = X + (ξ : ℂ) • (P * K) := by
    unfold Y H
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_mul, hP A, Matrix.smul_mul]
    rfl
  have hyy : Yᴴ * (B * Y) = meanWeight A S ξ := by
    rw [hBY, hy, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hPX, Matrix.mul_one]
    have hk : Kᴴ = K := hp.inv.1.eq
    rw [hk, Complex.star_def, Complex.conj_ofReal]
    rfl
  have hblock :
      (fromBlocks (principal B S) 1 (1 : Matrix S S ℂ) (meanWeight A S ξ)).PosSemidef := by
    have hh := hB.conjTranspose_mul_mul_same (fromCols P Y)
    rw [Matrix.mul_assoc, conjTranspose_fromCols_eq_fromRows_conjTranspose, mul_fromCols,
      fromRows_mul_fromCols, hpp, hyp, hyy, hBY, hPX] at hh
    exact hh
  let _ := hb.isUnit.invertible
  have hh := (PosDef.fromBlocks₁₁ (1 : Matrix S S ℂ) (meanWeight A S ξ) hb).mp
    (by rw [conjTranspose_one]; exact hblock)
  rwa [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hh

/-- **Lemma 4.1 (Conditional mean), first claim.** `det M_S ≤ e^r ν(S)` for a supported `r`-set. -/
theorem conditionalMean_det_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    {S : Finset (Fin n)} (hS : S.card = r) (hrank : r < A.rank) (hμ : 0 < pivotLaw A S) :
    (det (principal (rootMean A S) S)).re ≤ Real.exp r * volumeLaw A hA.1 S := by
  subst r
  rcases Nat.eq_zero_or_pos S.card with h0 | hr
  · rw [Finset.card_eq_zero.mp h0]
    simp [volumeLaw, esymmEigenvalues]
  have hp := principal_posDef_of_pivotLaw_pos hA hrank hμ
  have hm := rootMean_posDef hA hrank hμ
  let c := (trace (setResidual A S)).re
  let ξ := c / S.card
  have hc : 0 < c := (tailEigenvalueSum_pos hA hrank).trans_le (terminal_cost_ge_tail hA hp)
  have hr' : 0 < (S.card : ℝ) := by exact_mod_cast hr
  have hξ : 0 < ξ := div_pos hc hr'
  have he : ξ * S.card = c := div_mul_cancel₀ _ hr'.ne'
  have hw := meanWeight_pd hp hξ
  have h1 := root_weight_bound hA hp hξ.le he.le
  have h2 := det_mul_le_exp_trace hw.posSemidef hm.posSemidef
  rw [Fintype.card_coe] at h2
  have h3 := h2.trans (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h1))
  have h4 := esymm_le_weight hA hp hξ he
  have h5 := (Complex.lt_def.mp hm.det_pos).1.le
  have h6 := (Complex.lt_def.mp hp.det_pos).1.le
  rw [volumeLaw, ← mul_div_assoc, le_div_iff₀ (esymmEigenvalues_pos hA hrank.le)]
  refine (mul_le_mul_of_nonneg_left h4 h5).trans ?_
  have hh := mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.exp_pos _).le h6 :
    0 ≤ Real.exp S.card * (principal A S).det.re)
  rw [mul_one] at hh
  exact le_trans (le_of_eq (by ring)) hh

/-- **Lemma 4.1 (Conditional mean), second claim.** `tr((B₀)_SS⁻¹ M_S) ≤ r` for a supported
`r`-set. -/
theorem conditionalMean_trace_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    {S : Finset (Fin n)} (hS : S.card = r) (hrank : r < A.rank) (hμ : 0 < pivotLaw A S) :
    (trace ((principal (ridgeMatrix A hA.1 r) S)⁻¹ * principal (rootMean A S) S)).re ≤ r := by
  subst r
  rcases Nat.eq_zero_or_pos S.card with h0 | hr
  · rw [Finset.card_eq_zero.mp h0]
    simp [trace]
  have hp := principal_posDef_of_pivotLaw_pos hA hrank hμ
  have hm := rootMean_posDef hA hrank hμ
  have hb := principal_ridgeMatrix_posDef hA rfl hrank hμ
  have hr' : 0 < (S.card : ℝ) := by exact_mod_cast hr
  have hξ := div_pos (tailEigenvalueSum_pos hA hrank) hr'
  refine (trace_mul_mono_left hm.posSemidef (ridge_inverse_le_weight hA hp hb hξ)).trans ?_
  exact root_weight_bound hA hp hξ.le
    ((div_mul_cancel₀ _ hr'.ne').le.trans (terminal_cost_ge_tail hA hp))

end Proof
