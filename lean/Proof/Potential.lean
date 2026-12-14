module

public import Proof.SetResidual
public import Proof.TraceDrift

/-!
# Determinant potential

Two expansions of the same block determinant handle both volume sampling and
the contraction in one step. The common comparison matrix is D = R (I + tR)⁻¹.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- The potential `P(R) = det(I + tR)` of Section 6. -/
noncomputable def potential (t : ℝ) (R : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (det (1 + t • R)).re

/-- `P(R) > 0` for `R ⪰ 0` and `t ≥ 0`, since `I + tR ≻ 0`. -/
theorem potential_pos {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    0 < potential t R := by
  have h : (1 + t • R).PosDef := PosDef.one.add_posSemidef (hR.smul ht)
  exact (Complex.lt_def.mp h.det_pos).1

noncomputable def damped (t : ℝ) (R : Matrix (Fin n) (Fin n) ℂ) :=
  R * (1 + t • R)⁻¹

lemma det_inBasis {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (x : ι → ℝ) :
    (inBasis U x).det = ((∏ i, x i : ℝ) : ℂ) := by
  rw [inBasis, Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm, ← det_mul,
    U.property.2, det_one, one_mul, det_diagonal, Complex.ofReal_prod]

variable {R : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}

lemma potential_matrix (h : R.IsHermitian) (t : ℝ) :
    1 + t • R = inBasis h.eigenvectorUnitary (fun i => 1 + t * h.eigenvalues i) := by
  rw [inBasis_add _ (fun _ => 1) (fun i => t * h.eigenvalues i), inBasis_one,
    inBasis_smul, inBasis_self h, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

lemma potential_eq_prod (h : R.IsHermitian) (t : ℝ) :
    potential t R = ∏ i, (1 + t * h.eigenvalues i) := by
  rw [potential, potential_matrix h, det_inBasis, Complex.ofReal_re]

lemma potential_coe (h : R.IsHermitian) (t : ℝ) :
    (potential t R : ℂ) = (1 + t • R).det := by
  rw [potential_eq_prod h, potential_matrix h, det_inBasis]

lemma damped_spectral (hR : R.PosSemidef) (ht : 0 ≤ t) :
    damped t R = inBasis hR.1.eigenvectorUnitary
      (fun i => hR.1.eigenvalues i / (1 + t * hR.1.eigenvalues i)) := by
  have hn : ∀ i, 1 + t * hR.1.eigenvalues i ≠ 0 :=
    fun i => (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hR.eigenvalues_nonneg i))).ne'
  rw [damped, potential_matrix hR.1, inBasis_inv _ _ hn]
  have h := inBasis_mul hR.1.eigenvectorUnitary hR.1.eigenvalues
    (fun i => (1 + t * hR.1.eigenvalues i)⁻¹)
  rw [inBasis_self hR.1] at h
  simpa only [div_eq_mul_inv] using h.symm

lemma damped_psd (hR : R.PosSemidef) (ht : 0 ≤ t) : (damped t R).PosSemidef := by
  rw [damped_spectral hR ht]
  exact inBasis_psd _ _ fun i => div_nonneg (hR.eigenvalues_nonneg i)
    (add_nonneg zero_le_one (mul_nonneg ht (hR.eigenvalues_nonneg i)))

lemma damped_identity (hR : R.PosSemidef) (ht : 0 ≤ t) :
    R - t • (R * (1 + t • R)⁻¹ * R) = damped t R := by
  have hp : (1 + t • R).PosDef := PosDef.one.add_posSemidef (hR.smul ht)
  have h := Matrix.nonsing_inv_mul_cancel_right (1 + t • R) R
    ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at h
  exact sub_eq_iff_eq_add.mpr h.symm

/-- Eliminate the upper left or lower right block, respectively. -/
lemma det_potential_block {ι : Type} [Fintype ι] [DecidableEq ι]
    (hR : R.PosSemidef) (ht : 0 ≤ t) (u : ι → Fin n)
    (hu : (R.submatrix u u).det ≠ 0) :
    (R.submatrix u u).det *
      (1 + t • (R - R.submatrix id u * (R.submatrix u u)⁻¹ * R.submatrix u id)).det =
      (1 + t • R).det * ((damped t R).submatrix u u).det := by
  let G := R.submatrix u u
  let B := R.submatrix u id
  let C := R.submatrix id u
  let H := 1 + t • R
  have hp : H.PosDef := PosDef.one.add_posSemidef (hR.smul ht)
  let _ := hp.isUnit.invertible
  let _ := ((Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hu)).invertible
  have h₁ : H - t • C * G⁻¹ * B = 1 + t • (R - C * G⁻¹ * B) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, smul_sub, ← add_sub_assoc]
  have h₂ : G - B * H⁻¹ * (t • C) = (damped t R).submatrix u u := by
    rw [Matrix.mul_smul, ← damped_identity hR ht]
    have he : (R * H⁻¹ * R).submatrix u u = B * H⁻¹ * C := by
      rw [submatrix_mul _ _ u id u Function.bijective_id,
        submatrix_mul _ _ u id id Function.bijective_id, submatrix_id_id]
    change G - t • (B * H⁻¹ * C) = G - t • ((R * H⁻¹ * R).submatrix u u)
    rw [he]
  have he := (det_fromBlocks₁₁ G B (t • C) H).symm.trans (det_fromBlocks₂₂ G B (t • C) H)
  rw [invOf_eq_nonsing_inv, invOf_eq_nonsing_inv, h₁, h₂] at he
  exact he

lemma det_mul_potential_set (hR : R.PosSemidef) (ht : 0 ≤ t) {S : Finset (Fin n)}
    (hS : (principal R S).PosDef) :
    (principal R S).det.re * potential t (setResidual R S) =
      potential t R * (principal (damped t R) S).det.re := by
  have he : (principal R S).det * (1 + t • setResidual R S).det =
      (1 + t • R).det * (principal (damped t R) S).det :=
    det_potential_block hR ht (Subtype.val : S → Fin n) hS.det_pos.ne'
  rw [← potential_coe (setResidual_posSemidef hR hS).1, ← potential_coe hR.1] at he
  have he' := congrArg Complex.re he
  rwa [Complex.re_mul_ofReal, Complex.re_ofReal_mul] at he'

lemma diag_mul_potential_pivot (hR : R.PosSemidef) (ht : 0 ≤ t) (i : Fin n) :
    (R i i).re * potential t (pivotStep R i) = potential t R * (damped t R i i).re := by
  by_cases hi : R i i = 0
  · have hr : ∀ j, R i j = 0 := fun j => by
      rw [← hR.1.apply i j, col_zero_of_diag_zero hR hi, star_zero]
    simp [hi, damped, Matrix.mul_apply, hr]
  let u := fun _ : Unit => i
  have hd : (R.submatrix u u).det ≠ 0 := by rw [det_unique]; exact hi
  have he := det_potential_block hR ht u hd
  have hs : R - R.submatrix id u * (R.submatrix u u)⁻¹ * R.submatrix u id = pivotStep R i := by
    ext a b
    simp [u, Matrix.mul_apply, Ring.inverse_eq_inv, pivotStep, vecMulVec_apply,
      mul_comm, mul_assoc]
  rw [hs, det_unique (n := Unit), det_unique (n := Unit),
    ← potential_coe (pivotStep_posSemidef hR i).1, ← potential_coe hR.1] at he
  have he' := congrArg Complex.re he
  rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul] at he'
  exact he'

lemma expectation_potential_one (hR : R.PosSemidef) (ht : 0 ≤ t) (h0 : R ≠ 0) :
    expectation (potential t) 1 R = potential t R * (trace (damped t R)).re / (trace R).re := by
  rw [expectation.eq_2, ite_eq_right h0, re_trace_eq_sum_diag (damped t R), Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expectation.eq_1, div_mul_eq_mul_div, diag_mul_potential_pivot hR ht]

lemma trace_damped_le (hR : R.PosSemidef) (ht : 0 ≤ t) :
    (trace (damped t R)).re ≤ (trace R).re := by
  rw [damped_spectral hR ht, trace_inBasis, trace_re_eq_sum_eigenvalues hR.1]
  exact Finset.sum_le_sum fun i _ => div_le_self (hR.eigenvalues_nonneg i)
    (le_add_of_nonneg_right (mul_nonneg ht (hR.eigenvalues_nonneg i)))

lemma trace_damped_le_tail (hR : R.PosSemidef) (ht : 0 < t) (r : ℕ) :
    (trace (damped t R)).re ≤ (r : ℝ) / t + tailEigenvalueSum R hR.1 r := by
  rw [damped_spectral hR ht.le, trace_inBasis, ← Finset.sum_add_sum_compl (headIndices n r),
    tail_eq_sum_compl]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ => div_le_self (hR.eigenvalues_nonneg i)
    (le_add_of_nonneg_right (mul_nonneg ht.le (hR.eigenvalues_nonneg i))))
  calc
    _ ≤ ∑ _i ∈ headIndices n r, (1 : ℝ) / t := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hp := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.le (hR.eigenvalues_nonneg i))
      rw [div_le_div_iff₀ hp ht]
      linarith
    _ ≤ _ := by
      rw [← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_headIndices_le n r) ht.le

lemma one_add_sum_le_prod {ι : Type} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith [hx a]))
    nlinarith [mul_nonneg (hx a) (Finset.sum_nonneg fun i (_ : i ∈ s) => hx i)]

lemma one_add_trace_le_potential (hR : R.PosSemidef) (ht : 0 ≤ t) :
    1 + t * (trace R).re ≤ potential t R := by
  rw [potential_eq_prod hR.1, trace_re_eq_sum_eigenvalues hR.1, Finset.mul_sum]
  exact one_add_sum_le_prod _ _ fun i => mul_nonneg ht (hR.eigenvalues_nonneg i)

lemma one_le_potential (hR : R.PosSemidef) (ht : 0 ≤ t) : 1 ≤ potential t R :=
  (le_add_of_nonneg_right (mul_nonneg ht (re_trace_nonneg hR))).trans
    (one_add_trace_le_potential hR ht)

end Proof
