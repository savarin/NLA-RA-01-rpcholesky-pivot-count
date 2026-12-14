module

public import Proof.GaussianScalar
public import Proof.Spectral
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Linear changes of coordinates for circular Gaussians

Compute the real determinant by restriction of scalars. To rotate a single row to
one coordinate, diagonalize its rank-one Gram matrix. No simultaneous rotation
of the rows is required.
-/

@[expose] public section

namespace Proof.Gaussian

open Matrix MeasureTheory
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma map_matrix (T : Matrix ι ι ℂ) (hT : 0 < ‖T.det‖ ^ 2) :
    Measure.map (fun z => T *ᵥ z) volume =
      ENNReal.ofReal ((‖T.det‖ ^ 2)⁻¹) • (volume : Measure (ι → ℂ)) := by
  let L := (Matrix.toLin' T).restrictScalars ℝ
  have he : LinearMap.det L = ‖T.det‖ ^ 2 := by
    unfold L
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_eq]
    exact Complex.normSq_eq_norm_sq _
  have hn : LinearMap.det L ≠ 0 := by rw [he]; exact hT.ne'
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn
  rw [he, abs_of_pos (inv_pos.mpr hT)] at hm
  exact hm

omit [DecidableEq ι] in
lemma matrix_measurable (T : Matrix ι ι ℂ) : Measurable (fun z => T *ᵥ z) := by
  exact T.mulVecLin.continuous_of_finiteDimensional.measurable

lemma change_variables (T : Matrix ι ι ℂ) (hT : 0 < ‖T.det‖ ^ 2)
    {f : (ι → ℂ) → ℝ} (hf : Measurable f) :
    ∫ z, f (T *ᵥ z) = (‖T.det‖ ^ 2)⁻¹ * ∫ z, f z := by
  rw [← integral_map (matrix_measurable T).aemeasurable hf.aestronglyMeasurable,
    map_matrix T hT, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hT).le,
    smul_eq_mul]

lemma integrable_change (T : Matrix ι ι ℂ) (hT : 0 < ‖T.det‖ ^ 2)
    {f : (ι → ℂ) → ℝ} (hf : Integrable f) : Integrable (fun z => f (T *ᵥ z)) := by
  apply Integrable.comp_measurable _ (matrix_measurable T)
  rw [map_matrix T hT]
  exact hf.smul_measure ENNReal.ofReal_ne_top

lemma jacobian (T : Matrix ι ι ℂ) : (T * Tᴴ).det.re = ‖T.det‖ ^ 2 := by
  rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

lemma unitary_jacobian (U : unitary (Matrix ι ι ℂ)) :
    ‖(U : Matrix ι ι ℂ).det‖ ^ 2 = 1 := by
  rw [← jacobian, ← star_eq_conjTranspose, U.property.2, det_one, Complex.one_re]

omit [DecidableEq ι] in
lemma energy_eq (z : ι → ℂ) : (energy z : ℂ) = star z ⬝ᵥ z := by
  simp only [energy, Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply,
    Complex.star_def, Complex.conj_mul']

lemma unitary_energy (U : unitary (Matrix ι ι ℂ)) (z : ι → ℂ) :
    energy ((U : Matrix ι ι ℂ) *ᵥ z) = energy z := by
  apply Complex.ofReal_injective
  rw [energy_eq, energy_eq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    ← star_eq_conjTranspose, Unitary.coe_star_mul_self, one_mulVec]

omit [DecidableEq ι] in
lemma gram_dot (v z : ι → ℂ) :
    ((‖v ⬝ᵥ z‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ (vecMulVec (star v) v *ᵥ z) := by
  have he : vecMulVec (star v) v *ᵥ z = (v ⬝ᵥ z) • star v := by
    rw [vecMulVec_mulVec]
    ext i
    change star (v i) * (v ⬝ᵥ z) = (v ⬝ᵥ z) * star (v i)
    exact mul_comm _ _
  rw [he, dotProduct_smul, star_dotProduct_star, smul_eq_mul, Complex.star_def,
    Complex.mul_conj', Complex.ofReal_pow]

lemma rotate_row (v : ι → ℂ) (hv : 0 < energy v) :
    ∃ (U : unitary (Matrix ι ι ℂ)) (j : ι), ∀ z : ι → ℂ,
      ‖v ⬝ᵥ ((U : Matrix ι ι ℂ) *ᵥ z)‖ ^ 2 = energy v * ‖z j‖ ^ 2 := by
  let G := vecMulVec (star v) v
  have hG : G.IsHermitian := (posSemidef_vecMulVec_star_self v).1
  have ht : ∑ i, hG.eigenvalues i = energy v := by
    rw [← trace_inBasis hG.eigenvectorUnitary, inBasis_self hG, trace_vecMulVec,
      ← energy_eq, Complex.ofReal_re]
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ht.trans_ne hv.ne')
  have hr : Fintype.card {i // hG.eigenvalues i ≠ 0} ≤ 1 := by
    rw [← hG.rank_eq_card_non_zero_eigs]
    exact rank_vecMulVec_le _ _
  have hs := Fintype.card_le_one_iff_subsingleton.mp hr
  have hz (i : ι) (hi : i ≠ j) : hG.eigenvalues i = 0 := by
    by_contra hn
    exact hi (congrArg Subtype.val (hs.elim ⟨i, hn⟩ ⟨j, hj⟩))
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ => hz i)] at ht
  refine ⟨hG.eigenvectorUnitary, j, fun z => ?_⟩
  have hd := hG.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hd
  apply Complex.ofReal_injective
  rw [gram_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    ← star_eq_conjTranspose, hd, dotProduct]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ht,
      Pi.star_apply, Complex.star_def, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [mul_left_comm, Complex.conj_mul']
  · intro i _ hi
    simp [mulVec_diagonal, hz i hi]

omit [DecidableEq ι] in
lemma density_measurable : Measurable (density (ι := ι)) := by
  unfold density energy
  fun_prop

lemma loss_measurable (k : ℝ) : Measurable (loss k) := by
  unfold loss
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ measurable_const
  fun_prop

noncomputable def rowLoss (k : ℝ) (v z : ι → ℂ) :=
  loss k (‖v ⬝ᵥ z‖ ^ 2 / energy v) * density z

omit [DecidableEq ι] in
lemma rowLoss_measurable (k : ℝ) (v : ι → ℂ) : Measurable (rowLoss k v) := by
  refine Measurable.mul ((loss_measurable k).comp ?_) density_measurable
  unfold dotProduct
  fun_prop

omit [DecidableEq ι] in
lemma integral_rowLoss (k : ℝ) {v : ι → ℂ} (hv : 0 < energy v) :
    ∫ z, rowLoss k v z = Real.pi ^ Fintype.card ι := by
  classical
  obtain ⟨U, j, hj⟩ := rotate_row v hv
  have hc := change_variables (U : Matrix ι ι ℂ)
    (by rw [unitary_jacobian]; exact zero_lt_one) (rowLoss_measurable k v)
  rw [unitary_jacobian, inv_one, one_mul] at hc
  rw [← hc]
  have he (z : ι → ℂ) : rowLoss k v ((U : Matrix ι ι ℂ) *ᵥ z) =
      loss k (‖z j‖ ^ 2) * density z := by
    rw [rowLoss, hj, mul_div_cancel_left₀ _ hv.ne', density, unitary_energy]
    rfl
  simp_rw [he]
  exact integral_one_coordinate j (fun u => loss k (‖u‖ ^ 2)) (scalar_loss k)

end Proof.Gaussian
