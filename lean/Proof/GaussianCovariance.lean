module

public import Proof.GaussianChange
public import Proof.Determinant
public import Proof.Potential

/-!
# Covariances for the common Gaussian and for each comparison

The input to the common matrix V has independent standard coordinates. Lift
a prescribed covariance increment on a set of rows back to this input space
using the right inverse Lᴴ(LLᴴ)⁻¹ of those rows. This avoids inverting B.
-/

@[expose] public section

namespace Proof.Gaussian

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

noncomputable def factor (U : unitary (Matrix (Fin n) (Fin n) ℂ)) (x : Fin n → ℝ) :=
  (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i => (Real.sqrt (x i) : ℂ))

lemma factor_cov (U : unitary (Matrix (Fin n) (Fin n) ℂ)) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : factor U x * (factor U x)ᴴ = inBasis U x := by
  let D := diagonal (fun i => (Real.sqrt (x i) : ℂ))
  have hd : Dᴴ = D := by
    ext i j
    by_cases h : i = j <;> simp [D, h, Ne.symm]
  have he : D * D = diagonal (fun i => (x i : ℂ)) := by
    unfold D
    rw [diagonal_mul_diagonal]
    simp only [← Complex.ofReal_mul, Real.mul_self_sqrt (hx _)]
  change ((U : Matrix (Fin n) (Fin n) ℂ) * D) * (_ * D)ᴴ = _
  rw [conjTranspose_mul, hd, ← Matrix.mul_assoc, Matrix.mul_assoc _ D D, he,
    inBasis, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

lemma factor_energy (U : unitary (Matrix (Fin n) (Fin n) ℂ)) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (z : Fin n → ℂ) :
    energy (factor U x *ᵥ z) = ∑ i, x i * ‖z i‖ ^ 2 := by
  rw [factor, ← mulVec_mulVec, unitary_energy, energy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hx i)]

variable {B H : Matrix (Fin n) (Fin n) ℂ} {r : ℕ}

lemma common_factor (hB : B.PosSemidef) (hBI : (1 - B).PosSemidef)
    (htr : (trace B).re ≤ 2 * r) :
    ∃ (V : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ),
      V * Vᴴ = B ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≤ 1) ∧ (∑ i, b i) ≤ 2 * r ∧
      ∀ z, energy (V *ᵥ z) = ∑ i, b i * ‖z i‖ ^ 2 := by
  let U := hB.1.eigenvectorUnitary
  let b := hB.1.eigenvalues
  have he : inBasis U b = B := inBasis_self hB.1
  refine ⟨factor U b, b, (factor_cov U hB.eigenvalues_nonneg).trans he,
    hB.eigenvalues_nonneg, ?_, ?_, factor_energy U hB.eigenvalues_nonneg⟩
  · have h : (inBasis U (fun i => 1 - b i)).PosSemidef := by
      rw [inBasis_sub _ (fun _ => 1) b, inBasis_one, he]
      exact hBI
    rw [inBasis, Unitary.conjStarAlgAut_apply] at h
    have hu : IsUnit (U : Matrix (Fin n) (Fin n) ℂ) := Unitary.isUnit_coe
    have hd := posSemidef_diagonal_iff.mp (hu.posSemidef_star_right_conjugate_iff.mp h)
    exact fun i => sub_nonneg.mp (Complex.zero_le_real.mp (hd i))
  · rwa [← trace_inBasis U, he]

/-- The input transformation adds H to the identity covariance. -/
lemma enlarged_factor (hH : H.PosSemidef) (htr : (trace H).re ≤ r) :
    ∃ (T : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℝ),
      T * Tᴴ = 1 + H ∧ 1 ≤ ‖T.det‖ ^ 2 ∧ (∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ r ∧
      ∀ z, energy (T *ᵥ z) = energy z + ∑ i, a i * ‖z i‖ ^ 2 := by
  let U := hH.1.eigenvectorUnitary
  let a := hH.1.eigenvalues
  have he : inBasis U a = H := inBasis_self hH.1
  have hp : ∀ i, 1 ≤ 1 + a i := fun i => le_add_of_nonneg_right (hH.eigenvalues_nonneg i)
  have h0 : ∀ i, 0 ≤ 1 + a i := fun i => zero_le_one.trans (hp i)
  refine ⟨factor U (fun i => 1 + a i), a, ?_, ?_, hH.eigenvalues_nonneg, ?_, ?_⟩
  · rw [factor_cov U h0, inBasis_add _ (fun _ => 1) a, inBasis_one, he]
  · rw [← jacobian, factor_cov U h0, det_inBasis, Complex.ofReal_re]
    exact Finset.one_le_prod₀ (fun i _ => hp i)
  · rwa [← trace_inBasis U, he]
  · intro z
    rw [factor_energy U h0, energy, ← Finset.sum_add_distrib]
    simp only [add_mul, one_mul]

/-- A covariance increment M on the selected rows costs exactly tr((LLᴴ)⁻¹ M). -/
lemma lift_covariance {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι (Fin n) ℂ) {P M : Matrix ι ι ℂ} (hP : P.PosDef)
    (he : L * Lᴴ = P) (hM : M.PosDef) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.PosSemidef ∧
      trace H = trace (P⁻¹ * M) ∧ L * (1 + H) * Lᴴ = P + M := by
  let W := Lᴴ * P⁻¹
  have hw : L * W = 1 := by rw [show W = Lᴴ * P⁻¹ from rfl, ← Matrix.mul_assoc, he, pd_mul_inv hP]
  have hw' : Wᴴ * W = P⁻¹ := by
    have ht : Wᴴ = P⁻¹ * L := by
      rw [show W = Lᴴ * P⁻¹ from rfl, conjTranspose_mul, hP.inv.1.eq, conjTranspose_conjTranspose]
    rw [ht, Matrix.mul_assoc, hw, Matrix.mul_one]
  have hw'' : Wᴴ * Lᴴ = 1 := by rw [← conjTranspose_mul, hw, conjTranspose_one]
  refine ⟨W * M * Wᴴ, hM.posSemidef.mul_mul_conjTranspose_same W, ?_, ?_⟩
  · rw [trace_mul_cycle, hw']
  · rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, he, ← Matrix.mul_assoc L,
      ← Matrix.mul_assoc L, hw, Matrix.one_mul, Matrix.mul_assoc M, hw'', Matrix.mul_one]

lemma row_energy {ι : Type} (L : Matrix ι (Fin n) ℂ) (i : ι) :
    energy (L i) = ((L * Lᴴ) i i).re := by
  simp only [energy, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj', Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]


/-- The transformed row norms dominate the target diagonal entries. -/
lemma comparison_factor {V M : Matrix (Fin n) (Fin n) ℂ} (hV : V * Vᴴ = B)
    {S : Finset (Fin n)} (hP : (principal B S).PosDef) (hM : (principal M S).PosDef)
    (htr : (trace ((principal B S)⁻¹ * principal M S)).re ≤ r) :
    ∃ (T : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℝ),
      1 ≤ ‖T.det‖ ^ 2 ∧ (∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ r ∧
      (∀ z, energy (T *ᵥ z) = energy z + ∑ i, a i * ‖z i‖ ^ 2) ∧
      ∀ i ∈ S, 0 < (M i i).re ∧ (M i i).re ≤ energy ((V * T) i) := by
  let L : Matrix S (Fin n) ℂ := V.submatrix (↑) id
  have he : L * Lᴴ = principal B S := by rw [← hV]; rfl
  obtain ⟨H, hH, ht, hc⟩ := lift_covariance L hP he hM
  obtain ⟨T, a, hT, hd, h0, ha, hz⟩ := enlarged_factor hH (r := r) (by rwa [ht])
  refine ⟨T, a, hd, h0, ha, hz, fun i hi => ?_⟩
  let j : S := ⟨i, hi⟩
  have hp : 0 < (principal B S j j).re := (Complex.lt_def.mp (hP.diag_pos (i := j))).1
  refine ⟨(Complex.lt_def.mp (hM.diag_pos (i := j))).1, ?_⟩
  change (principal M S j j).re ≤ energy ((L * T) j)
  rw [row_energy, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc L T Tᴴ, hT, hc,
    Matrix.add_apply, Complex.add_re]
  exact le_add_of_nonneg_left hp.le

end Proof.Gaussian
