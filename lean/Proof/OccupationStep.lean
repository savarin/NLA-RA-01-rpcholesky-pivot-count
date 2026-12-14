module

public import Proof.DiagonalBound

/-!
# One level of the occupation estimate

A common determinant inequality and the elementary bound x ≤ exp(x-1)
combine the two entropy estimates of Section 3. After taking the weighted
mean, the linear terms cancel exactly.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

lemma trace_principal_weighted {ι : Type} (S : Finset (Fin n)) (W : Matrix S S ℂ)
    (J : Finset ι) (a : ι → ℝ) (X : ι → Matrix (Fin n) (Fin n) ℂ) :
    (trace (W * principal (∑ i ∈ J, (a i : ℂ) • X i) S)).re =
      ∑ i ∈ J, a i * (trace (W * principal (X i) S)).re := by
  have he : principal (∑ i ∈ J, (a i : ℂ) • X i) S =
      ∑ i ∈ J, (a i : ℂ) • principal (X i) S := by
    ext j k
    simp [principal, Matrix.sum_apply]
  rw [he, Matrix.mul_sum, trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma diag_weighted {ι : Type} (J : Finset ι) (a : ι → ℝ)
    (X : ι → Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    ((∑ i ∈ J, (a i : ℂ) • X i) j j).re = ∑ i ∈ J, a i * (X i j j).re := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
    Complex.re_ofReal_mul]

/-- The sum of the exponents left after charging one factor of four has mean zero. -/
lemma good_occupation_child {S : Finset (Fin n)} (hne : S.Nonempty)
    {M G : Matrix (Fin n) (Fin n) ℂ} (hM : (principal M S).PosDef)
    (a : Fin n → ℝ) (C : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (ha : ∀ i ∈ S, 0 < a i) (hs : ∑ i ∈ S, a i = 1)
    (he : M = ∑ i ∈ S, (a i : ℂ) • (G + C i))
    (hf : M = G + ∑ i ∈ S, (a i : ℂ) • C i) :
    ∃ i ∈ S, (trace ((principal M S)⁻¹ * principal (G + C i) S)).re +
        (∑ j ∈ S, (C i j j).re / (M j j).re) + (G i i).re / (M i i).re / a i ≤
          2 * S.card := by
  let W := (principal M S)⁻¹
  let u := fun i => (trace (W * principal (G + C i) S)).re
  let v := fun i => ∑ j ∈ S, (C i j j).re / (M j j).re
  let x := fun i => (G i i).re / (M i i).re
  have hu : ∑ i ∈ S, a i * u i = S.card := by
    have h := trace_principal_weighted S W S a (fun i => G + C i)
    rw [← he] at h
    unfold W at h
    rw [pd_inv_mul hM, trace_one, Complex.natCast_re, Fintype.card_coe] at h
    exact h.symm
  have hv : (∑ i ∈ S, a i * v i) + ∑ i ∈ S, x i = S.card := by
    unfold v
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ S, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne' : (M j j).re ≠ 0 :=
          (show 0 < (M j j).re from (Complex.lt_def.mp (hM.diag_pos (i := ⟨j,hj⟩))).1).ne'
        have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => (B j j).re) hf
        change (M j j).re = (G j j + (∑ i ∈ S, (a i : ℂ) • C i) j j).re at h
        rw [Complex.add_re, diag_weighted] at h
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div]
        unfold x
        rw [← add_div, add_comm, ← h, div_self hne']
      _ = _ := by simp
  by_contra! hbad
  have hlt : ∑ i ∈ S, a i * (2 * S.card) <
      ∑ i ∈ S, a i * (u i + v i + x i / a i) :=
    Finset.sum_lt_sum_of_nonempty hne fun i hi => mul_lt_mul_of_pos_left (hbad i hi) (ha i hi)
  have hcancel : ∑ i ∈ S, a i * (x i / a i) = ∑ i ∈ S, x i :=
    Finset.sum_congr rfl fun i hi => mul_div_cancel₀ _ (ha i hi).ne'
  simp_rw [mul_add, Finset.sum_add_distrib] at hlt
  rw [← Finset.sum_mul, hs, one_mul, hu, hcancel] at hlt
  linarith

lemma child_diag_product {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    {M C : Matrix (Fin n) (Fin n) ℂ} (hM : (principal M S).PosDef)
    (hC : C.PosSemidef) (hc : C i i = 0) :
    ∏ j ∈ S.erase i, (C j j).re ≤ (∏ j ∈ S.erase i, (M j j).re) *
      Real.exp ((∑ j ∈ S, (C j j).re / (M j j).re) - (S.erase i).card) := by
  let f := fun j => (C j j).re / (M j j).re
  have he : (∑ j ∈ S, f j) - (S.erase i).card = ∑ j ∈ S.erase i, (f j - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.add_sum_erase S f hi, show f i = 0 by simp [f, hc], zero_add]
  rw [he, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => re_diag_nonneg hC j) fun j hj => ?_
  have hm : 0 < (M j j).re :=
    (Complex.lt_def.mp (hM.diag_pos (i := ⟨j, Finset.mem_of_mem_erase hj⟩))).1
  rw [mul_comm, ← div_le_iff₀ hm]
  simpa [f] using Real.add_one_le_exp (f j - 1)

lemma occupation_scalar {a z g m d D p P C y q : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hm : 0 < m) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : 0 ≤ p) (hP : 0 ≤ P) (hd : g * d ≤ g / m * D * Real.exp y)
    (hdiag : p ≤ P * Real.exp q) (hcost : y + q + g / m / a - 2 ≤ 0)
    (hz : z ^ 2 ≤ C * d * p) :
    (g * z / a) ^ 2 ≤ 4 * C * D * (m * P) := by
  have hd' : d ≤ D / m * Real.exp y := by
    apply le_of_mul_le_mul_left _ hg
    exact hd.trans_eq (by ring)
  let u := g / m / a
  have hu : u ^ 2 ≤ 4 * Real.exp (u - 2) := by
    have h : u / 2 ≤ Real.exp (u / 2 - 1) := by
      simpa using Real.add_one_le_exp (u / 2 - 1)
    have hh := pow_le_pow_left₀ (by unfold u; positivity) h 2
    rw [sq (Real.exp _), ← Real.exp_add, show u / 2 - 1 + (u / 2 - 1) = u - 2 by ring] at hh
    linarith
  have hk : Real.exp y * Real.exp q * u ^ 2 ≤ 4 := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (by unfold u; linarith)) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (mul_one _)
  calc
    _ = (g / a) ^ 2 * z ^ 2 := by ring
    _ ≤ (g / a) ^ 2 * (C * (D / m * Real.exp y) * (P * Real.exp q)) :=
      mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hd' hC) hdiag hp (by positivity))) (sq_nonneg _)
    _ = C * D * (m * P) * (Real.exp y * Real.exp q * u ^ 2) := by
      unfold u
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (by ring)

end Proof
