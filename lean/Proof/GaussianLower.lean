module

public import Proof.GaussianCovariance
public import Proof.GaussianUpper

/-!
# Comparing a single product with its Gaussian moment

The affine minorant of the exponential integrates to at least one after
normalization. Each row costs one unit and the covariance change costs at
most r further units. The value of the loss at zero handles vanishing rows
pointwise, so there are no exceptional sets to track.
-/

@[expose] public section

namespace Proof.Gaussian

open Matrix MeasureTheory Real
open scoped ComplexOrder

variable {n r : ℕ} {S : Finset (Fin n)}

lemma product_tangent {x d m : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hm : ∀ i ∈ S, 0 < m i ∧ m i ≤ d i) {c : ℝ} (hc : 0 ≤ c) (r : ℕ) :
    (∏ i ∈ S, m i) * (2 * r + 1 - ∑ i ∈ S, loss (2 * r + 1) (x i / d i) - c) ≤
      Real.exp (2 * r) * (∏ i ∈ S, x i) * Real.exp (-c) := by
  let k : ℝ := 2 * r + 1
  let l := fun i => loss k (x i / d i)
  have hp : 0 ≤ ∏ i ∈ S, m i := Finset.prod_nonneg fun i hi => (hm i hi).1.le
  by_cases hpos : ∀ i ∈ S, 0 < x i
  · have hrow (i : Fin n) (hi : i ∈ S) : m i * Real.exp (-l i) ≤ x i := by
      obtain ⟨hmi, hdi⟩ := hm i hi
      have hd := hmi.trans_le hdi
      calc
        _ ≤ d i * Real.exp (-l i) := mul_le_mul_of_nonneg_right hdi (Real.exp_pos _).le
        _ ≤ d i * (x i / d i) := mul_le_mul_of_nonneg_left
          (exp_neg_loss_le k (div_pos (hpos i hi) hd)) hd.le
        _ = _ := mul_div_cancel₀ _ hd.ne'
    have hprod := Finset.prod_le_prod₀
      (fun i hi => mul_nonneg (hm i hi).1.le (Real.exp_pos (-l i)).le) hrow
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib] at hprod
    calc
      _ ≤ (∏ i ∈ S, m i) * Real.exp (2 * r - ∑ i ∈ S, l i - c) := by
        apply mul_le_mul_of_nonneg_left _ hp
        change 2 * (r : ℝ) + 1 - ∑ i ∈ S, l i - c ≤ _
        linarith [Real.add_one_le_exp (2 * (r : ℝ) - ∑ i ∈ S, l i - c)]
      _ = Real.exp (2 * r) * ((∏ i ∈ S, m i) * Real.exp (-∑ i ∈ S, l i)) * Real.exp (-c) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
        ring
      _ ≤ _ := by gcongr
  · push Not at hpos
    obtain ⟨i, hi, hxi⟩ := hpos
    have h0 : l i = k := by simp [l, loss, le_antisymm hxi (hx i)]
    have hk : k ≤ ∑ j ∈ S, l j := by
      rw [← h0]
      exact Finset.single_le_sum (fun j _ => loss_nonneg (by unfold k; positivity) (x j / d j)) hi
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos hp
      (sub_nonpos.mpr ((sub_nonpos.mpr hk).trans hc))) ?_
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun j _ => hx j)) (Real.exp_pos _).le

noncomputable def minorant (W : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n))
    (a : Fin n → ℝ) (r : ℕ) (z : Fin n → ℂ) :=
  (2 * r + 1) * density z - (∑ i ∈ S, rowLoss (2 * r + 1) (W i) z) -
    (∑ j, a j * (‖z j‖ ^ 2 * density z))

lemma minorant_le {V T : Matrix (Fin n) (Fin n) ℂ} {a m : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (he : ∀ z, energy (T *ᵥ z) = energy z + ∑ i, a i * ‖z i‖ ^ 2)
    (hm : ∀ i ∈ S, 0 < m i ∧ m i ≤ energy ((V * T) i)) (r : ℕ) (z : Fin n → ℂ) :
    (∏ i ∈ S, m i) * minorant (V * T) S a r z ≤ Real.exp (2 * r) * moment V S (T *ᵥ z) := by
  have hc : 0 ≤ ∑ i, a i * ‖z i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)
  have h := product_tangent (x := fun i => ‖(V * T) i ⬝ᵥ z‖ ^ 2)
    (fun i => sq_nonneg _) hm hc r
  have hde : density (T *ᵥ z) = Real.exp (-(∑ i, a i * ‖z i‖ ^ 2)) * density z := by
    rw [density, he, neg_add_rev, Real.exp_add, density]
  unfold minorant rowLoss moment
  simp only [← mul_assoc, ← Finset.sum_mul, ← sub_mul, mulVec_mulVec, hde]
  simpa only [mul_assoc, mulVec] using mul_le_mul_of_nonneg_right h (density_pos z).le

lemma integral_minorant {W : Matrix (Fin n) (Fin n) ℂ} {a : Fin n → ℝ}
    (hS : S.card = r) (ha : (∑ i, a i) ≤ r) (hw : ∀ i ∈ S, 0 < energy (W i)) :
    Integrable (minorant W S a r) ∧ π ^ n ≤ ∫ z, minorant W S a r z := by
  let k : ℝ := 2 * r + 1
  let f := fun i => rowLoss k (W i)
  let u := fun (i : Fin n) (z : Fin n → ℂ) => ‖z i‖ ^ 2 * density z
  let g := fun i z => a i * u i z
  have hd : (∫ z : Fin n → ℂ, density z) = π ^ n := by
    rw [integral_density, Fintype.card_fin]
  have hf (i : Fin n) (hi : i ∈ S) : (∫ z, f i z) = π ^ n := by
    rw [show f i = rowLoss k (W i) from rfl, integral_rowLoss k (hw i hi), Fintype.card_fin]
  have hu (i : Fin n) : (∫ z, u i z) = π ^ n := by
    simpa only [Fintype.card_fin] using
      integral_one_coordinate i (fun z => ‖z‖ ^ 2) scalar_moment
  have hg (i : Fin n) : (∫ z, g i z) = a i * π ^ n := by
    unfold g
    rw [integral_const_mul, hu]
  have hp := (pow_pos Real.pi_pos n).ne'
  have iden : Integrable (density (ι := Fin n)) := Integrable.of_integral_ne_zero (hd.trans_ne hp)
  have if' (i : Fin n) (hi : i ∈ S) : Integrable (f i) :=
    Integrable.of_integral_ne_zero ((hf i hi).trans_ne hp)
  have ig (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (g i) :=
    (Integrable.of_integral_ne_zero ((hu i).trans_ne hp)).const_mul (a i)
  have ia : Integrable (fun z => k * density z - ∑ i ∈ S, f i z) :=
    (iden.const_mul k).sub (integrable_finsetSum S if')
  refine ⟨ia.sub (integrable_finsetSum Finset.univ ig), ?_⟩
  change π ^ n ≤ ∫ z, (k * density z - ∑ i ∈ S, f i z) - ∑ i, g i z
  rw [integral_sub ia (integrable_finsetSum _ ig),
    integral_sub (iden.const_mul k) (integrable_finsetSum _ if'), integral_const_mul, hd,
    integral_finsetSum S if', integral_finsetSum Finset.univ ig,
    Finset.sum_congr rfl hf, Finset.sum_const, hS, nsmul_eq_mul]
  simp_rw [hg, ← Finset.sum_mul]
  unfold k
  linarith [mul_le_mul_of_nonneg_right ha (pow_pos Real.pi_pos n).le]

/-- The cost of the tilt and of the r rows together is at most 2r. -/
lemma lower_moment {V B M : Matrix (Fin n) (Fin n) ℂ} (hV : V * Vᴴ = B)
    (hi : Integrable (moment V S)) (hS : S.card = r) (hP : (principal B S).PosDef)
    (hM : (principal M S).PosDef)
    (htr : (trace ((principal B S)⁻¹ * principal M S)).re ≤ r) :
    (∏ i ∈ S, (M i i).re) * π ^ n ≤ Real.exp (2 * r) * ∫ z, moment V S z := by
  obtain ⟨T, a, hd, h0, ha, he, hm⟩ := comparison_factor hV hP hM htr
  obtain ⟨if', hle⟩ := integral_minorant hS ha
    (W := V * T) (fun i h => (hm i h).1.trans_le (hm i h).2)
  have ht := zero_lt_one.trans_le hd
  have it := integrable_change T ht hi
  have hp : 0 ≤ ∏ i ∈ S, (M i i).re := Finset.prod_nonneg fun i h => (hm i h).1.le
  have hnn : 0 ≤ ∫ z, moment V S z := integral_nonneg (moment_nonneg V S)
  calc
    _ ≤ (∏ i ∈ S, (M i i).re) * ∫ z, minorant (V * T) S a r z :=
      mul_le_mul_of_nonneg_left hle hp
    _ ≤ Real.exp (2 * r) * ∫ z, moment V S (T *ᵥ z) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_mono (if'.const_mul _) (it.const_mul _)
        (minorant_le h0 he (m := fun i => (M i i).re) hm r)
    _ ≤ _ := by
      rw [change_variables T ht (moment_measurable V S)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hnn (inv_le_one_of_one_le₀ hd)) (Real.exp_pos _).le

end Proof.Gaussian
