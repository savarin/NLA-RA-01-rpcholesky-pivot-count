module

public import Proof.GaussianChange
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Bounding the sum of Gaussian moments

Sum the products before integrating. All summands have the same input and
fit in the expansion of a single product. This also proves integrability
of each summand, including for a singular covariance.
-/

@[expose] public section

namespace Proof.Gaussian

open Matrix MeasureTheory Real

variable {n r : ℕ}

lemma chord {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1 - x / 2)⁻¹ ≤ Real.exp (x * Real.log 2) := by
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)
    (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (sub_nonneg.mpr hx') hx (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.log_one, one_div,
    Real.log_inv, show (1 - x) * 1 + x * (2 : ℝ)⁻¹ = 1 - x / 2 by ring] at hc
  rw [← Real.log_le_iff_le_exp (inv_pos.mpr (by linarith : 0 < 1 - x / 2)), Real.log_inv]
  linarith

lemma prod_inverse_le {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, b i ≤ 1)
    (ht : (∑ i, b i) ≤ 2 * r) : ∏ i, (1 - b i / 2)⁻¹ ≤ 4 ^ r := by
  have hp (i : Fin n) : 0 < 1 - b i / 2 := by linarith [hb' i]
  calc
    _ ≤ ∏ i, Real.exp (b i * Real.log 2) :=
      Finset.prod_le_prod₀ (fun i _ => (inv_pos.mpr (hp i)).le)
        (fun i _ => chord (hb i) (hb' i))
    _ ≤ Real.exp (2 * r * Real.log 2) := by
      rw [← Real.exp_sum, ← Finset.sum_mul, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right ht (Real.log_nonneg (by norm_num))
    _ = 4 ^ r := by
      rw [show 2 * (r : ℝ) * Real.log 2 = r * (Real.log 2 + Real.log 2) by ring,
        Real.exp_natCast_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num

lemma subset_products (F : Finset (Finset (Fin n))) (hF : ∀ S ∈ F, S.card = r)
    (w : Fin n → ℂ) :
    ∑ S ∈ F, ∏ i ∈ S, ‖w i‖ ^ 2 ≤ 2 ^ r * Real.exp (energy w / 2) := by
  let x := fun i => ‖w i‖ ^ 2 / 2
  have hn (i : Fin n) : 0 ≤ x i := by unfold x; positivity
  have he (S : Finset (Fin n)) (hS : S ∈ F) :
      ∏ i ∈ S, ‖w i‖ ^ 2 = 2 ^ r * ∏ i ∈ S, x i := by
    rw [← hF S hS, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by unfold x; ring
  rw [Finset.sum_congr rfl he, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ i ∈ S, x i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun S _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
        (fun S _ _ => Finset.prod_nonneg fun i _ => hn i)
    _ = ∏ i, (1 + x i) := (Finset.prod_one_add _).symm
    _ ≤ _ := by
      simpa only [x, ← Finset.sum_div, energy] using Real.prod_one_add_le_exp_sum Finset.univ hn

noncomputable def moment (V : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) (z : Fin n → ℂ) :=
  (∏ i ∈ S, ‖(V *ᵥ z) i‖ ^ 2) * density z

lemma moment_nonneg (V : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) (z : Fin n → ℂ) :
    0 ≤ moment V S z :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) (density_pos z).le

lemma moment_measurable (V : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) :
    Measurable (moment V S) := by
  unfold moment
  apply Measurable.mul _ density_measurable
  simp only [mulVec, dotProduct]
  fun_prop

lemma upper_moments {V : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hb' : ∀ i, b i ≤ 1) (ht : (∑ i, b i) ≤ 2 * r)
    (hv : ∀ z, energy (V *ᵥ z) = ∑ i, b i * ‖z i‖ ^ 2)
    (F : Finset (Finset (Fin n))) (hF : ∀ S ∈ F, S.card = r) :
    (∀ S ∈ F, Integrable (moment V S)) ∧
      ∑ S ∈ F, (∫ z, moment V S z) ≤ 8 ^ r * π ^ n := by
  let d := fun i => 1 - b i / 2
  have hd (i : Fin n) : 0 < d i := by unfold d; linarith [hb' i]
  let g := fun z : Fin n → ℂ => (2 : ℝ) ^ r * Real.exp (∑ i, -(d i) * ‖z i‖ ^ 2)
  have hg : ∫ z, g z = 2 ^ r * (π ^ n * ∏ i, (d i)⁻¹) := by
    unfold g
    rw [integral_const_mul, integral_product hd, Fintype.card_fin]
  have hi : Integrable g := by
    apply Integrable.of_integral_ne_zero
    rw [hg]
    have hp : 0 < ∏ i, (d i)⁻¹ := Finset.prod_pos fun i _ => inv_pos.mpr (hd i)
    positivity
  have hle (z : Fin n → ℂ) : ∑ S ∈ F, moment V S z ≤ g z := by
    unfold moment g
    rw [← Finset.sum_mul]
    have hs := subset_products F hF (V *ᵥ z)
    refine (mul_le_mul_of_nonneg_right hs (density_pos z).le).trans_eq ?_
    rw [mul_assoc, density, ← Real.exp_add, hv, energy, Finset.sum_div,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by unfold d; ring
  have hm (S : Finset (Fin n)) (hS : S ∈ F) : Integrable (moment V S) := by
    apply hi.mono' (moment_measurable V S).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (moment_nonneg V S z)]
    exact (Finset.single_le_sum (fun T _ => moment_nonneg V T z) hS).trans (hle z)
  refine ⟨hm, ?_⟩
  rw [← integral_finsetSum F hm]
  refine (integral_mono (integrable_finsetSum F hm) hi hle).trans ?_
  rw [hg]
  calc
    _ ≤ 2 ^ r * (π ^ n * 4 ^ r) := by gcongr; exact prod_inverse_le hb hb' ht
    _ = 8 ^ r * π ^ n := by
      rw [mul_left_comm, ← mul_pow, show (2 : ℝ) * 4 = 8 by norm_num, mul_comm]

end Proof.Gaussian
