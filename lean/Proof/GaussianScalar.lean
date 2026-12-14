module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Circular Gaussian integrals

Use Lebesgue measure and keep the normalizing constant πⁿ on both sides.
The loss bounds the negative part of the logarithm. Its extra factor exp(x)
cancels the Gaussian density on the unit disk, giving an exact integral.
-/

@[expose] public section

namespace Proof.Gaussian

open MeasureTheory Real Set

lemma radial (f : ℝ → ℝ) :
    ∫ z : ℂ, f (‖z‖ ^ 2) = π * ∫ x in Ioi (0 : ℝ), f x := by
  have h := integral_comp_rpow_Ioi_of_pos (g := f) (by norm_num : (0 : ℝ) < 2)
  have hball : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [integral_fun_norm_addHaar volume (fun x => f (x ^ 2)), Complex.finrank_real_complex, hball]
  norm_num [Real.rpow_two, smul_eq_mul, mul_assoc, integral_const_mul] at h ⊢
  rw [← h]
  ring

lemma scalar_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2) = π * b⁻¹ := by
  rw [radial (fun x => Real.exp (-b * x))]
  have h := integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1) hb
  norm_num [Real.rpow_neg_one, Real.Gamma_add_one, Real.Gamma_one] at h
  simp only [neg_mul, h]

lemma scalar_moment : ∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2) = π := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2) (by norm_num) (by norm_num)
  have h2 := Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0)
  norm_num [Real.Gamma_one] at h2
  norm_num [Real.rpow_two, h2] at h
  linarith

/-- The exceptional value makes the tangent inequality valid even at a zero output. -/
noncomputable def loss (k x : ℝ) : ℝ :=
  if x ≤ 0 then k else if x ≤ 1 then -Real.log x * Real.exp x else 0

lemma loss_nonneg {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : 0 ≤ loss k x := by
  unfold loss
  split_ifs with hx hx'
  · exact hk
  · exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos (le_of_not_ge hx) hx')) (Real.exp_pos _).le
  · exact le_rfl

lemma exp_neg_loss_le (k : ℝ) {x : ℝ} (hx : 0 < x) : Real.exp (-loss k x) ≤ x := by
  rw [← Real.le_log_iff_exp_le hx]
  unfold loss
  rw [ite_eq_right hx.not_ge]
  split_ifs with h
  · have h1 := Real.log_nonpos hx.le h
    nlinarith [Real.one_le_exp_iff.mpr hx.le]
  · simpa using Real.log_nonneg (le_of_not_ge h)

lemma scalar_loss (k : ℝ) :
    ∫ z : ℂ, loss k (‖z‖ ^ 2) * Real.exp (-‖z‖ ^ 2) = π := by
  rw [radial (fun x => loss k x * Real.exp (-x))]
  have he : (∫ x in Ioi (0 : ℝ), loss k x * Real.exp (-x)) =
      ∫ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator (fun y => -Real.log y) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have h : 0 < x := hx
    by_cases h1 : x ≤ 1
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨h, h1⟩), loss, ite_eq_right h.not_ge,
        ite_eq_left h1, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · simp [loss, h.not_ge, h1]
  rw [he, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    integral_neg, ← intervalIntegral.integral_of_le zero_le_one, integral_log_from_zero]
  simp

variable {ι : Type} [Fintype ι]

noncomputable def energy (z : ι → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2
noncomputable def density (z : ι → ℂ) : ℝ := Real.exp (-energy z)

lemma density_pos (z : ι → ℂ) : 0 < density z := Real.exp_pos _

lemma density_eq (z : ι → ℂ) : density z = ∏ i, Real.exp (-‖z i‖ ^ 2) := by
  rw [density, energy, ← Finset.sum_neg_distrib, Real.exp_sum]

lemma integral_product {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    ∫ z : ι → ℂ, Real.exp (∑ i, -(b i) * ‖z i‖ ^ 2) =
      π ^ Fintype.card ι * ∏ i, (b i)⁻¹ := by
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (fun i (w : ℂ) => Real.exp (-(b i) * ‖w‖ ^ 2))]
  simp_rw [scalar_gaussian (hb _), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

lemma integral_density : ∫ z : ι → ℂ, density z = π ^ Fintype.card ι := by
  simp_rw [density_eq]
  rw [integral_fintype_prod_volume_eq_pow (fun z : ℂ => Real.exp (-‖z‖ ^ 2))]
  simp [show (∫ z : ℂ, Real.exp (-‖z‖ ^ 2)) = π by
    simpa using scalar_gaussian zero_lt_one]

lemma integral_one_coordinate (j : ι) (f : ℂ → ℝ)
    (hf : (∫ z : ℂ, f z * Real.exp (-‖z‖ ^ 2)) = π) :
    ∫ z : ι → ℂ, f (z j) * density z = π ^ Fintype.card ι := by
  classical
  let g := fun i (z : ℂ) => (if i = j then f z else 1) * Real.exp (-‖z‖ ^ 2)
  have he (z : ι → ℂ) : f (z j) * density z = ∏ i, g i (z i) := by
    simp only [g, Finset.prod_mul_distrib, density_eq]
    simp
  have h (i : ι) : (∫ z, g i z) = π := by
    by_cases hi : i = j
    · simpa [g, hi] using hf
    · simpa [g, hi] using scalar_gaussian zero_lt_one
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod g]
  simp [h]

end Proof.Gaussian
