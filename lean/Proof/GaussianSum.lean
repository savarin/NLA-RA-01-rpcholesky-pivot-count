/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.GaussianLower

/-!
# Gaussian sum (paper, Lemma 5.1)

Let `0 ⪯ B ⪯ I_n` with `tr B ≤ 2r`. On any family of `r`-sets `S` with `B_SS ≻ 0`, let `M_S ≻ 0`
satisfy `tr(B_SS⁻¹ M_S) ≤ r`. Then `∑_S ∏_{i ∈ S} (M_S)_ii ≤ (8e²)^r`.

Use a shared standard Gaussian input z with density proportional to exp(-‖z‖²).
Writing B = VVᴴ, sum all products of the squared coordinates of Vz before integrating.
For each S, lift the covariance increment to the input space and use an affine lower
bound for the exponential. Only the principal block of M S enters the estimate.
-/

@[expose] public section

namespace Proof

open Matrix MeasureTheory Gaussian
open scoped ComplexOrder

variable {n : ℕ}

/-- **Lemma 5.1 (Gaussian sum).** -/
theorem gaussian_sum {B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosSemidef) (hBI : (1 - B).PosSemidef)
    {r : ℕ} (htr : (trace B).re ≤ 2 * r) (F : Finset (Finset (Fin n)))
    (hF : ∀ S ∈ F, S.card = r ∧ (principal B S).PosDef)
    (M : Finset (Fin n) → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ S ∈ F, (principal (M S) S).PosDef)
    (hMB : ∀ S ∈ F, (trace ((principal B S)⁻¹ * principal (M S) S)).re ≤ r) :
    ∑ S ∈ F, ∏ i ∈ S, (M S i i).re ≤ (8 * Real.exp 2) ^ r := by
  obtain ⟨V, b, hV, hb, hb', ht, hv⟩ := common_factor hB hBI htr
  obtain ⟨hi, hu⟩ := upper_moments hb hb' ht hv F (fun S h => (hF S h).1)
  apply le_of_mul_le_mul_right _ (pow_pos Real.pi_pos n)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ S ∈ F, Real.exp (2 * r) * ∫ z, moment V S z := by
      exact Finset.sum_le_sum fun S h =>
        lower_moment hV (hi S h) (hF S h).1 (hF S h).2 (hM S h) (hMB S h)
    _ ≤ Real.exp (2 * r) * (8 ^ r * Real.pi ^ n) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
    _ = _ := by
      rw [mul_comm (2 : ℝ), Real.exp_natCast_mul, ← mul_assoc, ← mul_pow,
        mul_comm (Real.exp 2)]

end Proof
