/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Reduction

/-!
# Expectations over the pivot process (supporting)

The rules Section 6 uses when it iterates a conditional bound: the tower rule
`𝔼 f(R_{k+1}) = 𝔼 [𝔼(f(R') | R_k)]`, monotonicity in `f` over the residuals that can occur
(`0 ⪯ R ⪯ A`), and linearity for affine functions of the trace (the pivot weights sum to one).
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- The trace of a nonzero positive-semidefinite matrix is positive. -/
theorem re_trace_ne_zero {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) (h0 : R ≠ 0) :
    (trace R).re ≠ 0 := by
  intro h
  have him : (trace R).im = 0 := by
    simpa using ((Complex.le_def.mp hR.trace_nonneg).2).symm
  exact h0 (hR.trace_eq_zero_iff.mp (Complex.ext (by simpa using h) (by simpa using him)))

/-- At a nonzero positive-semidefinite residual the pivot probabilities sum to one. -/
theorem sum_weight_eq_one {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) (h0 : R ≠ 0) :
    ∑ j, (R j j).re / (trace R).re = 1 := by
  rw [← Finset.sum_div]
  have : ∑ j, (R j j).re = (trace R).re := by simp [trace, Complex.re_sum]
  rw [this, div_self (re_trace_ne_zero hR h0)]

/-- Tower rule: `𝔼 f(R_{k+1}) = 𝔼 g(R_k)` with `g(R) = 𝔼[f(R') | R]`. -/
theorem expectation_succ_eq (f : Matrix (Fin n) (Fin n) ℂ → ℝ) (k : ℕ)
    (R : Matrix (Fin n) (Fin n) ℂ) :
    expectation f (k + 1) R = expectation (expectation f 1) k R := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [expectation.eq_2 f R (k + 1), expectation.eq_2 (expectation f 1) R k]
    split_ifs with h0
    · rw [expectation.eq_2 f 0 0]
      simp
    · simp_rw [ih]

/-- Every residual reachable from `A` satisfies `0 ⪯ R ⪯ A`, so `𝔼 f(R_k) ≤ 𝔼 g(R_k)` as soon
as `f ≤ g` on such residuals. -/
theorem expectation_mono {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {f g : Matrix (Fin n) (Fin n) ℂ → ℝ}
    (hfg : ∀ R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef → (A - R).PosSemidef → f R ≤ g R)
    (k : ℕ) : expectation f k A ≤ expectation g k A := by
  suffices h : ∀ R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef → (A - R).PosSemidef →
      expectation f k R ≤ expectation g k R by
    exact h A hA (by simpa using PosSemidef.zero)
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro R hR hAR
    rw [expectation.eq_2 f R k, expectation.eq_2 g R k]
    split_ifs with h0
    · exact hfg 0 PosSemidef.zero (by simpa using hA)
    · gcongr with j
      · exact div_nonneg (re_diag_nonneg hR j) (re_trace_nonneg hR)
      · refine ih _ (pivotStep_posSemidef hR j) ?_
        have : A - pivotStep R j = (A - R) + (R - pivotStep R j) := by abel
        rw [this]
        exact hAR.add (sub_pivotStep_posSemidef hR j)

/-- Linearity: `𝔼 (a + b tr R_k) = a + b 𝔼 tr R_k`. -/
theorem expectation_affine_trace (a b : ℝ) (k : ℕ) :
    ∀ R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef →
      expectation (fun X => a + b * (trace X).re) k R = a + b * expectedResidualTrace k R := by
  induction k with
  | zero => intro R _; rfl
  | succ k ih =>
    intro R hR
    rw [expectation.eq_2, expectedResidualTrace.eq_2]
    split_ifs with h0
    · simp
    · simp_rw [ih _ (pivotStep_posSemidef hR _), mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, sum_weight_eq_one hR h0, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring

end Proof
