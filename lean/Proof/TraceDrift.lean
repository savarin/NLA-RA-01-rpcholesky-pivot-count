module

public import Proof.Expectation
public import Proof.TraceOrder
public import Mathlib.Algebra.Order.Chebyshev

/-!
# One-step drift of the residual trace

The pivot weight cancels the division by the pivot in the update. Cauchy–Schwarz
on the leading eigenvalues bounds the resulting expected decrease from below.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}

lemma col_zero_of_diag_zero (hR : R.PosSemidef) {i : Fin n} (hi : R i i = 0) (j : Fin n) :
    R j i = 0 := by
  have h : R *ᵥ Pi.single i 1 = 0 :=
    hR.dotProduct_mulVec_zero_iff.mp (by simp [hi])
  simpa using congrFun h j

lemma weighted_trace_pivot (hR : R.PosSemidef) (i : Fin n) :
    (R i i).re * (trace (pivotStep R i)).re =
      (R i i).re * (trace R).re - ((R * R) i i).re := by
  have hc : R i i * trace (pivotStep R i) = R i i * trace R - (R * R) i i := by
    by_cases hi : R i i = 0
    · simp [hi, Matrix.mul_apply, col_zero_of_diag_zero hR hi]
    rw [pivotStep, trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul, mul_sub,
      mul_inv_cancel_left₀ hi, dotProduct_comm, Matrix.mul_apply]
    rfl
  have hx := congrArg Complex.re hc
  rw [← show ((R i i).re : ℂ) = R i i from hR.1.coe_re_apply_self i,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hx
  exact hx

lemma expectedResidualTrace_one_eq (hR : R.PosSemidef) :
    expectedResidualTrace 1 R = (trace R).re - (trace (R * R)).re / (trace R).re := by
  by_cases h0 : R = 0
  · simp [h0, expectedResidualTrace]
  rw [expectedResidualTrace.eq_2, ite_eq_right h0]
  calc
    _ = ∑ i, ((R i i).re / (trace R).re * (trace R).re -
        ((R * R) i i).re / (trace R).re) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expectedResidualTrace.eq_1, div_mul_eq_mul_div, weighted_trace_pivot hR, sub_div,
        div_mul_eq_mul_div]
    _ = _ := by
      rw [Finset.sum_sub_distrib, sum_weight_mul_trace, ← Finset.sum_div,
        re_trace_eq_sum_diag (R * R)]

lemma trace_sq_eq_sum (hR : R.IsHermitian) :
    (trace (R * R)).re = ∑ i, hR.eigenvalues i ^ 2 := by
  have he := inBasis_mul hR.eigenvectorUnitary hR.eigenvalues hR.eigenvalues
  rw [inBasis_self hR] at he
  rw [← he, trace_inBasis]
  simp only [sq]

lemma head_sum_add_tail (hR : R.IsHermitian) (r : ℕ) :
    (∑ i ∈ headIndices n r, hR.eigenvalues i) + tailEigenvalueSum R hR r = (trace R).re := by
  rw [tail_eq_sum_compl, Finset.sum_add_sum_compl, trace_re_eq_sum_eigenvalues hR]

lemma excess_sq_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hR : R.PosSemidef) (hRA : (A - R).PosSemidef) (r : ℕ) :
    max ((trace R).re - tailEigenvalueSum A hA.1 r) 0 ^ 2 ≤ r * (trace (R * R)).re := by
  have hhead : max ((trace R).re - tailEigenvalueSum A hA.1 r) 0 ≤
      ∑ i ∈ headIndices n r, hR.1.eigenvalues i := by
    refine max_le ?_ (Finset.sum_nonneg fun i _ => hR.eigenvalues_nonneg i)
    linarith [head_sum_add_tail hR.1 r, tailEigenvalueSum_mono hA hR hRA r]
  rw [trace_sq_eq_sum hR.1]
  calc
    _ ≤ (∑ i ∈ headIndices n r, hR.1.eigenvalues i) ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) hhead 2
    _ ≤ ((headIndices n r).card : ℝ) * ∑ i ∈ headIndices n r, hR.1.eigenvalues i ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul (by exact_mod_cast card_headIndices_le n r)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- The one-step drift: for a residual `0 ⪯ R ⪯ A` with `T = tr R`,
`𝔼[T' | R] = T - tr(R²)/T ≤ T - (T - τ)₊² / (r T)`. -/
theorem expectedResidualTrace_one_le {A R : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hR : R.PosSemidef) (hRA : (A - R).PosSemidef) {r : ℕ} (hr : 1 ≤ r) :
    expectedResidualTrace 1 R ≤ (trace R).re -
      max ((trace R).re - tailEigenvalueSum A hA.1 r) 0 ^ 2 / (r * (trace R).re) := by
  rw [expectedResidualTrace_one_eq hR, ← div_div]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    ((div_le_iff₀ (by exact_mod_cast (show 0 < r from hr) : 0 < (r : ℝ))).mpr
      (by rw [mul_comm]; exact excess_sq_le hA hR hRA r)) (re_trace_nonneg hR)) _

end Proof
