module

public import Proof.Potential
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Conditional determinant bounds

Control the leading factors by their arithmetic mean and the remaining factors by
the tail trace. A pivot then lowers the power of the determinant, uniformly over
residuals below the original matrix.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n r : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {τ : ℝ}

lemma card_headIndices (h : r ≤ n) : (headIndices n r).card = r := by
  refine le_antisymm (card_headIndices_le n r) ?_
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hr : r ≤ Fintype.card (Fin n) := by simpa using h
  let g : Fin r → ↥(headIndices n r) := fun i =>
    ⟨e (Fin.castLE hr i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change (e.symm (e _)).val < r
      rw [e.symm_apply_apply]
      exact i.isLt⟩⟩
  have hinj : Function.Injective g := by
    intro i j hij
    apply Fin.ext
    exact congrArg (@Fin.val (Fintype.card (Fin n)))
      (e.injective (congrArg Subtype.val hij))
  simpa using Fintype.card_le_of_injective _ hinj

/-- AM–GM by comparison with the exponential at the proposed mean. -/
lemma prod_le_pow_of_sum_le {ι : Type} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) {m : ℝ} (hm : 0 < m)
    (hs : ∑ i ∈ s, x i ≤ s.card * m) : ∏ i ∈ s, x i ≤ m ^ s.card := by
  have h : ∑ i ∈ s, (x i / m - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div,
      sub_nonpos, div_le_iff₀ hm]
    exact hs
  calc
    _ ≤ ∏ i ∈ s, (m * Real.exp (x i / m - 1)) := by
      refine Finset.prod_le_prod₀ hx fun i _ => ?_
      rw [mul_comm, ← div_le_iff₀ hm]
      simpa using Real.add_one_le_exp (x i / m - 1)
    _ = m ^ s.card * Real.exp (∑ i ∈ s, (x i / m - 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Real.exp_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr h)
      (pow_nonneg hm.le _)).trans_eq (mul_one _)

lemma potential_upper (hR : R.PosSemidef) (hr : 1 ≤ r) (hrn : r ≤ n) (hτ : 0 < τ)
    (htail : tailEigenvalueSum R hR.1 r ≤ τ) :
    potential (r / τ) R ≤ (Real.exp 1 * (1 + (trace R).re / τ)) ^ r := by
  let t := (r : ℝ) / τ
  have ht : 0 < t := div_pos (by exact_mod_cast (show 0 < r from hr)) hτ
  let x := fun i => t * hR.1.eigenvalues i
  have hx : ∀ i, 0 ≤ x i := fun i => mul_nonneg ht.le (hR.eigenvalues_nonneg i)
  let S := headIndices n r
  have hS : S.card = r := card_headIndices hrn
  have hT := re_trace_nonneg hR
  have hhead : ∏ i ∈ S, (1 + x i) ≤ (1 + (trace R).re / τ) ^ r := by
    have hm : 0 < 1 + (trace R).re / τ := by positivity
    refine (prod_le_pow_of_sum_le S (fun i => 1 + x i)
      (fun i _ => add_nonneg zero_le_one (hx i)) hm ?_).trans_eq (by rw [hS])
    unfold x
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hS]
    have h := mul_le_mul_of_nonneg_left
      (show ∑ i ∈ S, hR.1.eigenvalues i ≤ (trace R).re by
        rw [trace_re_eq_sum_eigenvalues hR.1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => hR.eigenvalues_nonneg i)) ht.le
    refine (add_le_add le_rfl h).trans_eq ?_
    unfold t
    ring
  have htail' : ∏ i ∈ Sᶜ, (1 + x i) ≤ Real.exp r := by
    refine (Real.prod_one_add_le_exp_sum _ hx).trans (Real.exp_le_exp.mpr ?_)
    unfold x S
    rw [← Finset.mul_sum, ← tail_eq_sum_compl]
    exact (mul_le_mul_of_nonneg_left htail ht.le).trans_eq (div_mul_cancel₀ _ hτ.ne')
  rw [potential_eq_prod hR.1, ← Finset.prod_mul_prod_compl S, mul_pow, mul_comm (Real.exp 1 ^ r),
    ← Real.exp_natCast_mul, mul_one]
  exact mul_le_mul hhead htail' (Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (hx i))
    (by positivity)

lemma trace_damped_le_two (hR : R.PosSemidef) (hr : 1 ≤ r) (hτ : 0 < τ)
    (htail : tailEigenvalueSum R hR.1 r ≤ τ) :
    (trace (damped (r / τ) R)).re ≤ 2 * τ := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  refine (trace_damped_le_tail hR (div_pos hr' hτ) r).trans ?_
  rw [show (r : ℝ) / (r / τ) = τ by field_simp, two_mul]
  exact add_le_add le_rfl htail

lemma root_times_contraction {p T d : ℝ} (hp : 0 ≤ p) (hT : 0 < T) (hτ : 0 < τ)
    (hd : d ≤ T) (hd' : d ≤ 2 * τ) (hub : p ≤ Real.exp 1 * (1 + T / τ)) :
    p * d ≤ Real.exp 3 * T := by
  have he : 4 * Real.exp 1 ≤ Real.exp 3 := by
    have h : Real.exp 3 = (Real.exp 1) ^ 2 * Real.exp 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_one_gt_two]) (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hT.le)
  rcases le_total T τ with h | h
  · have h1 : 1 + T / τ ≤ 4 := by linarith [(div_le_one hτ).mpr h]
    have hh := hub.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    rw [mul_comm] at hh
    exact (mul_le_mul_of_nonneg_left hd hp).trans (mul_le_mul_of_nonneg_right hh hT.le)
  · refine (mul_le_mul_of_nonneg_left hd' hp).trans
      ((mul_le_mul_of_nonneg_right hub (by positivity : 0 ≤ 2 * τ)).trans ?_)
    field_simp
    linarith

lemma expectation_potential_contract (hR : R.PosSemidef) (hr : 1 ≤ r) (hrn : r ≤ n)
    (hτ : 0 < τ) (htail : tailEigenvalueSum R hR.1 r ≤ τ) :
    expectation (potential (r / τ)) 1 R ≤ Real.exp 3 *
      (potential (r / τ) R) ^ (1 - (r : ℝ)⁻¹) := by
  by_cases h0 : R = 0
  · simp [h0, expectation, potential, Real.one_le_exp_iff]
  have ht := div_nonneg (Nat.cast_nonneg (α := ℝ) r) hτ.le
  let p := potential (r / τ) R
  have hp : 0 < p := potential_pos hR ht
  have hT := lt_of_le_of_ne' (re_trace_nonneg hR) (re_trace_ne_zero hR h0)
  have hm : 0 ≤ Real.exp 1 * (1 + (trace R).re / τ) := by positivity
  have hub : p ^ (r : ℝ)⁻¹ ≤ Real.exp 1 * (1 + (trace R).re / τ) := by
    refine (Real.rpow_le_rpow hp.le (potential_upper hR hr hrn hτ htail) (by positivity :
      0 ≤ (r : ℝ)⁻¹)).trans_eq ?_
    exact Real.pow_rpow_inv_natCast hm (by omega)
  have key := root_times_contraction (Real.rpow_nonneg hp.le _) hT hτ (trace_damped_le hR ht)
    (trace_damped_le_two hR hr hτ htail) hub
  rw [expectation_potential_one hR ht h0, div_le_iff₀ hT]
  have hi : p ^ (1 - (r : ℝ)⁻¹) * p ^ (r : ℝ)⁻¹ = p := by
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  calc
    _ = p ^ (1 - (r : ℝ)⁻¹) * (p ^ (r : ℝ)⁻¹ * (trace (damped (r / τ) R)).re) := by
      rw [← mul_assoc, hi]
    _ ≤ _ := (mul_le_mul_of_nonneg_left key (Real.rpow_nonneg hp.le _)).trans_eq
      (by dsimp [p]; ring)

end Proof
