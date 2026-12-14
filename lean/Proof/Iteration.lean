module

public import Proof.Contraction

/-!
# Iterating the conditional bound

Condition on the first pivot of the remaining block and apply finite Jensen to its law.
For the last eight blocks, a starting trace below the cutoff stays below it. Above
the cutoff each pivot reduces the expected potential by a factor of four.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n r : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {τ : ℝ}
variable (f : Matrix (Fin n) (Fin n) ℂ → ℝ)

lemma expectation_zero_matrix (k : ℕ) : expectation f k 0 = f 0 := by
  cases k <;> simp [expectation]

lemma expectation_add (k j : ℕ) (R : Matrix (Fin n) (Fin n) ℂ) :
    expectation f (k + j) R = expectation (expectation f j) k R := by
  induction k generalizing R with
  | zero => simp [expectation]
  | succ k ih =>
    rw [Nat.succ_add, expectation.eq_2, expectation.eq_2]
    split_ifs
    · rw [expectation_zero_matrix]
    · simp_rw [ih]

lemma expectation_affine (a b : ℝ) (k : ℕ) (hR : R.PosSemidef) :
    expectation (fun X => a + b * f X) k R = a + b * expectation f k R := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [expectation.eq_2, expectation.eq_2]
    split_ifs with h0
    · rfl
    · simp_rw [ih (pivotStep_posSemidef hR _), mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, sum_weight_eq_one hR h0, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring

lemma expectation_scale (b : ℝ) (k : ℕ) (hR : R.PosSemidef) :
    expectation (fun X => b * f X) k R = b * expectation f k R := by
  simpa only [zero_add] using expectation_affine f 0 b k hR

lemma expectation_one_rpow (hR : R.PosSemidef) (hf : ∀ X, X.PosSemidef → 0 ≤ f X)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    expectation (fun X => f X ^ a) 1 R ≤ (expectation f 1 R) ^ a := by
  rw [expectation.eq_2, expectation.eq_2]
  split_ifs with h0
  · exact le_rfl
  · exact (Real.concaveOn_rpow ha ha').le_map_sum
      (p := fun i => f (pivotStep R i))
      (fun i _ => div_nonneg (re_diag_nonneg hR i) (re_trace_nonneg hR))
      (sum_weight_eq_one hR h0) (fun i _ => hf _ (pivotStep_posSemidef hR i))

lemma expectation_iter_rpow (hR : R.PosSemidef) (hf : ∀ X, X.PosSemidef → 0 ≤ f X)
    {a C : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hC : 1 ≤ C)
    (hstep : ∀ X, X.PosSemidef → (R - X).PosSemidef → expectation f 1 X ≤ C * (f X) ^ a)
    (k : ℕ) : expectation f k R ≤ C ^ k * (f R) ^ (a ^ k) := by
  induction k generalizing R with
  | zero => simp [expectation]
  | succ k ih =>
    have hc := le_trans zero_le_one hC
    have hk : 0 ≤ a ^ k := pow_nonneg ha _
    have hk' : a ^ k ≤ 1 := pow_le_one₀ ha ha'
    rw [Nat.add_comm k, expectation_add]
    calc
      _ ≤ expectation (fun X => C ^ k * (f X) ^ (a ^ k)) 1 R := by
        refine expectation_mono hR (fun X hX hRX => ih hX ?_) _
        intro Y hY hXY
        exact hstep Y hY (by
          rw [show R - Y = (R - X) + (X - Y) by abel]
          exact hRX.add hXY)
      _ ≤ C ^ k * (expectation f 1 R) ^ (a ^ k) := by
        rw [expectation_scale (fun X => (f X) ^ (a ^ k)) _ _ hR]
        exact mul_le_mul_of_nonneg_left (expectation_one_rpow f hR hf hk hk') (pow_nonneg hc _)
      _ ≤ C ^ k * (C * (f R) ^ a) ^ (a ^ k) := by
        have he : 0 ≤ expectation f 1 R := by
          rw [expectation.eq_2]
          split_ifs
          · exact hf _ PosSemidef.zero
          · exact Finset.sum_nonneg fun i _ => mul_nonneg
              (div_nonneg (re_diag_nonneg hR i) (re_trace_nonneg hR))
              (hf _ (pivotStep_posSemidef hR i))
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he
          (hstep R hR (by rw [sub_self]; exact PosSemidef.zero)) hk) (pow_nonneg hc _)
      _ ≤ _ := by
        rw [Real.mul_rpow hc (Real.rpow_nonneg (hf R hR) _),
          ← Real.rpow_mul (hf R hR), ← pow_succ', Nat.add_comm 1 k, pow_succ C, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le hC hk') (Real.rpow_nonneg (hf R hR) _)) (pow_nonneg hc _)

lemma contraction_exponent (hr : 1 ≤ r) :
    (1 - (r : ℝ)⁻¹) ^ r ≤ (1 / 2 : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have h0 : 0 ≤ 1 - (r : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr')
  calc
    _ ≤ Real.exp (-(r : ℝ)⁻¹) ^ r := by
      refine pow_le_pow_left₀ h0 ?_ _
      linarith [Real.add_one_le_exp (-(r : ℝ)⁻¹)]
    _ = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_natCast_mul, mul_neg, mul_inv_cancel₀ hr0, Real.exp_neg]
    _ ≤ _ := by rw [one_div]; exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le

lemma conditional_potential_block (hR : R.PosSemidef) (hr : 1 ≤ r) (hrn : r ≤ n)
    (hτ : 0 < τ) (htail : tailEigenvalueSum R hR.1 r ≤ τ) :
    expectation (potential (r / τ)) r R ≤ Real.exp (3 * r) * √(potential (r / τ) R) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ha : 0 ≤ 1 - (r : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr')
  have ht := div_nonneg (Nat.cast_nonneg (α := ℝ) r) hτ.le
  refine (expectation_iter_rpow (potential (r / τ)) hR
    (fun X hX => (potential_pos hX ht).le) ha (sub_le_self _ (by positivity))
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 3))
    (fun X hX hRX => expectation_potential_contract hX hr hrn hτ
      ((tailEigenvalueSum_mono hR hX hRX r).trans htail)) r).trans ?_
  rw [← Real.exp_natCast_mul, mul_comm (r : ℝ) 3, Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_potential hR ht) (contraction_exponent hr))
    (Real.exp_pos _).le

/-- A block starting below the cutoff costs at most 8τ. Starting above it, charge
an extra τ times the current potential, discounted by four per remaining pivot. -/
lemma conditional_trace_block (hR : R.PosSemidef) (hr : 1 ≤ r) (hτ : 0 < τ)
    (htail : tailEigenvalueSum R hR.1 r ≤ τ) (k : ℕ) :
    expectation (fun X => (trace X).re) k R ≤
      8 * τ + τ * ((1 / 4 : ℝ) ^ k) * potential (r / τ) R := by
  let t := (r : ℝ) / τ
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ht : 0 < t := div_pos (by linarith) hτ
  induction k generalizing R with
  | zero =>
    have hh := mul_le_mul_of_nonneg_left (one_add_trace_le_potential hR ht.le) hτ.le
    have he : τ * (1 + t * (trace R).re) = τ + r * (trace R).re := by
      unfold t
      field_simp
    rw [he] at hh
    rw [expectation.eq_1, pow_zero, mul_one]
    change (trace R).re ≤ 8 * τ + τ * potential t R
    nlinarith [re_trace_nonneg hR]
  | succ k ih =>
    rcases le_or_gt (trace R).re (8 * τ) with hsmall | hlarge
    · rw [← expectedResidualTrace_eq_expectation]
      have hp := (potential_pos hR ht.le).le
      have h := expectedResidualTrace_antitone hR (Nat.zero_le (k + 1))
      rw [expectedResidualTrace.eq_1] at h
      exact (h.trans hsmall).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) hp))
    have hT : 0 < (trace R).re := by linarith
    have h0 : R ≠ 0 := by intro h; simp [h] at hT
    have hc : expectation (potential t) 1 R ≤ (1 / 4) * potential t R := by
      rw [expectation_potential_one hR ht.le h0, div_le_iff₀ hT]
      have hd : (trace (damped t R)).re ≤ (trace R).re / 4 := by
        have h : (trace (damped t R)).re ≤ 2 * τ := trace_damped_le_two hR hr hτ htail
        linarith
      exact (mul_le_mul_of_nonneg_left hd (potential_pos hR ht.le).le).trans_eq (by ring)
    rw [Nat.add_comm k, expectation_add]
    calc
      _ ≤ expectation (fun X => 8 * τ + τ * ((1 / 4 : ℝ) ^ k) * potential t X) 1 R :=
        expectation_mono hR (fun X hX hRX => ih hX
          ((tailEigenvalueSum_mono hR hX hRX r).trans htail)) _
      _ ≤ _ := by
        rw [expectation_affine (potential t) _ _ _ hR, Nat.add_comm 1 k, pow_succ]
        exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hc
          (show 0 ≤ τ * (1 / 4 : ℝ) ^ k by positivity)).trans_eq (by dsimp [t]; ring))

end Proof
