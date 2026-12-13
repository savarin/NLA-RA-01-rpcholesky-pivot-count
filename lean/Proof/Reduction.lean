/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.TraceFacts

/-!
# Reduction (paper, Lemma 2.1)

Each update keeps `0 ⪯ R' ⪯ R` (`pivotStep_posSemidef`, `sub_pivotStep_posSemidef`) and lowers the
rank by one at a nonzero pivot (`rank_pivotStep_lt`). Consequences: the expected trace decreases in
the number of steps, and it vanishes once the number of steps reaches the rank. The lemma's last
part, that every supported pivot set `S` has `A_SS ≻ 0`, is `principal_posDef_of_pivotLaw_pos`
(open); the claim that every order of such a set has positive probability is not stated, since no
later step uses it in this form.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-! ### One update -/

/-- Row `j` of a Hermitian `R` is the conjugate of column `j`. -/
lemma row_eq_star_col {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.IsHermitian) (j : Fin n) :
    (fun b => R j b) = star (fun a => R a j) := by
  ext b; simp [← hR.apply j b]

/-- The quadratic form of one update: `x* R' x = x* R x - |x* R e_j|² / R_jj`. -/
lemma dotProduct_pivotStep_mulVec {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.IsHermitian) (j : Fin n)
    (x : Fin n → ℂ) :
    star x ⬝ᵥ (pivotStep R j *ᵥ x) =
      star x ⬝ᵥ (R *ᵥ x) - (R j j)⁻¹ * ((star x ⬝ᵥ (fun a => R a j)) *
        star (star x ⬝ᵥ (fun a => R a j))) := by
  unfold pivotStep
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, vecMulVec_mulVec, row_eq_star_col hR]
  simp only [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, RCLike.star_def, sub_right_inj,
    mul_eq_mul_left_iff, inv_eq_zero]
  left
  rw [star_dotProduct]
  simp [mul_comm]

/-- **Lemma 2.1, first part.** One update keeps the residual positive semidefinite. -/
theorem pivotStep_posSemidef {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) (j : Fin n) :
    (pivotStep R j).PosSemidef := by
  have hrow := row_eq_star_col hR.1 j
  have hc : star (R j j) = R j j := hR.1.apply j j
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · unfold IsHermitian pivotStep
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_vecMulVec, hR.1.eq, hrow, star_star,
      star_inv₀, hc]
  · rw [dotProduct_pivotStep_mulVec hR.1]
    set z := star x ⬝ᵥ (fun a => R a j)
    set c := R j j
    by_cases h0 : c = 0
    · simp [h0, hR.dotProduct_mulVec_nonneg x]
    have key := hR.dotProduct_mulVec_nonneg (x + (-(star z) * c⁻¹) • Pi.single j 1)
    have hcol : R *ᵥ Pi.single j 1 = fun a => R a j := by
      ext a; simp
    have hz : star (Pi.single j 1 : Fin n → ℂ) ⬝ᵥ (R *ᵥ x) = star z := by
      rw [show star (Pi.single j 1 : Fin n → ℂ) = Pi.single j 1 by simp, single_one_dotProduct]
      change (fun b => R j b) ⬝ᵥ x = star z
      rw [hrow, star_dotProduct]
    have hjj : star (Pi.single j 1 : Fin n → ℂ) ⬝ᵥ (fun a => R a j) = c := by
      rw [show star (Pi.single j 1 : Fin n → ℂ) = Pi.single j 1 by simp, single_one_dotProduct]
    convert key using 1
    simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul,
      dotProduct_add, dotProduct_smul, hcol, hz, hjj, smul_eq_mul, star_mul', star_neg, star_star,
      star_inv₀, hc]
    field_simp
    ring

lemma re_diag_nonneg {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) (j : Fin n) :
    0 ≤ (R j j).re := by
  simpa using (Complex.le_def.mp (hR.diag_nonneg (i := j))).1

lemma re_trace_nonneg {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) : 0 ≤ (trace R).re := by
  simpa using (Complex.le_def.mp hR.trace_nonneg).1

/-- **Lemma 2.1, `R' ⪯ R`.** The part removed by one update is positive semidefinite. -/
theorem sub_pivotStep_posSemidef {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) (j : Fin n) :
    (R - pivotStep R j).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hR.1.sub (pivotStep_posSemidef hR j).1)
    fun x => ?_
  rw [sub_mulVec, dotProduct_sub, dotProduct_pivotStep_mulVec hR.1, sub_sub_cancel]
  have hc : (R j j)⁻¹ = (((R j j).re)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv]; congr 1; exact (hR.1.coe_re_apply_self j).symm
  rw [hc]
  exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (re_diag_nonneg hR j)))
    (mul_star_self_nonneg _)

/-- One update does not increase the trace. -/
theorem trace_pivotStep_re_le {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) (j : Fin n) :
    (trace (pivotStep R j)).re ≤ (trace R).re := by
  have h := re_trace_nonneg (sub_pivotStep_posSemidef hR j)
  rw [trace_sub, Complex.sub_re] at h
  linarith

/-- The pivot weights `R_jj / tr R`, times `tr R`, sum to `tr R` (also when `tr R = 0`). -/
lemma sum_weight_mul_trace (R : Matrix (Fin n) (Fin n) ℂ) :
    ∑ j, (R j j).re / (trace R).re * (trace R).re = (trace R).re := by
  by_cases hT : (trace R).re = 0
  · simp [hT]
  · simp_rw [div_mul_cancel₀ _ hT]
    simp [trace, Complex.re_sum]

lemma expectedResidualTrace_succ_le (k : ℕ) :
    ∀ R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef →
      expectedResidualTrace (k + 1) R ≤ expectedResidualTrace k R := by
  induction k with
  | zero =>
    intro R hR
    rw [expectedResidualTrace.eq_2, expectedResidualTrace.eq_1]
    split_ifs with h0
    · simp [h0]
    · calc ∑ j, (R j j).re / (trace R).re * expectedResidualTrace 0 (pivotStep R j)
            ≤ ∑ j, (R j j).re / (trace R).re * (trace R).re := by
              gcongr with j
              · exact div_nonneg (re_diag_nonneg hR j) (re_trace_nonneg hR)
              · exact trace_pivotStep_re_le hR j
          _ = (trace R).re := sum_weight_mul_trace R
  | succ k ih =>
    intro R hR
    rw [expectedResidualTrace.eq_2 R (k + 1), expectedResidualTrace.eq_2 R k]
    split_ifs with h0
    · exact le_rfl
    · gcongr with j
      · exact div_nonneg (re_diag_nonneg hR j) (re_trace_nonneg hR)
      · exact ih _ (pivotStep_posSemidef hR j)

/-- The expected residual trace decreases in the number of steps. -/
theorem expectedResidualTrace_antitone {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {k k' : ℕ} (h : k ≤ k') : expectedResidualTrace k' A ≤ expectedResidualTrace k A := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (expectedResidualTrace_succ_le _ A hA).trans ih

/-! ### Rank -/

/-- **Lemma 2.1, rank.** At a pivot with `R_jj ≠ 0` the rank drops: the kernel of `R'` contains
the kernel of `R` and also `e_j`, which is not in the kernel of `R`. -/
theorem rank_pivotStep_lt {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.IsHermitian) {j : Fin n}
    (hj : R j j ≠ 0) : (pivotStep R j).rank < R.rank := by
  have hrow := row_eq_star_col hR j
  have hlt : LinearMap.ker R.mulVecLin < LinearMap.ker (pivotStep R j).mulVecLin := by
    rw [IsConcreteLE.lt_iff_le_and_exists]
    refine ⟨fun x hx => ?_, Pi.single j 1, ?_, ?_⟩
    · rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      have hxj : (fun b => R j b) ⬝ᵥ x = 0 := congrFun hx j
      unfold pivotStep
      rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, hxj, hx]
      simp
    · rw [LinearMap.mem_ker, mulVecLin_apply]
      unfold pivotStep
      rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_single_one]
      ext a
      simp [hj]
    · rw [LinearMap.mem_ker, mulVecLin_apply]
      intro h
      have := congrFun h j
      rw [mulVec_single_one] at this
      exact hj this
  have h1 := R.mulVecLin.finrank_range_add_finrank_ker
  have h2 := (pivotStep R j).mulVecLin.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_range_mulVecLin] at h1 h2
  omega

lemma eq_zero_of_rank_eq_zero {R : Matrix (Fin n) (Fin n) ℂ} (h : R.rank = 0) : R = 0 := by
  rw [← finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext a b
  have := congrFun (LinearMap.congr_fun h (Pi.single b 1)) a
  simpa using this

/-- Exhaustion: after as many steps as the rank, the residual is zero. -/
theorem expectedResidualTrace_eq_zero_of_rank_le {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {k : ℕ} (h : A.rank ≤ k) : expectedResidualTrace k A = 0 := by
  induction k generalizing A with
  | zero =>
    rw [eq_zero_of_rank_eq_zero (Nat.le_zero.mp h)]
    simp [expectedResidualTrace]
  | succ k ih =>
    rw [expectedResidualTrace.eq_2]
    split_ifs with h0
    · rfl
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : A j j = 0
      · simp [hj]
      · have := rank_pivotStep_lt hA.1 hj
        rw [ih (pivotStep_posSemidef hA j) (by omega), mul_zero]

/-! ### Support -/

/-- The pivot weights are nonnegative, so `Z` (and the pivot law `μ`) is nonnegative. -/
theorem orderWeight_nonneg (d : ℕ) :
    ∀ (R : Matrix (Fin n) (Fin n) ℂ), R.PosSemidef → ∀ J : Finset (Fin n),
      0 ≤ orderWeight d R J := by
  induction d with
  | zero => intro R _ J; simp [orderWeight]
  | succ d ih =>
    intro R hR J
    rw [orderWeight]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (re_diag_nonneg hR i) (re_trace_nonneg hR))
        (ih _ (pivotStep_posSemidef hR i) _)

theorem pivotLaw_nonneg {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (S : Finset (Fin n)) :
    0 ≤ pivotLaw A S :=
  orderWeight_nonneg _ A hA S

/-- **Lemma 2.1, support.** If `rank A > r`, every supported `r`-set `S` (`μ(S) > 0`) has
`A_SS ≻ 0`. -/
theorem principal_posDef_of_pivotLaw_pos {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {S : Finset (Fin n)} (hrank : S.card < A.rank) (hμ : 0 < pivotLaw A S) :
    (principal A S).PosDef := by
  sorry

end Proof
