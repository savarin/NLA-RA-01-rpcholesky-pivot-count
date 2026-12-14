module

public import Proof.OccupationBound
public import Proof.Potential

/-!
# Terminal completion

Write A = E + X G Xᴴ for G = A_SS, X = A_:S G⁻¹ and E = R(S).
The same decomposition with G replaced by the current principal block
holds throughout a pivot path in S.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n r : ℕ} {A R E : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)}

lemma tail_eq_zero_of_rank (hA : A.PosSemidef) (h : A.rank ≤ r) :
    tailEigenvalueSum A hA.1 r = 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  rw [hA.1.rank_eq_card_non_zero_eigs] at h
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjr : r ≤ j.val := (Finset.mem_filter.mp hj).2
  have hj0 : 0 ≤ hA.1.eigenvalues₀ j := by
    simpa [e, IsHermitian.eigenvalues] using hA.eigenvalues_nonneg (e j)
  by_contra hn
  have hj' := lt_of_le_of_ne' hj0 hn
  let u := fun i : Fin (r + 1) => (⟨i.val, by omega⟩ : Fin (Fintype.card (Fin n)))
  have hpos : ∀ i, hA.1.eigenvalues (e (u i)) ≠ 0 := by
    intro i
    have hi : u i ≤ j := show i.val ≤ j.val by omega
    simpa [e, IsHermitian.eigenvalues] using (hj'.trans_le (hA.1.eigenvalues₀_antitone hi)).ne'
  let v : Fin (r + 1) → {i // hA.1.eigenvalues i ≠ 0} := fun i => ⟨_, hpos i⟩
  have hv : Function.Injective v := by
    intro i k hik
    apply Fin.ext
    exact congrArg (@Fin.val (Fintype.card (Fin n))) (e.injective (congrArg Subtype.val hik))
  have ht := Fintype.card_le_of_injective v hv
  rw [Fintype.card_fin] at ht
  omega

lemma tail_le_remainder (hA : A.PosSemidef) (hE : E.PosSemidef)
    (hF : (A - E).PosSemidef) (hr : (A - E).rank ≤ r) :
    tailEigenvalueSum A hA.1 r ≤ (trace E).re := by
  let U := hF.1.eigenvectorUnitary
  let Z := Unitary.conjStarAlgAut ℂ _ (star U)
  have hzero : lastDiag U (A - E) r = 0 := by
    rw [lastDiag_self, tail_eq_zero_of_rank hF hr]
  have he : lastDiag U (A - E) r = lastDiag U A r - lastDiag U E r := by
    simp only [lastDiag, map_sub, Matrix.sub_apply, Complex.sub_re, Finset.sum_sub_distrib]
  have hz : (Z E).PosSemidef := by
    unfold Z
    rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose]
    exact hE.conjTranspose_mul_mul_same (U : Matrix (Fin n) (Fin n) ℂ)
  have ht : trace (Z E) = trace E := by
    unfold Z
    rw [Unitary.conjStarAlgAut_star_apply, trace_mul_cycle, U.property.2, Matrix.one_mul]
  refine (tail_le_lastDiag hA r U).trans ?_
  rw [show lastDiag U A r = lastDiag U E r by linarith, ← ht, re_trace_eq_sum_diag]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => re_diag_nonneg hz i)

def columns (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) : Matrix (Fin n) S ℂ :=
  A.submatrix id (↑)

noncomputable def extensionMatrix (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) :=
  columns A S * (principal A S)⁻¹

lemma columns_adjoint (hA : A.IsHermitian) (S : Finset (Fin n)) :
    (columns A S)ᴴ = A.submatrix ((↑) : S → Fin n) id := by
  rw [columns, conjTranspose_submatrix, hA.eq]

lemma terminal_part (hA : A.IsHermitian) (S : Finset (Fin n)) :
    A - setResidual A S = extensionMatrix A S * (columns A S)ᴴ := by
  rw [columns_adjoint hA, setResidual, sub_sub_cancel]
  rfl

lemma extension_mul (hp : (principal A S).PosDef) :
    extensionMatrix A S * principal A S = columns A S := by
  rw [extensionMatrix, Matrix.mul_assoc, pd_inv_mul hp, Matrix.mul_one]

lemma terminal_decomp (hA : A.IsHermitian) (hp : (principal A S).PosDef) :
    A = setResidual A S + extensionMatrix A S * principal A S * (extensionMatrix A S)ᴴ := by
  rw [extension_mul hp, eq_comm, ← eq_sub_iff_add_eq', terminal_part hA, extensionMatrix,
    conjTranspose_mul, hp.inv.1.eq, Matrix.mul_assoc]

lemma terminal_columns_zero (hA : A.IsHermitian) (hp : (principal A S).PosDef) :
    columns (setResidual A S) S = 0 := by
  have h := congrArg (fun M => columns M S) (terminal_part hA S)
  have he : columns (extensionMatrix A S * (columns A S)ᴴ) S =
      extensionMatrix A S * principal A S := by
    rw [columns_adjoint hA]
    rfl
  change columns A S - columns (setResidual A S) S = columns (_ * _) S at h
  rwa [he, extension_mul hp, sub_eq_self] at h

lemma terminal_cost_ge_tail (hA : A.PosSemidef) (hp : (principal A S).PosDef) :
    tailEigenvalueSum A hA.1 S.card ≤ (trace (setResidual A S)).re := by
  refine tail_le_remainder hA (setResidual_posSemidef hA hp) ?_ ?_
  · rw [terminal_part hA.1, extensionMatrix]
    exact hp.inv.posSemidef.mul_mul_conjTranspose_same _
  · rw [terminal_part hA.1]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_coe S))

lemma extension_rows (hp : (principal A S).PosDef) :
    (extensionMatrix A S).submatrix ((↑) : S → Fin n) id = 1 := by
  exact pd_mul_inv hp

/-- On a label in S, the residual column lifts from its principal block. -/
lemma lift_column {X : Matrix (Fin n) S ℂ} (hx : X.submatrix ((↑) : S → Fin n) id = 1)
    (he : columns E S = 0) (h : R = E + X * principal R S * Xᴴ) (i : S) :
    X *ᵥ (fun a : S => R a i) = fun a => R a i := by
  have hc : columns R S = X * principal R S := by
    have h1 : Xᴴ.submatrix id ((↑) : S → Fin n) = 1 := by
      rw [← conjTranspose_submatrix, hx, conjTranspose_one]
    have h2 : columns (X * principal R S * Xᴴ) S = X * principal R S := by
      change X * principal R S * Xᴴ.submatrix id ((↑) : S → Fin n) = _
      rw [h1, Matrix.mul_one]
    calc
      columns R S = columns E S + columns (X * principal R S * Xᴴ) S :=
        congrArg (fun B => columns B S) h
      _ = _ := by rw [he, zero_add, h2]
  exact funext fun j => congrFun (congrFun hc.symm j) i

lemma pivot_decomp {X : Matrix (Fin n) S ℂ} (hx : X.submatrix ((↑) : S → Fin n) id = 1)
    (he : columns E S = 0) (hR : R.PosSemidef) (h : R = E + X * principal R S * Xᴴ)
    {i : Fin n} (hi : i ∈ S) :
    pivotStep R i = E + X * principal (pivotStep R i) S * Xᴴ := by
  let v := fun a : S => R a i
  have hv : X *ᵥ v = fun a => R a i := lift_column hx he h ⟨i, hi⟩
  have heq : principal (pivotStep R i) S =
      principal R S - (R i i)⁻¹ • vecMulVec v (star v) := by
    ext a b
    simp only [principal, pivotStep, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply, Pi.star_apply, v, hR.1.apply]
  rw [heq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
    vecMulVec_mul, ← star_mulVec, hv, ← row_eq_star_col hR.1, ← add_sub_assoc, ← h]
  rfl

/-- W is the price of an occupation step on the original set S. -/
noncomputable def meanWeight (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) (ξ : ℝ) :=
  (extensionMatrix A S)ᴴ * extensionMatrix A S + (ξ : ℂ) • (principal A S)⁻¹

lemma meanWeight_pd (hp : (principal A S).PosDef) {ξ : ℝ} (hξ : 0 < ξ) :
    (meanWeight A S ξ).PosDef := by
  exact PosDef.posSemidef_add (posSemidef_conjTranspose_mul_self _) (hp.inv.smul
    (Complex.zero_lt_real.mpr hξ))

lemma trace_weight_residual (hp : (principal A S).PosDef) (hAR : (A - R).PosSemidef)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hc : ξ * S.card ≤ (trace E).re)
    (h : R = E + extensionMatrix A S * principal R S * (extensionMatrix A S)ᴴ) :
    (trace (meanWeight A S ξ * principal R S)).re ≤ (trace R).re := by
  have hsub : (principal A S - principal R S).PosSemidef :=
    hAR.submatrix ((↑) : S → Fin n)
  have hs := trace_mul_mono hp.inv.posSemidef hsub
  rw [pd_inv_mul hp, trace_one, Complex.natCast_re, Fintype.card_coe] at hs
  have he := congrArg (fun M => (trace M).re) h
  change (trace R).re = (trace (E + _)).re at he
  rw [trace_add, Complex.add_re, trace_mul_cycle] at he
  rw [meanWeight, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]
  linarith only [he, hc, mul_le_mul_of_nonneg_left hs hξ]

lemma trace_weight_step (hp : (principal A S).PosDef) (hR : R.PosSemidef)
    (hAR : (A - R).PosSemidef) {ξ : ℝ} (hξ : 0 ≤ ξ) (hc : ξ * S.card ≤ (trace E).re)
    (h : R = E + extensionMatrix A S * principal R S * (extensionMatrix A S)ᴴ)
    {J : Finset (Fin n)} (hz : ∀ i ∈ S, i ∉ J → ∀ b, R i b = 0) :
    (trace (meanWeight A S ξ * principal (occupationStep R J) S)).re ≤ 1 := by
  have he : principal (occupationStep R J) S =
      (((trace R).re)⁻¹ : ℝ) • principal R S := by
    ext a b
    change (if a.val ∈ J ∧ b.val ∈ J then R a b / trace R else 0) =
      ((trace R).re)⁻¹ • R a b
    rw [Complex.real_smul, Complex.ofReal_inv, coe_re_of_nonneg hR.trace_nonneg]
    split_ifs with hab
    · rw [div_eq_mul_inv, mul_comm]
    · have he0 : R a b = 0 := by
        by_cases ha : a.val ∈ J
        · rw [← hR.1.apply, hz _ b.property (fun hb => hab ⟨ha, hb⟩), star_zero]
        exact hz _ a.property ha _
      rw [he0, mul_zero]
  rw [he, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, inv_mul_eq_div]
  exact div_le_one_of_le₀ (trace_weight_residual hp hAR hξ hc h) (re_trace_nonneg hR)

lemma occupation_weight_bound (hp : (principal A S).PosDef) (he : columns E S = 0)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hc : ξ * S.card ≤ (trace E).re)
    (hR : R.PosSemidef) (hAR : (A - R).PosSemidef)
    (h : R = E + extensionMatrix A S * principal R S * (extensionMatrix A S)ᴴ)
    {J : Finset (Fin n)} (hJ : J ⊆ S) (hP : (principal R J).PosDef)
    (hz : ∀ i ∈ S, i ∉ J → ∀ b, R i b = 0) {d : ℕ} (hd : J.card = d) :
    (trace (meanWeight A S ξ * principal (occupationMean d R J) S)).re ≤ d := by
  induction d generalizing R J with
  | zero =>
    have he0 : principal (occupationMean 0 R J) S = 0 := by ext; simp [principal, occupationMean]
    rw [he0, Matrix.mul_zero, trace_zero, Complex.zero_re, Nat.cast_zero]
  | succ d ih =>
    have hs := sum_completionStepProb (orderWeight_pos hR hP hd)
    have h1 := trace_weight_step hp hR hAR hξ hc h hz
    rw [occupationMean_succ (orderWeight_pos hR hP hd)]
    let W := meanWeight A S ξ
    let Y := ∑ i ∈ J,
      (completionStepProb d R J i : ℂ) • occupationMean d (pivotStep R i) (J.erase i)
    change (trace (W * (principal (occupationStep R J) S + principal Y S))).re ≤ _
    rw [Matrix.mul_add, trace_add, Complex.add_re, Nat.cast_succ, add_comm (d : ℝ)]
    refine add_le_add h1 ?_
    unfold Y
    rw [trace_principal_weighted]
    refine le_trans (b := ∑ i ∈ J, completionStepProb d R J i * d) ?_
      (by rw [← Finset.sum_mul, hs, one_mul])
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
      (completionStepProb_nonneg hR d J i)
    have hii : R i i ≠ 0 := (hP.diag_pos (i := ⟨i, hi⟩)).ne'
    have hAR' : (A - pivotStep R i).PosSemidef := by
      rw [show A - pivotStep R i = A - R + (R - pivotStep R i) by abel]
      exact hAR.add (sub_pivotStep_posSemidef hR i)
    refine ih (pivotStep_posSemidef hR i) hAR' (pivot_decomp (extension_rows hp) he hR h (hJ hi))
      ((Finset.erase_subset i J).trans hJ) (principal_child_posDef hR hP hi) ?_
      (by rw [Finset.card_erase_of_mem hi, hd]; rfl)
    intro a ha hdel b
    by_cases hai : a = i
    · subst a
      simp [pivotStep, vecMulVec_apply, hii]
    have hn : a ∉ J := fun hmem => hdel (Finset.mem_erase.mpr ⟨hai, hmem⟩)
    simp [pivotStep, vecMulVec_apply, hz a ha hn]

lemma root_weight_bound (hA : A.PosSemidef) (hp : (principal A S).PosDef)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hc : ξ * S.card ≤ (trace (setResidual A S)).re) :
    (trace (meanWeight A S ξ * principal (rootMean A S) S)).re ≤ S.card := by
  exact occupation_weight_bound hp (terminal_columns_zero hA.1 hp) hξ hc hA
    (by rw [sub_self]; exact PosSemidef.zero) (terminal_decomp hA.1 hp) (Finset.Subset.refl _)
    hp (fun i hi hn => (hn hi).elim) rfl

end Proof
