/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.OccupationStep
public import Proof.TraceOrder

/-!
# Occupation bound (paper, Lemma 3.1)

Fix a supported `r`-set `S`. A node of the tree of orders of `S` is a residual `R` (after pivoting
on a prefix) with the remaining labels `J ⊆ S`. There `Γ = R_JJ / tr R`, extended by zeros; the
weight of the next label `i ∈ J` is `Γ_ii`; `Z` (`orderWeight`) is the sum of the products of the
weights over all completions in `J`; and the order conditional on completing `S` moves to `i` with
probability `a_i = Γ_ii Z_i / Z`. The conditional mean `M` of the sum of `Γ` over the remaining
steps satisfies `M = ∑_i a_i (Γ + M_i)` (`occupationMean`). At the root, `M_S = rootMean A S`, and

    μ(S)² ≤ 4^{r-1} det M_S ∏_{j ∈ S} (M_S)_jj.

The induction uses the paper’s Schur complement and diagonal determinant bounds.
The exponential tangent bounds the ratios along a child edge. The average of the
remaining exponents is zero, so some child suffices for the induction.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- `Γ = R_JJ / tr R` at a node with residual `R` and remaining labels `J`, extended by zeros
outside `J × J`. -/
noncomputable def occupationStep (R : Matrix (Fin n) (Fin n) ℂ) (J : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => if a ∈ J ∧ b ∈ J then R a b / trace R else 0

/-- `a_i = Γ_ii Z_i / Z`: the probability that the next label is `i`, for the law of the order
conditional on completing `J` (`d + 1 = |J|`). -/
noncomputable def completionStepProb (d : ℕ) (R : Matrix (Fin n) (Fin n) ℂ) (J : Finset (Fin n))
    (i : Fin n) : ℝ :=
  (R i i).re / (trace R).re * orderWeight d (pivotStep R i) (J.erase i) / orderWeight (d + 1) R J

/-- The paper's `M`: the mean, under the order conditional on completing `J`, of the sum of `Γ`
over the remaining steps, each `Γ` extended by zeros in deleted positions. It satisfies
`M = ∑_{i ∈ J} a_i N_i` with `N_i = Γ + M_i`, and `M = 0` at a leaf. Used with `d = |J|`. -/
noncomputable def occupationMean :
    ℕ → Matrix (Fin n) (Fin n) ℂ → Finset (Fin n) → Matrix (Fin n) (Fin n) ℂ
  | 0, _, _ => 0
  | d + 1, R, J => ∑ i ∈ J, ((completionStepProb d R J i : ℝ) : ℂ) •
      (occupationStep R J + occupationMean d (pivotStep R i) (J.erase i))

/-- `M_S`: the conditional mean at the root of the tree of orders of `S`. -/
noncomputable def rootMean (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  occupationMean S.card A S

lemma completionStepProb_nonneg {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    (d : ℕ) (J : Finset (Fin n)) (i : Fin n) : 0 ≤ completionStepProb d R J i := by
  exact div_nonneg (mul_nonneg (div_nonneg (re_diag_nonneg hR i) (re_trace_nonneg hR))
    (orderWeight_nonneg _ _ (pivotStep_posSemidef hR i) _)) (orderWeight_nonneg _ _ hR _)

lemma sum_completionStepProb {R : Matrix (Fin n) (Fin n) ℂ} {d : ℕ} {J : Finset (Fin n)}
    (hZ : 0 < orderWeight (d + 1) R J) : ∑ i ∈ J, completionStepProb d R J i = 1 := by
  unfold completionStepProb
  rw [← Finset.sum_div, ← orderWeight.eq_2, div_self hZ.ne']

/-- The conditional mean separates into the present contribution and a PSD future. -/
lemma occupationMean_succ {R : Matrix (Fin n) (Fin n) ℂ} {d : ℕ} {J : Finset (Fin n)}
    (hZ : 0 < orderWeight (d + 1) R J) :
    occupationMean (d + 1) R J = occupationStep R J + ∑ i ∈ J,
      (completionStepProb d R J i : ℂ) • occupationMean d (pivotStep R i) (J.erase i) := by
  simp_rw [occupationMean.eq_2, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Complex.ofReal_sum, sum_completionStepProb hZ, Complex.ofReal_one, one_smul]

/-- Padding by zero is conjugation by a diagonal projection. -/
lemma occupationStep_posSemidef {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    (J : Finset (Fin n)) : (occupationStep R J).PosSemidef := by
  let D := diagonal fun i => if i ∈ J then (1 : ℂ) else 0
  have he : occupationStep R J = (trace R)⁻¹ • (Dᴴ * R * D) := by
    ext a b
    by_cases ha : a ∈ J <;> by_cases hb : b ∈ J <;>
      simp [D, occupationStep, ha, hb, diagonal_mul, mul_diagonal, div_eq_mul_inv, mul_comm]
  rw [he]
  exact (hR.conjTranspose_mul_mul_same D).smul (inv_nonneg.mpr hR.trace_nonneg)

lemma occupationMean_posSemidef {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    (d : ℕ) (J : Finset (Fin n)) : (occupationMean d R J).PosSemidef := by
  induction d generalizing R J with
  | zero => rw [occupationMean]; exact PosSemidef.zero
  | succ d ih =>
    rw [occupationMean]
    refine posSemidef_sum _ fun i _ => ?_
    exact ((occupationStep_posSemidef hR J).add (ih (pivotStep_posSemidef hR i) _)).smul
      (Complex.zero_le_real.mpr (completionStepProb_nonneg hR d J i))

lemma occupationMean_posDef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {S : Finset (Fin n)} {d : ℕ} (hd : S.card = d) (hZ : 0 < orderWeight d A S) :
    (principal A S).PosDef → (principal (occupationMean d A S) S).PosDef := by
  intro hP
  cases d with
  | zero =>
    have : IsEmpty ↥S := by rw [Finset.card_eq_zero.mp hd]; infer_instance
    exact ((occupationMean_posSemidef hA 0 S).submatrix _).posDef_iff_det_ne_zero.mpr (by simp)
  | succ d =>
    have ht : 0 < trace A := by
      refine lt_of_le_of_ne' hA.trace_nonneg fun h => ?_
      have h0 := hA.trace_eq_zero_iff.mp h
      simp [h0, orderWeight] at hZ
    have hstep : (principal (occupationStep A S) S).PosDef := by
      have he : principal (occupationStep A S) S = (trace A)⁻¹ • principal A S := by
        ext a b
        simp [principal, occupationStep, a.property, b.property, div_eq_mul_inv, mul_comm]
      rw [he]
      exact hP.smul (inv_pos.mpr ht)
    rw [occupationMean_succ hZ, principal, submatrix_add]
    refine hstep.add_posSemidef (PosSemidef.submatrix ?_ _)
    refine posSemidef_sum _ fun i _ => ?_
    exact (occupationMean_posSemidef (pivotStep_posSemidef hA i) _ _).smul
      (Complex.zero_le_real.mpr (completionStepProb_nonneg hA d S i))

/-- Section 3: `M` is positive definite on `J`, since `Γ` is; at the root, `(M_S)_SS ≻ 0` for a
supported `S`. -/
theorem rootMean_posDef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {S : Finset (Fin n)}
    (hrank : S.card < A.rank) (hμ : 0 < pivotLaw A S) :
    (principal (rootMean A S) S).PosDef := by
  apply occupationMean_posDef hA rfl hμ
  exact principal_posDef_of_pivotLaw_pos hA hrank hμ

lemma occupationMean_off {J : Finset (Fin n)} {i : Fin n} (hi : i ∉ J) (j : Fin n)
    (d : ℕ) (R : Matrix (Fin n) (Fin n) ℂ) : occupationMean d R J i j = 0 := by
  induction d generalizing R J with
  | zero => simp [occupationMean]
  | succ d ih =>
    rw [occupationMean, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : i ∉ J.erase k := fun h => hi (Finset.mem_of_mem_erase h)
    simp [occupationStep, hi, ih hk]

lemma occupationStep_diag {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) :
    (occupationStep R J i i).re = (R i i).re / (trace R).re := by
  have he : occupationStep R J i i = (((R i i).re / (trace R).re : ℝ) : ℂ) := by
    simp [occupationStep, hi, coe_re_of_nonneg hR.trace_nonneg,
      coe_re_of_nonneg (hR.diag_nonneg (i := i))]
  rw [he, Complex.ofReal_re]

lemma principal_child_posDef {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    {S : Finset (Fin n)} (hS : (principal R S).PosDef) {i : Fin n} (hi : i ∈ S) :
    (principal (pivotStep R i) (S.erase i)).PosDef := by
  have h : R i i ≠ 0 := (hS.diag_pos (i := ⟨i, hi⟩)).ne'
  have hn := hS.det_pos.ne'
  rw [det_principal_pivot hi h] at hn
  exact ((pivotStep_posSemidef hR i).submatrix _).posDef_iff_det_ne_zero.mpr
    (right_ne_zero_of_mul hn)

lemma active_weight_pos {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    {S : Finset (Fin n)} (hS : (principal R S).PosDef) {i : Fin n} (hi : i ∈ S) :
    0 < (R i i).re / (trace R).re := by
  have hd : 0 < (R i i).re := (Complex.lt_def.mp (hS.diag_pos (i := ⟨i, hi⟩))).1
  refine div_pos hd (hd.trans_le ?_)
  rw [re_trace_eq_sum_diag]
  exact Finset.single_le_sum (fun j _ => re_diag_nonneg hR j) (Finset.mem_univ i)

lemma orderWeight_pos {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    {S : Finset (Fin n)} (hS : (principal R S).PosDef) {d : ℕ} (hd : S.card = d) :
    0 < orderWeight d R S := by
  induction d generalizing R S with
  | zero => simp [orderWeight]
  | succ d ih =>
    rw [orderWeight]
    refine Finset.sum_pos (fun i hi => mul_pos (active_weight_pos hR hS hi) ?_)
      (Finset.card_pos.mp (by omega))
    exact ih (pivotStep_posSemidef hR i) (principal_child_posDef hR hS hi)
      (by rw [Finset.card_erase_of_mem hi, hd]; rfl)

lemma occupation_singleton {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    {S : Finset (Fin n)} (hd : S.card = 1) (hZ : 0 < orderWeight 1 R S) :
    orderWeight 1 R S ^ 2 ≤ 4 ^ (1 - 1 : ℕ) * (principal (occupationMean 1 R S) S).det.re *
      ∏ j ∈ S, (occupationMean 1 R S j j).re := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hd
  have hm : occupationMean 1 R {i} = occupationStep R {i} := by
    rw [occupationMean_succ hZ]
    simp [occupationMean]
  let j : ↥({i} : Finset (Fin n)) := ⟨i, Finset.mem_singleton_self i⟩
  have : Subsingleton ↥({i} : Finset (Fin n)) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    exact (Finset.mem_singleton.mp x.property).trans (Finset.mem_singleton.mp y.property).symm
  rw [hm, det_eq_elem_of_subsingleton _ j, Finset.prod_singleton]
  change _ ≤ 4 ^ (1 - 1 : ℕ) * (occupationStep R {i} i i).re * _
  rw [occupationStep_diag hR (Finset.mem_singleton_self i)]
  simp [orderWeight, sq]

/-- Induction at any node, with the actual active coordinates used for determinants. -/
lemma occupation_bound_node {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef)
    {S : Finset (Fin n)} {d : ℕ} (hd : S.card = d) (hZ : 0 < orderWeight d R S) :
    (principal R S).PosDef →
    orderWeight d R S ^ 2 ≤ 4 ^ (d - 1) * (principal (occupationMean d R S) S).det.re *
      ∏ j ∈ S, (occupationMean d R S j j).re := by
  induction d generalizing R S with
  | zero =>
    rw [Finset.card_eq_zero.mp hd]
    simp [orderWeight]
  | succ d ih =>
    intro hS
    by_cases h0 : d = 0
    · subst d; exact occupation_singleton hR hd hZ
    let a := completionStepProb d R S
    let G := occupationStep R S
    let C := fun i => occupationMean d (pivotStep R i) (S.erase i)
    let M := occupationMean (d + 1) R S
    let z := fun i => orderWeight d (pivotStep R i) (S.erase i)
    have herase : ∀ i ∈ S, (S.erase i).card = d :=
      fun i hi => by rw [Finset.card_erase_of_mem hi, hd]; rfl
    have hz : ∀ i ∈ S, 0 < z i := fun i hi =>
      orderWeight_pos (pivotStep_posSemidef hR i) (principal_child_posDef hR hS hi) (herase i hi)
    have ha : ∀ i ∈ S, 0 < a i := fun i hi =>
      div_pos (mul_pos (active_weight_pos hR hS hi) (hz i hi)) hZ
    have hM : (principal M S).PosDef := occupationMean_posDef hR hd hZ hS
    obtain ⟨i, hi, hcost⟩ := good_occupation_child (Finset.card_pos.mp (by omega)) hM a C ha
      (sum_completionStepProb hZ) (occupationMean.eq_2 R S d) (occupationMean_succ hZ)
    have hC : (C i).PosSemidef := occupationMean_posSemidef (pivotStep_posSemidef hR i) _ _
    have hc : ∀ j, C i i j = 0 := fun j => occupationMean_off (Finset.notMem_erase i S) j _ _
    have hG := occupationStep_posSemidef hR S
    have hg : 0 < (G i i).re := by
      rw [show G = occupationStep R S from rfl, occupationStep_diag hR hi]
      exact active_weight_pos hR hS hi
    have hm : 0 < (M i i).re := (Complex.lt_def.mp (hM.diag_pos (i := ⟨i, hi⟩))).1
    have hchildPD := principal_child_posDef hR hS hi
    have hcp : (principal (C i) (S.erase i)).PosDef :=
      occupationMean_posDef (pivotStep_posSemidef hR i) (herase i hi) (hz i hi) hchildPD
    have hdiag := child_diag_product hi hM hC (hc i)
    have hd1 := det_child_le hG hC hi hg hc hcp
    have hgi : ((G + C i) i i).re = (G i i).re := by rw [Matrix.add_apply, hc, add_zero]
    have hni : 0 < (principal (G + C i) S ⟨i, hi⟩ ⟨i, hi⟩).re := hgi.symm ▸ hg
    have hd2 := det_le_keep_diag hM ((hG.add hC).submatrix ((↑) : S → Fin n)) ⟨i, hi⟩ hni
    have hh := hd1.trans hd2
    change (G i i).re * _ ≤ ((G + C i) i i).re / (M i i).re * _ * _ at hh
    rw [hgi] at hh
    have he : (G i i).re * z i / a i = orderWeight (d + 1) R S := by
      rw [div_eq_iff (ha i hi).ne', mul_comm (orderWeight _ _ _)]
      unfold a G z completionStepProb
      rw [occupationStep_diag hR hi, div_mul_cancel₀ _ hZ.ne']
    have hdM : 0 ≤ (principal M S).det.re := (Complex.lt_def.mp hM.det_pos).1.le
    have hP : 0 ≤ ∏ j ∈ S.erase i, (M j j).re :=
      Finset.prod_nonneg fun j _ => re_diag_nonneg (occupationMean_posSemidef hR _ _) j
    have hchild := ih (pivotStep_posSemidef hR i) (herase i hi) (hz i hi) hchildPD
    have key := occupation_scalar (ha i hi) hg hm (by positivity) hdM
      (Finset.prod_nonneg fun j (_ : j ∈ S.erase i) => re_diag_nonneg hC j)
      hP hh hdiag (by
        rw [Fintype.card_coe, hd, herase i hi]; push_cast
        rw [hd] at hcost
        push_cast at hcost
        unfold principal at hcost ⊢
        unfold G
        linarith only [hcost]) hchild
    rw [he, Finset.mul_prod_erase S (fun j => (M j j).re) hi, ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ d)] at key
    exact key

/-- **Lemma 3.1 (Occupation bound).** For a supported `r`-set `S`,
`μ(S)² ≤ 4^{r-1} det M_S ∏_{j ∈ S} (M_S)_jj`. -/
theorem occupation_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    {S : Finset (Fin n)} (hS : S.card = r) (hrank : r < A.rank) (hμ : 0 < pivotLaw A S) :
    pivotLaw A S ^ 2 ≤
      4 ^ (r - 1) * (det (principal (rootMean A S) S)).re *
        ∏ j ∈ S, (rootMean A S j j).re := by
  subst r
  apply occupation_bound_node hA rfl hμ
  exact principal_posDef_of_pivotLaw_pos hA hrank hμ

end Proof
