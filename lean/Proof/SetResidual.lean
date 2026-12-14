module

public import Proof.Expectation

/-!
# Residuals on sets and the pivot law

A bordered minor computes one entry of the residual. Eliminating a nonzero pivot
in both minors cancels its scalar factor, which gives the recursion on sets.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- `R(S)`: the residual after pivoting on the set `S`, the Schur complement
`A - A_{:S} A_SS⁻¹ A_{S:}`. -/
noncomputable def setResidual (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  A - A.submatrix id ((↑) : S → Fin n) * (principal A S)⁻¹ * A.submatrix ((↑) : S → Fin n) id

/-- (a0), Schur complement: a Schur complement of a positive-semidefinite matrix on a positive
definite block is positive semidefinite. -/
theorem setResidual_posSemidef {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {S : Finset (Fin n)} (hS : (principal A S).PosDef) : (setResidual A S).PosSemidef := by
  let B := A.submatrix ((↑) : S → Fin n) id
  have he : Bᴴ = A.submatrix id ((↑) : S → Fin n) := by
    unfold B
    rw [conjTranspose_submatrix, hA.1.eq]
  let _ := hS.isUnit.invertible
  have hp : (fromBlocks (principal A S) B Bᴴ A).PosSemidef := by
    rw [he]
    let u := Sum.elim ((↑) : S → Fin n) (id : Fin n → Fin n)
    have heq : fromBlocks (principal A S) B (A.submatrix id ((↑) : S → Fin n)) A =
        A.submatrix u u := by
      ext (a | a) (b | b) <;> rfl
    rw [heq]
    exact hA.submatrix u
  have hs := (PosDef.fromBlocks₁₁ B A hS).mp hp
  rw [he] at hs
  exact hs

lemma rank_le_pivotStep_add_one (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    A.rank ≤ (pivotStep A i).rank + 1 := by
  have h : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, (X + Y).rank ≤ X.rank + Y.rank := by
    intro X Y
    rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
      mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hh := h (pivotStep A i) (A - pivotStep A i)
  rw [add_sub_cancel] at hh
  refine hh.trans (Nat.add_le_add_left ?_ _)
  rw [pivotStep, sub_sub_cancel, ← smul_vecMulVec]
  exact rank_vecMulVec_le _ _

/-- Last row a, last column b. Both may repeat labels in the top-left block. -/
noncomputable def bordered (A : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) (a b : Fin n) :
    Matrix (↥S ⊕ Unit) (↥S ⊕ Unit) ℂ :=
  A.submatrix (Sum.elim (↑) (fun _ => a)) (Sum.elim (↑) (fun _ => b))

lemma det_bordered {A : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)}
    (h : (principal A S).det ≠ 0) (a b : Fin n) :
    (bordered A S a b).det = (principal A S).det * setResidual A S a b := by
  let B := Matrix.of fun i : S => fun _ : Unit => A i b
  let C := Matrix.of fun _ : Unit => fun i : S => A a i
  let D := Matrix.of fun _ _ : Unit => A a b
  have he : bordered A S a b = fromBlocks (principal A S) B C D := by
    ext (x | x) (y | y) <;> rfl
  let _ := ((Matrix.isUnit_iff_isUnit_det (principal A S)).mpr
    (isUnit_iff_ne_zero.mpr h)).invertible
  rw [he, det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique (n := Unit)]
  rfl

lemma det_bordered_pivot {A : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) (hii : A i i ≠ 0) (a b : Fin n) :
    (bordered A S a b).det = A i i * (bordered (pivotStep A i) (S.erase i) a b).det := by
  let e : (Unit ⊕ (↥(S.erase i) ⊕ Unit)) ≃ (↥S ⊕ Unit) :=
    (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (pivotEquiv S i hi) (Equiv.refl _))
  let u (j : Fin n) := Sum.elim ((↑) : ↥(S.erase i) → Fin n) (fun _ : Unit => j)
  have he : (bordered A S a b).submatrix e e =
      A.submatrix (Sum.elim (fun _ : Unit => i) (u a)) (Sum.elim (fun _ : Unit => i) (u b)) := by
    ext (x | x | x) (y | y | y) <;> rfl
  rw [← det_submatrix_equiv_self e (bordered A S a b), he, det_pivot_border hii]
  rfl

lemma setResidual_pivot {A : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) (hii : A i i ≠ 0)
    (hT : (principal (pivotStep A i) (S.erase i)).det ≠ 0) :
    setResidual A S = setResidual (pivotStep A i) (S.erase i) := by
  have hd : (principal A S).det ≠ 0 := by
    rw [det_principal_pivot hi hii]
    exact mul_ne_zero hii hT
  ext a b
  have hb := det_bordered_pivot hi hii a b
  rw [det_bordered hd, det_bordered hT, ← mul_assoc, ← det_principal_pivot hi hii] at hb
  exact mul_left_cancel₀ hd hb

lemma setResidual_empty (A : Matrix (Fin n) (Fin n) ℂ) : setResidual A ∅ = A := by
  ext a b
  simp [setResidual, Matrix.mul_apply]

/-- Write the law of a set as a sum over its possible first labels. -/
lemma sum_pivotLaw_succ (A : Matrix (Fin n) (Fin n) ℂ) (r : ℕ)
    (g : Finset (Fin n) → ℝ) :
    ∑ S ∈ Finset.univ.powersetCard (r + 1), pivotLaw A S * g S =
      ∑ i, ((A i i).re / (trace A).re) *
        ∑ T ∈ (Finset.univ.powersetCard r).filter (i ∉ ·),
          pivotLaw (pivotStep A i) T * g (insert i T) := by
  let F := (Finset.univ : Finset (Fin n)).powersetCard (r + 1)
  let w := fun (S : Finset (Fin n)) (i : Fin n) =>
    ((A i i).re / (trace A).re) * orderWeight r (pivotStep A i) (S.erase i) * g S
  calc
    _ = ∑ S ∈ F, ∑ i ∈ S, w S i := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [pivotLaw, (Finset.mem_powersetCard.mp hS).2, orderWeight, Finset.sum_mul]
    _ = ∑ i, ∑ S ∈ F.filter (i ∈ ·), w S i :=
      Finset.sum_comm' fun S i => by simp
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_bij' (fun S _ => S.erase i) (fun T _ => insert i T)
        ?_ ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hS
        simp [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.mp hs).2]
      · intro T hT
        obtain ⟨ht, hi⟩ := Finset.mem_filter.mp hT
        simp [F, Finset.card_insert_of_notMem hi, (Finset.mem_powersetCard.mp ht).2]
      · exact fun S hS => Finset.insert_erase (Finset.mem_filter.mp hS).2
      · exact fun T hT => Finset.erase_insert (Finset.mem_filter.mp hT).2
      · intro S hS
        obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hS
        simp only [w, pivotLaw, Finset.insert_erase hi, Finset.card_erase_of_mem hi,
          (Finset.mem_powersetCard.mp hs).2, Nat.add_sub_cancel, mul_assoc]

/-- A supported continuation cannot pivot on the same label twice. -/
lemma notMem_of_pivotLaw_pivotStep_pos {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {i : Fin n} (hii : A i i ≠ 0) {T : Finset (Fin n)}
    (h : 0 < pivotLaw (pivotStep A i) T) : i ∉ T := by
  intro hi
  have hp : (principal (pivotStep A i) T).PosDef :=
    ((pivotStep_posSemidef hA i).submatrix _).posDef_iff_det_ne_zero.mpr
      (principal_det_ne_zero_of_weight rfl h.ne')
  have hn : (pivotStep A i) i i ≠ 0 := (hp.diag_pos (i := ⟨i, hi⟩)).ne'
  simp [pivotStep, vecMulVec_apply, hii] at hn

/-- (a0) When `rank A > r`, the residual after `r` steps is `R(S)` for the set `S` of pivots, in
any order: `𝔼 f(R_r) = ∑_{|S| = r} μ(S) f(R(S))`. -/
theorem expectation_eq_sum_pivotLaw {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    (hrank : r < A.rank) (f : Matrix (Fin n) (Fin n) ℂ → ℝ) :
    expectation f r A = ∑ S ∈ Finset.univ.powersetCard r, pivotLaw A S * f (setResidual A S) := by
  induction r generalizing A with
  | zero => simp [expectation, pivotLaw, orderWeight, setResidual_empty]
  | succ r ih =>
    have h0 : A ≠ 0 := by intro h; simp [h] at hrank
    rw [expectation.eq_2, ite_eq_right h0, sum_pivotLaw_succ A r (fun S => f (setResidual A S))]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hii : A i i = 0
    · simp [hii]
    have hr : r < (pivotStep A i).rank := by
      have := rank_le_pivotStep_add_one A i
      omega
    rw [ih (pivotStep_posSemidef hA i) hr, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    rcases (pivotLaw_nonneg (pivotStep_posSemidef hA i) T).eq_or_lt with hz | hz
    · simp [← hz]
    have hi := notMem_of_pivotLaw_pivotStep_pos hA hii hz
    have hd : (principal (pivotStep A i) ((insert i T).erase i)).det ≠ 0 := by
      rw [Finset.erase_insert hi]
      exact principal_det_ne_zero_of_weight rfl hz.ne'
    rw [ite_eq_left hi, setResidual_pivot (Finset.mem_insert_self i T) hii hd,
      Finset.erase_insert hi]

end Proof
