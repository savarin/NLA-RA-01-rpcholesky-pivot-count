module

public import Proof.Determinant
public import Proof.Reduction

/-!
# Keeping one diagonal entry in the determinant estimate

For M positive definite, apply the trace bound to K = M⁻¹ + eᵢ eᵢ* / Nᵢᵢ
and N. The extra trace is one and the determinant gain is at least Mᵢᵢ / Nᵢᵢ.
This gives the estimate of Section 3 after dropping the nonpositive term.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℂ}

lemma det_le_keep_diag (hM : M.PosDef) (hN : N.PosSemidef) (i : ι)
    (hni : 0 < (N i i).re) :
    N.det.re ≤ (N i i).re / (M i i).re * M.det.re *
      Real.exp ((trace (M⁻¹ * N)).re + 1 - Fintype.card ι) := by
  let g := (N i i).re
  let m := (M i i).re
  have hg : 0 < g := hni
  have hm : 0 < m := (Complex.lt_def.mp (hM.diag_pos (i := i))).1
  let e : ι → ℂ := Pi.single i 1
  let E : Matrix ι ι ℂ := Matrix.single i i 1
  let K := M⁻¹ + (g⁻¹ : ℝ) • E
  have hE : E.PosSemidef := by
    have h := posSemidef_vecMulVec_self_star e
    simpa [e, E, single_eq_single_vecMulVec_single] using h
  have hK : K.PosSemidef := hM.inv.posSemidef.add (hE.smul (inv_nonneg.mpr hg.le))
  have ht : (trace (K * N)).re = (trace (M⁻¹ * N)).re + 1 := by
    unfold K E
    rw [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, trace_single_mul, smul_eq_mul,
      one_mul, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    exact congrArg (_ + ·) (inv_mul_cancel₀ hg.ne')
  have hd : K.det.re * M.det.re = 1 + m / g := by
    rw [← det_mul_re hK]
    have h1 : K * M = 1 + vecMulVec (((g⁻¹ : ℝ) : ℂ) • e) (e ᵥ* M) := by
      unfold K E e
      rw [Matrix.add_mul, pd_inv_mul hM, single_eq_single_vecMulVec_single, Matrix.smul_mul,
        vecMulVec_mul, smul_vecMulVec, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    rw [h1, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
      smul_eq_mul]
    rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
    simp [e, m, div_eq_mul_inv, mul_comm]
  have hb := det_mul_le_exp_trace hK hN
  rw [ht] at hb
  have hn : 0 ≤ N.det.re := (Complex.le_def.mp hN.det_nonneg).1
  have hm' : 0 ≤ M.det.re := (Complex.le_def.mp hM.posSemidef.det_nonneg).1
  have hle : 1 ≤ g / m * M.det.re * K.det.re := by
    rw [mul_assoc, mul_comm M.det.re, hd]
    field_simp
    linarith
  calc
    _ ≤ g / m * M.det.re * K.det.re * N.det.re := le_mul_of_one_le_left hn hle
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (mul_nonneg (div_nonneg hg.le hm.le) hm')

variable {n : ℕ}

/-- At an active label, N = Γ + child, with a zero row and column in the child. -/
lemma det_child_le {G C : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef)
    (hC : C.PosSemidef) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (hg : 0 < (G i i).re) (hc : ∀ j, C i j = 0)
    (hp : (principal C (S.erase i)).PosDef) :
    (G i i).re * (principal C (S.erase i)).det.re ≤ (principal (G + C) S).det.re := by
  have hc' : ∀ j, C j i = 0 := fun j => by rw [← hC.1.apply j i, hc, star_zero]
  have hg' : G i i ≠ 0 := by intro h; simp [h] at hg
  have hn : (G + C) i i ≠ 0 := by simpa [hc] using hg'
  have he : pivotStep (G + C) i = C + pivotStep G i := by
    ext a b
    simp [pivotStep, hc, hc', add_left_comm, add_assoc, sub_eq_add_neg]
  have hps := (pivotStep_posSemidef hG i).submatrix ((↑) : ↥(S.erase i) → Fin n)
  have hpd := hp.add_posSemidef hps
  rw [det_principal_pivot hi hn, he, Matrix.add_apply, hc, add_zero,
    ← coe_re_of_nonneg (hG.diag_nonneg (i := i)), Complex.re_ofReal_mul, Complex.ofReal_re]
  refine mul_le_mul_of_nonneg_left (det_mono_pd hpd hp.posSemidef ?_) hg.le
  change (principal C (S.erase i) + principal (pivotStep G i) (S.erase i) -
    principal C (S.erase i)).PosSemidef
  rw [add_sub_cancel_left]
  exact hps

end Proof
