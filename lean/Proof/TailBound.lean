/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.LikelihoodBound
public import Proof.Iteration
public import Proof.Volume

/-!
# Tail bound (paper, Lemma 6.1)

When `rank A > r`, after `10 r + ⌈9 r / ε⌉` steps the expected residual trace is at most
`(1 + ε) τ_r(A)`. With `t = r / τ` and the potential `P(R) = det(I + tR)` the paper goes in four
phases, each stated here:

    (a) 𝔼 √P(R_r)    ≤ e^{5r}       `expectation_sqrt_potential_le`   proved from (a0)–(a2) and 1.3
    (b) 𝔼 P(R_{2r})  ≤ e^{8r}       `expectation_potential_le`         proved from (a)
    (c) 𝔼 tr R_{10r} ≤ 9τ           `expectedResidualTrace_ten_mul_le` proved from (b)
    (d) 𝔼 tr R_m ≤ 9τ ⟹ 𝔼 tr R_{m+⌈9r/ε⌉} ≤ (1+ε)τ  `expectedResidualTrace_drift`  proved from (d0)

Phase (a) uses (a0) the residual after `r` steps depends only on the pivot set, `R(S)` (Schur
complement), so `𝔼 f(R_r) = ∑_S μ(S) f(R(S))`; (a1) `𝔼_ν P(R(S)) ≤ e^{3r}`; (a2) supported sets have
`ν(S) > 0`; then Cauchy–Schwarz with Proposition 1.3. Phase (d) uses (d0) the one-step drift
`𝔼[T' | R] ≤ T - (T - τ)₊² / (r T)` for `0 ⪯ R ⪯ A`, its tangent line, and a recurrence.
The Tail bound itself is proved from (c) and (d).
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- (a2) Supported sets have `ν(S) > 0`: `A_SS ≻ 0` (Lemma 2.1) and `e_r(A) > 0`. -/
theorem volumeLaw_pos_of_pivotLaw_pos {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {r : ℕ} {S : Finset (Fin n)} (hS : S.card = r) (hrank : r < A.rank)
    (hμ : 0 < pivotLaw A S) : 0 < volumeLaw A hA.1 S := by
  have h1 := (principal_posDef_of_pivotLaw_pos hA (hS ▸ hrank) hμ).det_pos
  have h2 := esymmEigenvalues_pos hA (r := S.card) (hS ▸ hrank.le)
  exact div_pos (Complex.lt_def.mp h1).1 h2

/-- `ν(S) > 0` forces `A_SS ≻ 0`, since `A_SS ⪰ 0` with nonzero determinant. -/
theorem principal_posDef_of_volumeLaw_pos {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {S : Finset (Fin n)} (hν : 0 < volumeLaw A hA.1 S) : (principal A S).PosDef := by
  refine (hA.submatrix _).posDef_iff_det_ne_zero.mpr fun h => ?_
  simp [volumeLaw, principal, h] at hν

/-- (a1) `𝔼_ν P(R(S)) ≤ e^{3r}`: by Schur complements `𝔼_ν e_j(R(S)) = C(r+j, j) e_{r+j}(A) / e_r(A)
≤ C(r+j, j) τ^j / j!`, summed with weights `t^j`. -/
theorem sum_volumeLaw_potential_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    (hrank : r < A.rank) :
    ∑ S ∈ (Finset.univ.powersetCard r).filter (fun S => 0 < volumeLaw A hA.1 S),
      volumeLaw A hA.1 S * potential (r / tailEigenvalueSum A hA.1 r) (setResidual A S) ≤
        Real.exp (3 * r) := by
  let t := (r : ℝ) / tailEigenvalueSum A hA.1 r
  let F := (Finset.univ.powersetCard r).filter (fun S => 0 < volumeLaw A hA.1 S)
  have hτ := tailEigenvalueSum_pos hA hrank
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hτ.le
  have he := esymmEigenvalues_pos hA hrank.le
  have hd := damped_psd hA ht
  calc
    _ = potential t A * (∑ S ∈ F, (principal (damped t A) S).det.re) /
        esymmEigenvalues A hA.1 r := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨hSr, hν⟩ := Finset.mem_filter.mp hS
      rw [volumeLaw, (Finset.mem_powersetCard.mp hSr).2, div_mul_eq_mul_div,
        det_mul_potential_set hA ht (principal_posDef_of_volumeLaw_pos hA hν)]
    _ ≤ _ := by
      rw [div_le_iff₀ he]
      refine le_trans ?_ (damped_weight_bound hA (hrank.le.trans (Matrix.rank_le_width A)) ht
        (div_mul_cancel₀ _ hτ.ne'))
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun S _ _ => ?_)) (potential_pos hA ht).le
      exact (Complex.le_def.mp (hd.submatrix ((↑) : S → Fin n)).det_nonneg).1

/-- **Phase (a).** `𝔼 √P(R_r) ≤ e^{5r}`, by Cauchy–Schwarz from Proposition 1.3 and (a0)–(a2). -/
theorem expectation_sqrt_potential_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {r : ℕ} (hrank : r < A.rank) :
    expectation (fun R => √(potential (r / tailEigenvalueSum A hA.1 r) R)) r A ≤
      Real.exp (5 * r) := by
  set t : ℝ := r / tailEigenvalueSum A hA.1 r with ht
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg r) (tailEigenvalueSum_nonneg hA r)
  set P : Finset (Fin n) → ℝ := fun S => potential t (setResidual A S) with hPdef
  rw [expectation_eq_sum_pivotLaw hA hrank]
  set F := (Finset.univ.powersetCard r).filter (fun S => 0 < volumeLaw A hA.1 S) with hFdef
  set G := (Finset.univ.powersetCard r).filter (fun S => 0 < pivotLaw A S) with hGdef
  have hP : ∀ S ∈ F, 0 ≤ P S := fun S hS =>
    (potential_pos (setResidual_posSemidef hA
      (principal_posDef_of_volumeLaw_pos hA (Finset.mem_filter.mp hS).2)) ht0).le
  have hGF : G ⊆ F := fun S hS => by
    obtain ⟨hS1, hμ⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr
      ⟨hS1, volumeLaw_pos_of_pivotLaw_pos hA (Finset.mem_powersetCard.mp hS1).2 hrank hμ⟩
  have hν : ∀ S ∈ F, 0 < volumeLaw A hA.1 S := fun S hS => (Finset.mem_filter.mp hS).2
  -- Sets with `μ(S) = 0` contribute nothing.
  have h1 : ∑ S ∈ Finset.univ.powersetCard r, pivotLaw A S * √(P S) =
      ∑ S ∈ G, pivotLaw A S * √(P S) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hSG => ?_
    have h0 : pivotLaw A S = 0 := le_antisymm
      (not_lt.mp fun h => hSG (Finset.mem_filter.mpr ⟨hS, h⟩)) (pivotLaw_nonneg hA S)
    simp [h0]
  -- Cauchy–Schwarz with `μ √P = (μ / √ν) (√ν √P)`.
  have h2 : (∑ S ∈ G, pivotLaw A S * √(P S)) ^ 2 ≤
      (∑ S ∈ G, pivotLaw A S ^ 2 / volumeLaw A hA.1 S) *
        ∑ S ∈ G, volumeLaw A hA.1 S * P S := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq G (fun S => pivotLaw A S / √(volumeLaw A hA.1 S))
      (fun S => √(volumeLaw A hA.1 S) * √(P S))
    have e1 : ∀ S ∈ G, pivotLaw A S / √(volumeLaw A hA.1 S) *
        (√(volumeLaw A hA.1 S) * √(P S)) = pivotLaw A S * √(P S) := by
      intro S hS
      have : √(volumeLaw A hA.1 S) ≠ 0 := (Real.sqrt_pos.mpr (hν S (hGF hS))).ne'
      field_simp
    have e2 : ∀ S ∈ G, (pivotLaw A S / √(volumeLaw A hA.1 S)) ^ 2 =
        pivotLaw A S ^ 2 / volumeLaw A hA.1 S := by
      intro S hS
      rw [div_pow, Real.sq_sqrt (hν S (hGF hS)).le]
    have e3 : ∀ S ∈ G, (√(volumeLaw A hA.1 S) * √(P S)) ^ 2 = volumeLaw A hA.1 S * P S := by
      intro S hS
      rw [mul_pow, Real.sq_sqrt (hν S (hGF hS)).le, Real.sq_sqrt (hP S (hGF hS))]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at hcs
    exact hcs
  have h3 : ∑ S ∈ G, pivotLaw A S ^ 2 / volumeLaw A hA.1 S ≤ Real.exp (7 * r) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hGF fun S hS _ =>
      div_nonneg (sq_nonneg _) (hν S hS).le).trans (likelihood_bound hA hrank)
  have h4 : ∑ S ∈ G, volumeLaw A hA.1 S * P S ≤ Real.exp (3 * r) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hGF fun S hS _ =>
      mul_nonneg (hν S hS).le (hP S hS)).trans (sum_volumeLaw_potential_le hA hrank)
  have h5 : (∑ S ∈ G, pivotLaw A S * √(P S)) ^ 2 ≤ Real.exp (5 * r) ^ 2 := by
    have hA0 : 0 ≤ ∑ S ∈ G, pivotLaw A S ^ 2 / volumeLaw A hA.1 S :=
      Finset.sum_nonneg fun S hS => div_nonneg (sq_nonneg _) (hν S (hGF hS)).le
    calc (∑ S ∈ G, pivotLaw A S * √(P S)) ^ 2
        ≤ (∑ S ∈ G, pivotLaw A S ^ 2 / volumeLaw A hA.1 S) *
            ∑ S ∈ G, volumeLaw A hA.1 S * P S := h2
      _ ≤ Real.exp (7 * r) * Real.exp (3 * r) := mul_le_mul h3 h4
          (Finset.sum_nonneg fun S hS => mul_nonneg (hν S (hGF hS)).le (hP S (hGF hS)))
          (Real.exp_pos _).le
      _ = Real.exp (5 * r) ^ 2 := by rw [← Real.exp_add, sq, ← Real.exp_add]; ring_nf
  rw [h1]
  nlinarith [Real.exp_pos (5 * (r : ℝ))]

/-- **Phase (b).** `𝔼 P(R_{2r}) ≤ e^{8r}`: the conditional bound `𝔼[P(R') | R] ≤ 4e P(R)^{1-1/r}`,
iterated `r` times from phase (a) by concavity, with `(1 - 1/r)^r ≤ 1/2` and `P ≥ 1`. -/
theorem expectation_potential_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    (hr : 1 ≤ r) (hrank : r < A.rank) :
    expectation (potential (r / tailEigenvalueSum A hA.1 r)) (2 * r) A ≤ Real.exp (8 * r) := by
  let τ := tailEigenvalueSum A hA.1 r
  let P := potential (n := n) (r / τ)
  have hτ := tailEigenvalueSum_pos hA hrank
  have hrn := hrank.le.trans (Matrix.rank_le_width A)
  rw [two_mul, expectation_add]
  calc
    _ ≤ expectation (fun X => Real.exp (3 * r) * √(P X)) r A :=
      expectation_mono hA (fun X hX hAX =>
        conditional_potential_block hX hr hrn hτ (tailEigenvalueSum_mono hA hX hAX r)) _
    _ ≤ _ := by
      rw [expectation_scale (fun X => √(P X)) _ _ hA]
      refine (mul_le_mul_of_nonneg_left (expectation_sqrt_potential_le hA hrank)
        (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring

/-- **Phase (c).** `𝔼 tr R_{10r} ≤ 9τ`: on `tr R > 8τ` the conditional contraction factor of `P` is
at most `1/4`; after `8r` more steps, with `P(R) ≥ t tr R`. -/
theorem expectedResidualTrace_ten_mul_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {r : ℕ} (hr : 1 ≤ r) (hrank : r < A.rank) :
    expectedResidualTrace (10 * r) A ≤ 9 * tailEigenvalueSum A hA.1 r := by
  let τ := tailEigenvalueSum A hA.1 r
  let P := potential (n := n) (r / τ)
  have hτ : 0 < τ := tailEigenvalueSum_pos hA hrank
  have hc : (1 / 4 : ℝ) ^ (8 * r) * Real.exp (8 * r) ≤ 1 := by
    have he : Real.exp (8 * r) = Real.exp 1 ^ (8 * r) := by
      rw [← Real.exp_natCast_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    rw [he, ← mul_pow]
    exact pow_le_one₀ (by positivity) (by linarith [Real.exp_one_lt_three])
  rw [expectedResidualTrace_eq_expectation, show 10 * r = 2 * r + 8 * r by omega, expectation_add]
  calc
    _ ≤ expectation (fun X => 8 * τ + τ * ((1 / 4 : ℝ) ^ (8 * r)) * P X) (2 * r) A :=
      expectation_mono hA (fun X hX hAX =>
        conditional_trace_block hX hr hτ (tailEigenvalueSum_mono hA hX hAX r) _) _
    _ ≤ 8 * τ + τ * ((1 / 4 : ℝ) ^ (8 * r)) * Real.exp (8 * r) := by
      rw [expectation_affine P _ _ _ hA]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (expectation_potential_le hA hr hrank) (by positivity))
    _ ≤ 9 * τ := by
      rw [mul_assoc τ]
      linarith [mul_le_mul_of_nonneg_left hc hτ.le]

/-! ### The drift phase -/

/-- Tangent line of the convex `φ(T) = (T - τ)₊² / T` at `e > τ`, divided by `r`. -/
theorem drift_tangent {τ e T r : ℝ} (hτ : 0 < τ) (he : τ < e) (hr : 0 < r) :
    T - max (T - τ) 0 ^ 2 / (r * T) ≤
      (e - (e - τ) ^ 2 / (r * e)) + (1 - (1 - τ ^ 2 / e ^ 2) / r) * (T - e) := by
  have he0 : 0 < e := by linarith
  have key : (e - τ) ^ 2 / e + (1 - τ ^ 2 / e ^ 2) * (T - e) ≤ max (T - τ) 0 ^ 2 / T := by
    rcases le_or_gt T τ with hTτ | hTτ
    · rw [max_eq_right (by linarith)]
      have hid : (e - τ) ^ 2 / e + (1 - τ ^ 2 / e ^ 2) * (T - e) =
          (e - τ) * (T * (e + τ) - 2 * e * τ) / e ^ 2 := by
        field_simp; ring
      rw [hid]
      have : (e - τ) * (T * (e + τ) - 2 * e * τ) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
        nlinarith
      simpa using div_nonpos_of_nonpos_of_nonneg this (sq_nonneg e)
    · rw [max_eq_left (by linarith)]
      have hT0 : 0 < T := by linarith
      have hid : (T - τ) ^ 2 / T - ((e - τ) ^ 2 / e + (1 - τ ^ 2 / e ^ 2) * (T - e)) =
          τ ^ 2 * (e - T) ^ 2 / (T * e ^ 2) := by
        field_simp; ring
      have : 0 ≤ τ ^ 2 * (e - T) ^ 2 / (T * e ^ 2) := by positivity
      linarith
  have h1 : max (T - τ) 0 ^ 2 / (r * T) = (max (T - τ) 0 ^ 2 / T) / r := by
    rw [div_div, mul_comm T r]
  have h2 : ((e - τ) ^ 2 / e + (1 - τ ^ 2 / e ^ 2) * (T - e)) / r ≤ (max (T - τ) 0 ^ 2 / T) / r :=
    div_le_div_of_nonneg_right key hr.le
  have h3 : (e - (e - τ) ^ 2 / (r * e)) + (1 - (1 - τ ^ 2 / e ^ 2) / r) * (T - e) =
      T - ((e - τ) ^ 2 / e + (1 - τ ^ 2 / e ^ 2) * (T - e)) / r := by
    field_simp; ring
  rw [h1, h3]
  linarith

/-- The recurrence of the drift phase: from `e₀ ≤ 9τ`, a nonincreasing sequence with
`e_{k+1} ≤ e_k - (e_k - τ)² / (r e_k)` while `e_k > τ` satisfies `e_k ≤ τ + 9rτ / (k + 9r/8)`. -/
theorem drift_recurrence {τ r : ℝ} (hτ : 0 < τ) (hr : 1 ≤ r) (e : ℕ → ℝ) (h0 : e 0 ≤ 9 * τ)
    (hanti : ∀ k, e (k + 1) ≤ e k)
    (hstep : ∀ k, τ < e k → e (k + 1) ≤ e k - (e k - τ) ^ 2 / (r * e k)) :
    ∀ k : ℕ, e k ≤ τ + 9 * r * τ / (k + 9 * r / 8) := by
  have hr0 : 0 < r := by linarith
  intro k
  induction k with
  | zero =>
    have : 9 * r * τ / ((0 : ℕ) + 9 * r / 8) = 8 * τ := by
      rw [Nat.cast_zero, zero_add]; field_simp
    rw [this]; linarith
  | succ k ih =>
    set D : ℝ := (k : ℝ) + 9 * r / 8 with hD
    have hD0 : 9 * r / 8 ≤ D := by rw [hD]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hDpos : 0 < D := by linarith
    have hcast : ((k + 1 : ℕ) : ℝ) + 9 * r / 8 = D + 1 := by push_cast; rw [hD]; ring
    rw [hcast]
    have hB' : 0 ≤ 9 * r * τ / (D + 1) := by positivity
    by_cases hx : τ < e k
    · set a : ℝ := 9 * r / D with ha
      have ha0 : 0 ≤ a := by positivity
      have ha8 : a ≤ 8 := by rw [ha, div_le_iff₀ hDpos]; linarith
      set B : ℝ := τ + τ * a with hB
      have hBeq : τ + 9 * r * τ / D = B := by rw [hB, ha]; ring
      rw [hBeq] at ih
      have hBpos : 0 < B := by positivity
      -- `h(x) = x - (x - τ)² / (r x)` is nondecreasing on `x ≥ τ`
      have hmono : e k - (e k - τ) ^ 2 / (r * e k) ≤ B - (B - τ) ^ 2 / (r * B) := by
        have hx0 : 0 < e k := by linarith
        have hid : B - (B - τ) ^ 2 / (r * B) - (e k - (e k - τ) ^ 2 / (r * e k)) =
            (B - e k) * (r - 1 + τ ^ 2 / (e k * B)) / r := by
          field_simp; ring
        have : 0 ≤ (B - e k) * (r - 1 + τ ^ 2 / (e k * B)) / r := by
          apply div_nonneg _ hr0.le
          apply mul_nonneg (by linarith)
          have : 0 ≤ τ ^ 2 / (e k * B) := by positivity
          linarith
        linarith
      have hBval : (B - τ) ^ 2 / (r * B) = τ * (a ^ 2 / (r * (1 + a))) := by
        rw [hB]; field_simp; ring
      have h1 : a ^ 2 / (9 * r) ≤ a ^ 2 / (r * (1 + a)) :=
        div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by nlinarith)
      have h2 : a - a ^ 2 / (9 * r) ≤ 9 * r / (D + 1) := by
        rw [ha]
        have hid : 9 * r / D - (9 * r / D) ^ 2 / (9 * r) = 9 * r * (D - 1) / D ^ 2 := by
          field_simp
        rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg D]
      calc e (k + 1) ≤ e k - (e k - τ) ^ 2 / (r * e k) := hstep k hx
        _ ≤ B - (B - τ) ^ 2 / (r * B) := hmono
        _ = τ + τ * (a - a ^ 2 / (r * (1 + a))) := by rw [hBval, hB]; ring
        _ ≤ τ + τ * (a - a ^ 2 / (9 * r)) := by gcongr
        _ ≤ τ + τ * (9 * r / (D + 1)) := by gcongr
        _ = τ + 9 * r * τ / (D + 1) := by ring
    · push Not at hx
      linarith [hanti k]

/-- **Phase (d), drift.** If `𝔼 tr R_m ≤ 9τ`, then `⌈9r/ε⌉` further steps give `(1 + ε)τ`: the
one-step drift, averaged against its tangent line at `e = 𝔼 tr R_{m+k}` (the paper's Jensen
step), gives `e_{k+1} ≤ e_k - (e_k - τ)² / (r e_k)` while `e_k > τ`, and the recurrence does the
rest. -/
theorem expectedResidualTrace_drift {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {r : ℕ}
    (hr : 1 ≤ r) (hrank : r < A.rank) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {m : ℕ}
    (hm : expectedResidualTrace m A ≤ 9 * tailEigenvalueSum A hA.1 r) :
    expectedResidualTrace (m + ⌈9 * (r : ℝ) / ε⌉₊) A ≤ (1 + ε) * tailEigenvalueSum A hA.1 r := by
  set τ := tailEigenvalueSum A hA.1 r with hτdef
  have hτ : 0 < τ := tailEigenvalueSum_pos hA hrank
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  set e : ℕ → ℝ := fun k => expectedResidualTrace (m + k) A with he
  have hanti : ∀ k, e (k + 1) ≤ e k := fun k =>
    expectedResidualTrace_antitone hA (by omega)
  have hstep : ∀ k, τ < e k → e (k + 1) ≤ e k - (e k - τ) ^ 2 / (r * e k) := by
    intro k hk
    set x := e k with hx
    set b : ℝ := 1 - (1 - τ ^ 2 / x ^ 2) / r with hb
    set a : ℝ := (x - (x - τ) ^ 2 / (r * x)) - b * x with ha
    have h1 : e (k + 1) = expectation (fun R => expectedResidualTrace 1 R) (m + k) A := by
      change expectedResidualTrace ((m + k) + 1) A = _
      rw [expectedResidualTrace_eq_expectation, expectation_succ_eq]
      congr 1
      funext R
      exact (expectedResidualTrace_eq_expectation 1 R).symm
    have h2 : expectation (fun R => expectedResidualTrace 1 R) (m + k) A ≤
        expectation (fun R => a + b * (trace R).re) (m + k) A := by
      refine expectation_mono hA (fun R hR hAR => ?_) (m + k)
      refine (expectedResidualTrace_one_le hA hR hAR hr).trans ?_
      have := drift_tangent (T := (trace R).re) hτ hk hr0
      have hlin : a + b * (trace R).re =
          (x - (x - τ) ^ 2 / (r * x)) + b * ((trace R).re - x) := by rw [ha]; ring
      rw [hlin]
      exact this
    rw [expectation_affine_trace a b (m + k) A hA] at h2
    have h3 : a + b * expectedResidualTrace (m + k) A = x - (x - τ) ^ 2 / (r * x) := by
      rw [ha]; ring
    rw [h1]
    linarith
  have hrec := drift_recurrence hτ hr1 e (by simpa [he] using hm) hanti hstep
  set K := ⌈9 * (r : ℝ) / ε⌉₊ with hK
  have hKge : 9 * (r : ℝ) / ε ≤ K := Nat.le_ceil _
  have hpos : 0 < 9 * (r : ℝ) / ε := by positivity
  have h4 : 9 * r * τ / ((K : ℝ) + 9 * r / 8) ≤ ε * τ := by
    calc 9 * r * τ / ((K : ℝ) + 9 * r / 8) ≤ 9 * r * τ / (9 * r / ε) :=
          div_le_div_of_nonneg_left (by positivity) hpos (by linarith)
      _ = ε * τ := by field_simp
  have := hrec K
  simp only [he] at this
  linarith

/-- **Tail bound (Lemma 6.1).** After `10 r + ⌈9 r / ε⌉` steps the expected residual trace is at
most `(1 + ε) τ_r(A)` when `rank A > r`: phase (c), then the drift (d). -/
theorem expectedResidualTrace_tail_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {r : ℕ} (hr : 1 ≤ r) (_hrn : r ≤ n) (hrank : r < A.rank) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    expectedResidualTrace (10 * r + ⌈9 * (r : ℝ) / ε⌉₊) A ≤
      (1 + ε) * tailEigenvalueSum A hA.1 r :=
  expectedResidualTrace_drift hA hr hrank hε hε1 (expectedResidualTrace_ten_mul_le hA hr hrank)

end Proof
