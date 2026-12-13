/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.TraceFacts
public import Proof.Reduction
public import Proof.TailBound

/-!
# The theorem (paper, proof of Theorem 1.2)

With `C = 19`: if the step count reaches `n`, or `rank A ≤ r`, the residual is exhausted
(Reduction); otherwise `10 r + ⌈9 r / ε⌉ ≤ ⌈19 r / ε⌉`, the expected trace decreases in the number
of steps (Reduction), and the Tail bound applies. The catalog's existential form follows.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped ComplexOrder

/-- The step counts: `10 r + ⌈9 r / ε⌉ ≤ ⌈19 r / ε⌉` for `0 < ε ≤ 1`. -/
theorem steps_le {r : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    10 * r + ⌈9 * (r : ℝ) / ε⌉₊ ≤ ⌈19 * (r : ℝ) / ε⌉₊ := by
  have h9 : 0 ≤ 9 * (r : ℝ) / ε := by positivity
  have h10 : 10 * (r : ℝ) ≤ 10 * (r : ℝ) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hle : 9 * (r : ℝ) / ε + ((10 * r : ℕ) : ℝ) ≤ 19 * (r : ℝ) / ε := by
    push_cast
    calc 9 * (r : ℝ) / ε + 10 * r ≤ 9 * r / ε + 10 * r / ε := by linarith
      _ = 19 * r / ε := by ring
  calc 10 * r + ⌈9 * (r : ℝ) / ε⌉₊ = ⌈9 * (r : ℝ) / ε + ((10 * r : ℕ) : ℝ)⌉₊ := by
        rw [Nat.ceil_add_natCast h9]
        omega
    _ ≤ ⌈19 * (r : ℝ) / ε⌉₊ := Nat.ceil_mono hle

/-- **Theorem 1.2**, RA-01 with `C = 19`. -/
theorem rpcholesky_universal_pivot_count :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (r : ℕ) (ε : ℝ),
      1 ≤ r → r ≤ n → 0 < ε → ε < 1 →
        expectedResidualTrace (min n ⌈19 * (r : ℝ) / ε⌉₊) A ≤
          (1 + ε) * tailEigenvalueSum A hA.1 r := by
  intro n A hA r ε hr hrn hε hε1
  have hR : 0 ≤ (1 + ε) * tailEigenvalueSum A hA.1 r :=
    mul_nonneg (by linarith) (tailEigenvalueSum_nonneg hA r)
  have hrk : r ≤ ⌈19 * (r : ℝ) / ε⌉₊ := by
    have h1 : (r : ℝ) ≤ 19 * (r : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  by_cases hrank : A.rank ≤ r
  · rw [expectedResidualTrace_eq_zero_of_rank_le hA (hrank.trans (le_min hrn hrk))]
    exact hR
  · push Not at hrank
    rcases le_total n ⌈19 * (r : ℝ) / ε⌉₊ with h | h
    · rw [min_eq_left h, expectedResidualTrace_eq_zero_of_rank_le hA (Matrix.rank_le_width A)]
      exact hR
    · rw [min_eq_right h]
      exact (expectedResidualTrace_antitone hA (steps_le hε hε1.le)).trans
        (expectedResidualTrace_tail_bound hA hr hrn hrank hε hε1)

/-- The catalog's question as posed: a universal constant `C ≥ 1` exists (take `C = 19`). -/
theorem exists_universal_pivot_count :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (r : ℕ) (ε : ℝ),
        1 ≤ r → r ≤ n → 0 < ε → ε < 1 →
          expectedResidualTrace (min n ⌈C * r / ε⌉₊) A ≤
            (1 + ε) * tailEigenvalueSum A hA.1 r :=
  ⟨19, by norm_num, rpcholesky_universal_pivot_count⟩

end Proof
