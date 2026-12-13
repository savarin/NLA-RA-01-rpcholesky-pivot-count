/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof

/-!
# Optimal pivot count for RPCholesky trace approximation (Solution)

Repeats `Challenge.lean` word for word, definitions included, and proves the theorem from the
proof library under `lean/Proof/`. The library repeats the three definitions in
`lean/Proof/Defs.lean`; `key` below shows the two copies of the expected residual trace agree.
-/

@[expose] public section

namespace NLA.RA01

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- One exact-arithmetic RPCholesky update at pivot `j`: `R - R(:,j) R(j,:) / R j j`. -/
noncomputable def pivotStep (R : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  R - (R j j)⁻¹ • vecMulVec (fun a => R a j) (fun b => R j b)

open scoped Classical in
/-- `expectedResidualTrace k R` is `𝔼 tr R_k` for RPCholesky started from `R₀ = R`. While the
residual is nonzero, the pivot `j` is drawn with probability `(R_t)_{jj} / tr R_t`; a zero residual
stays zero. -/
noncomputable def expectedResidualTrace : ℕ → Matrix (Fin n) (Fin n) ℂ → ℝ
  | 0, R => (trace R).re
  | k + 1, R =>
      if R = 0 then 0
      else ∑ j, ((R j j).re / (trace R).re) * expectedResidualTrace k (pivotStep R j)

/-- `τ_r(A) = ∑_{j > r} λ_j(A)`, the sum of the eigenvalues after the `r` largest. Mathlib's
`IsHermitian.eigenvalues₀` lists the eigenvalues in decreasing order (`eigenvalues₀_antitone`);
with zero-based indices the eigenvalues after the `r` largest are those with index `j ≥ r`. -/
noncomputable def tailEigenvalueSum (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) => r ≤ (j : ℕ)),
    hA.eigenvalues₀ j

/-- **RA-01 with `C = 19`.** For every Hermitian positive-semidefinite `A ∈ ℂ^{n×n}`, every
integer `1 ≤ r ≤ n` and every `0 < ε < 1`, `k = min n ⌈19 r / ε⌉` steps of RPCholesky give
`𝔼 tr R_k ≤ (1 + ε) τ_r(A)`. -/
theorem rpcholesky_universal_pivot_count :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (r : ℕ) (ε : ℝ),
      1 ≤ r → r ≤ n → 0 < ε → ε < 1 →
        expectedResidualTrace (min n ⌈19 * (r : ℝ) / ε⌉₊) A ≤
          (1 + ε) * tailEigenvalueSum A hA.1 r := by
  have key : ∀ {m : ℕ} (k : ℕ) (R : Matrix (Fin m) (Fin m) ℂ),
      expectedResidualTrace k R = Proof.expectedResidualTrace k R := by
    intro m k
    induction k with
    | zero => intro R; rfl
    | succ k ih =>
      intro R
      simp only [expectedResidualTrace, Proof.expectedResidualTrace, ih, pivotStep,
        Proof.pivotStep]
  exact fun n A hA r ε hr hrn hε hε1 =>
    (key _ _).trans_le (Proof.rpcholesky_universal_pivot_count n A hA r ε hr hrn hε hε1)

end NLA.RA01
