/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Proof.TraceFacts
public import Proof.Reduction
public import Proof.Expectation
public import Proof.OccupationBound
public import Proof.ConditionalMean
public import Proof.GaussianSum
public import Proof.LikelihoodBound
public import Proof.TailBound
public import Proof.Main

/-!
# Proof library

Root module: imports every file under `lean/Proof/`: `Defs`, the supporting `TraceFacts` and
`Expectation`, one file per paper lemma (`Reduction`, `OccupationBound`, `ConditionalMean`,
`GaussianSum`, `LikelihoodBound`, `TailBound`), and `Main`.
-/
