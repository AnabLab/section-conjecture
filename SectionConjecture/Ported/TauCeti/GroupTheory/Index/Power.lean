/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.NSmul

/-!
# The index of powers in a finitely generated abelian group

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/GroupTheory/Index/NSmul.lean`.
Only the multiplicative version of the index formula is included.
-/

public section

open Module

namespace Subgroup

/-- **The index of the `n`-th powers in a finitely generated commutative group** `G` is
`n ^ finrank ℤ (Additive G) * #G[n]`, where `G[n]` is the `n`-torsion subgroup. This is
`AddSubgroup.index_range_nsmul_of_fg` read in `Additive G`. -/
theorem index_range_powMonoidHom_of_fg (G : Type*) [CommGroup G] [Group.FG G] {n : ℕ}
    (hn : n ≠ 0) :
    (powMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ (Additive G) * Nat.card (powMonoidHom (α := G) n).ker := by
  have h : (powMonoidHom (α := G) n).toAdditive = nsmulAddMonoidHom n := by
    ext x
    simp
  have := AddSubgroup.index_range_nsmul_of_fg (Additive G) hn
  rwa [← h, MonoidHom.coe_toAdditive_range, MonoidHom.coe_toAdditive_ker,
    index_toAddSubgroup] at this

end Subgroup
