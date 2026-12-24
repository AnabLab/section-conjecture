import SectionConjecture.AbelianVarieties.GoodReduction
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# Points over `F̄_p` of schemes of finite type over `O_k` have finite fields of definition

Let `k/ℚ_p` be finite and `X` locally of finite type over `O_k`. A point `a` of `X` with values in
the residue field `κ = F̄_p` of `ℂ_p` has a field of definition `a.evalField ⊆ κ` (openai/math's
`AlgebraicGeometry.Scheme.pt.evalField`, the image of the residue field at its support; `a` comes
from a point over a subfield `F` exactly when `F` contains it, by
`AlgebraicGeometry.Scheme.pt.exists_map_field_iff`). That field is finite.

Searched Mathlib and openai/math (`OAI/NumberTheory/Transcendence/Geo/Point/`): openai/math has
the field of definition and its criterion, but no finiteness statement for it, and Mathlib has no
finiteness of residue fields at closed points of schemes of finite type.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry

/-- **Standard result.** Let `k/ℚ_p` be finite, `X` a scheme locally of finite type over `O_k`
and `a` a point of `X` with values in the residue field `κ = F̄_p` of `ℂ_p`. Then the field of
definition of `a` (the image in `κ` of the residue field of `X` at the support `x` of `a`) is
finite.

Let `s ∈ Spec O_k` be the image of `x`. Since `κ(s)` embeds into `κ`, of characteristic `p`, `s`
is the closed point and `κ(s) = F_k` is finite. As `X → Spec O_k` is locally of finite type,
`κ(x)` is a finitely generated field extension of `κ(s)` (Hilbert's Nullstellensatz, Stacks
Project, Tag 00FV, Theorem 10.34.1), and it is algebraic, since it embeds into `κ`. So `x` is a
closed point of its fibre and `κ(x)/κ(s)` is finite (Stacks Project, Tag 01TF, Lemma 29.21.3). -/
theorem finite_evalField (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of (placeSubring p (algebraMap k ℂ_[p]))))
    [LocallyOfFiniteType f] (a : X.pt (IsLocalRing.ResidueField (PadicComplexInt p))) :
    Finite a.evalField := by
  sorry

end SectionConjecture.Standard
