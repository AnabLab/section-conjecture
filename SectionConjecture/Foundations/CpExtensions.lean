import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Finite extensions inside `ℂ_p`: the different, `L₀` and `\widehat{k^{ur}}` (#715)

Draft §2 (`intnorms.tex` l.66–75, l.318–322, l.356–362) works with finite extensions `L` of a
`p`-adic field `k`, the valuation of their different `∂(L/k) = v_p(𝔇_{L/k})` normalized by
`v_p(p) = 1`, the maximal unramified subextension `L₀`, and points over `\widehat{k^{ur}}` inside
`ℂ_p`. As in `PartI/EisensteinExpansion.lean` (the draft's Lemma 2.4), everything lives inside
`ℂ_p`. An embedding `k ↪ ℂ_p` is fixed by `[Algebra k ℂ_[p]]`, a finite extension is an
`L : IntermediateField k ℂ_[p]`, and norms are those of `ℂ_p`.

* `CpExt.different k L`: `∂(L/k)`, defined through the inverse different
  `𝔇⁻¹ = {x ∈ L : Tr_{L/k}(x O_L) ⊆ O_k}`. This is `π_L^{-d} O_L` for `𝔇 = π_L^d O_L`, so the
  supremum of `‖x‖` over it is `p^{∂(L/k)}` (J.-P. Serre, *Local Fields*, Springer, 1979,
  Chapter III).
* `CpExt.maxUnramified k L`: `L₀`, generated over `k` by the roots of unity in `L` of order
  prime to `p` (J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter II, §7).
* `CpExt.unramifiedCompletion k`: the closure in `ℂ_p` of `k` adjoined with all roots of unity
  of order prime to `p`, that is, of `k^{ur}`.
* `CpExt.intSubring E`: the valuation subring `O_E = {x ∈ E : ‖x‖ ≤ 1}`.

Searched Mathlib and TauCeti. TauCeti has `differentExponent` and `unramifiedExtension` for its
`ValuativeRel` local fields (`NumberTheory/LocalField/`), which the project's normed-field
logarithms and point topologies do not use. No dependency has these notions for subfields of
`ℂ_p`.
-/

noncomputable section

namespace SectionConjecture.CpExt

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra k ℂ_[p]]

/-- The roots of unity of order prime to `p` in `ℂ_p`. -/
def primeToPRootsOfUnity : Set ℂ_[p] :=
  {x | ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧ x ^ m = 1}

/-- **The different `∂(L/k)`** (draft §2 l.66–68), normalized by `v_p(p) = 1`:
`p^{∂(L/k)}` is the supremum of `‖x‖` over the inverse different
`{x ∈ L : ‖Tr_{L/k}(x y)‖ ≤ 1 for all y ∈ L with ‖y‖ ≤ 1}`. -/
def different (L : IntermediateField k ℂ_[p]) : ℝ :=
  Real.logb p (sSup ((fun x : L ↦ ‖(x : ℂ_[p])‖) ''
    {x : L | ∀ y : L, ‖(y : ℂ_[p])‖ ≤ 1 →
      ‖algebraMap k ℂ_[p] (Algebra.trace k L (x * y))‖ ≤ 1}))

/-- **The maximal unramified subextension `L₀` of `L/k`** (draft §2 l.318): `k` adjoined with
the roots of unity in `L` of order prime to `p`. -/
def maxUnramified (L : IntermediateField k ℂ_[p]) : IntermediateField k ℂ_[p] :=
  IntermediateField.adjoin k ((L : Set ℂ_[p]) ∩ primeToPRootsOfUnity p)

/-- **The completion `\widehat{k^{ur}}` of the maximal unramified extension** inside `ℂ_p`
(draft §2 l.359): the closure of `k` adjoined with the roots of unity of order prime to `p`. -/
def unramifiedCompletion : Subalgebra k ℂ_[p] :=
  (Algebra.adjoin k (primeToPRootsOfUnity p)).topologicalClosure

variable {k} in
/-- The valuation subring `O_E = {x ∈ E : ‖x‖ ≤ 1}` of a subfield `E` of `ℂ_p`. -/
def intSubring (E : IntermediateField k ℂ_[p]) : ValuationSubring E :=
  (PadicComplexInt p).comap (E.val : E →+* ℂ_[p])

end SectionConjecture.CpExt
