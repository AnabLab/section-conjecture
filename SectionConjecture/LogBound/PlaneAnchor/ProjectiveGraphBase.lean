module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Polarization.Global
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Pure
import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricPolarizations
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import all OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Polarization.Local
import all OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Polarization.Global

/-!
# Inputs for the algebraic graph of a polarization

The three facts about geometric period systems used in
`SectionConjecture.LogBound.PlaneAnchor.ProjectiveGraph` (C2.8 of the plan on issue #2721, as
specified in issue #3165). They combine steps of the proof of openai/math that smooth projective
families are polarized, which are private to
`OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Polarization.{Local, Global}`.

* `exists_generic_graph`: a rational polarizing subspace whose de Rham form at one marking `u` is
  defined over the residue field of `u`, and such that vectors of regular functions that lie in it
  at `u` lie in it everywhere.
* `exists_clear_denominators`: a vector over the residue field of a marking is, up to a nonzero
  scalar, the value of a vector of regular functions.
* `weight_eq_bot_and_top`: the cohomology of a smooth projective family is pure.
-/

public section

namespace SectionConjecture.LogBound.PlaneAnchor.Regular.ProjectiveGraph

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Groups IteratedPeriods PeriodRelations.Adelic.Polarization GradedPolarizationLaws

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- A sound horizontal geometric panel has a rational subspace that polarizes the weight `w` part
at every marking, and a marking `u` at which its de Rham form is defined over the residue field and
from which membership of vectors of regular functions propagates to all markings. -/
theorem exists_generic_graph (P : Panel p H n) (hs : P.Sound) (hh : P.Horizontal) (hg : P.Geo)
    (w : ℤ) :
    ∃ (u : H.Mark) (L : Lag n),
      (∀ t, Paint w ((P.fiber t).W (w - 1)) ((P.fiber t).W w) (P.fiber t).action L) ∧
      DefinedOver (residue u) (SetLike.coe (prism w (arch P u ⊤) L)) ∧
      ∀ b : n ⊕ n → H.A, H.eval u ∘ b ∈ prism w (arch P u ⊤) L →
        ∀ v, H.eval v ∘ b ∈ prism w (arch P v ⊤) L := by
  have := GeometricWeightTheory.holds
  have := @Cell.Frames.PeriodBC.assembled
  have := @MumfordTate.FrameMixed.assembled
  obtain ⟨u, pr⟩ := promoted hs hh w
  obtain ⟨L, b, d⟩ := exists_polarizing_subspace_definedOver (X := glassy P u) (geo_arch hg u) w
  obtain ⟨hall, hm⟩ := pr L b.defined
  have M : (glassy P u).HasMHS id (P.fiber u) := ⟨fun _ => rfl, fun _ => definedOver_top _⟩
  rw [M.W_eq] at b
  exact ⟨u, L, hall b, d, hm⟩

/-- A vector with entries in the residue field of a marking is, up to a nonzero scalar, the value
of a vector of regular functions. -/
theorem exists_clear_denominators {ι : Type} [Fintype ι] {u : H.Mark} {x : ι → ℂ}
    (hx : IsRationalPoint (residue u) x) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ b : ι → H.A, H.eval u ∘ b = d • x :=
  clear_vector hx

/-- The degree `i` cohomology of a smooth projective family is pure of weight `i`. -/
theorem weight_eq_bot_and_top {V : HodgeSystem p H n} {Y : SchFT H.A} [Smooth Y.π]
    [IsProjective Y.π] {i : ℤ} (l : Marking H n (.single Y) i) (hl : l.DefinesRail V)
    (x : H.Mark) : (V.fiber x).W (i - 1) = ⊥ ∧ (V.fiber x).W i = ⊤ :=
  have := @Geo.Mixed.assembled
  single_pure l hl x

end SectionConjecture.LogBound.PlaneAnchor.Regular.ProjectiveGraph
