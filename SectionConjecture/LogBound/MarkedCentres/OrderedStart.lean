import SectionConjecture.LogBound.MarkedCentres.InternalPair
import SectionConjecture.LogBound.LocalSplitting.OrderedPairs
import SectionConjecture.LogBound.SignedSamples.CommonLabelPaths

/-!
# The translated start of every ordered internal reading

Trperiod 982–1013 and trmean 190–205, 316–323. At the embedding
of the observed label use the same point of the pair chart for
all common lifts. Every representative of the period reading gives
the required left argument, even on the boundary of the period cell.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open SAV Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws Marking AGp.Mark
attribute [local instance] Packet.ground Packet.tower

open AffinePackets.Graph.Extensions CategoryTheory AlgebraicGeometry Limits

namespace MarkedCentres

open TraceCharts Trace

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {a : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero a}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {n : ℕ}
  {H : D.ListOnOpen z α K n}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i q : ℕ}

variable [Algebra f.π.F ℂ]

variable {P : Packet r E D B W t i q} {a : P.Label} (C : Centre P a H)

open PeriodBoxes TraceRows LocalSplitting.Receiver Pullback

attribute [local instance] PairPatch.ring PairPatch.alg Packet.positive

variable {X I : Type} {d : l.T.R} {s₀ : X → l.T.R} {δ : I → l.T.R}
  (patch : PairPatch l.T d s₀ δ)
  (A₁ : Type) [CommRing A₁] [Algebra (Localization.Away d) A₁]
  {Γ : Type} [Nonempty Γ] {b₀ b₁ : Localization.Away d →+* k}
  (order : Γ ≃ Sol b₁ A₁) (pair : Sol b₀ A₁ ≃ Sol b₁ A₁)

local notation "ringC" => Pullback.Cover patch.plus.toRingHom A₁
local notation "inc" => algebraMap patch.A ringC
local notation "v₀" => C.g.q (r.level i)

set_option maxHeartbeats 400000 in
/-- Read the common list in its prescribed order after undoing the
coefficient change of the division tape. This is the starting point
in the internal clause of `Perturbation.ReadsBoth`. -/
theorem Centre.ordered_start [Algebra k ℂ]
    (hopen : IsOpenImmersion (pairMap l.T patch.left patch.right))
    (τ : qbar →+* ℂ) (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (he : φ.toRingHom = τ.comp (subq P.point.C.sample.s.L))
    (hι : algebraMap k ℂ = τ.comp C.ext.toQ)
    (hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ)
    (g : qbar ≃ₐ[ℚ] qbar) (b' : Sol b₀ A₁ → ringC →+* qbar)
    (hl : ∀ x, (b' x).comp ((inc).comp patch.left.toRingHom) =
      (g.symm.toRingEquiv.toRingHom.comp C.ext.toQ).comp (v₀).toRingHom)
    (hr : ∀ x, (b' x).comp ((inc).comp patch.right.toRingHom) =
      (g.symm.toRingEquiv.toRingHom.comp C.ext.toQ).comp l.T.origin.toRingHom)
    {ι : Type} [Fintype ι] (Q : Origin f.π.A f.π.a) (V : ι → Cut f.π.A)
    (hg : 0 < f.π.a) (c₀ : PeriodBoxes.Coordinates f.π.A (2 * f.π.a))
    (u : Space f.π.a)
    (hp : TraceRows.project ((Cut.divisors Q V hg).sections c₀).region.B u =
      c₀.values P.point.Z.points P.point.C.sample.s P.readings.shift φ a) :
    let common := fun j => g.toRingEquiv.toRingHom.comp (b' (pair.symm (order j)))
    ∃ x : patch.A →ₐ[k] ℂ,
      (∀ j, (τ.comp (common j)).comp inc = x.toRingHom) ∧
      x.comp patch.right = l.T.atZero ℂ ∧
      l.T.point (x.comp patch.left) = pointAt hi (targetCart f.π.toProjector) Q.lie u := by
  let q' := fun j => b' (pair.symm (order j))
  have hpair := patch.common_pair_restriction A₁ (g.symm.toRingEquiv.toRingHom.comp C.ext.toQ)
    hopen v₀ q' (fun j => hl _) (fun j => hr _)
  exact internal_pair l.T τ C.ext.toQ hι g patch.left patch.right inc q' v₀
    (fun j => hl _) (fun j => hr _) hpair (Cut.divisors Q V hg) c₀ u
    (f.π.A.map φ (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift a))
    hp _ (C.left_period hi τ φ he Q u)

end MarkedCentres
end
end SectionConjecture.LogBound
