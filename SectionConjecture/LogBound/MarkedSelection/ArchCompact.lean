import SectionConjecture.LogBound.LocalSplitting.PairCompact
import SectionConjecture.LogBound.MarkedCentres.ArchProjection
import SectionConjecture.LogBound.MarkedSelection.Retained

/-!
# One working compact at the selected infinite places

Trmark 119–141 and trchoice 46–60. The complex location retained by
the selection is common to all compatible ordinary representatives.
An extension of the embedding to the full cover can be chosen after
the packet and the automorphism of the marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open SAV Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres Marking AGp.Mark JointPlan PeriodBoxes Sampling
open AffinePackets.Graph.Extensions AlgebraicGeometry
attribute [local instance] Packet.ground Packet.tower

variable [Algebra f.π.F ℂ] {A D₀ : Type} [CommRing A] [Algebra k A] [CommRing D₀]
  (left right : l.T.R →ₐ[k] A) (π : D₀ →+* A) (N : Type) [CommRing N] [Algebra D₀ N]

namespace LocalSplitting.Receiver.Pullback

/-- The compact contains every reading with the given model location.
The first equation identifies the sample and the second the origin. -/
def Captures [Algebra f.π.F A] (K : Set (Sol (algebraMap f.π.F ℂ) A))
    (u : (model f.π.A).pt (Vertical.base f.π.F ℂ)) : Prop :=
  ∀ {C₁ : ℕ} {r : Stages f C₁} {E : IntermediateField f.π.F ℂ_[p]}
    {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
    {t i q : ℕ} {P : Packet r E D B W t i q} {a : P.Label}
    {σ ρ : Type} {w : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero w}
    {α : Rate T.forms} {F : IntermediateField ℚ k} {n : ℕ} {H : D.ListOnOpen z α F n}
    (C : Centre P a H) (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ),
    points f.π.A ℂ (f.π.A.map φ
      (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift a)) = u →
    ∀ (qb : Cover π N →+* qbar) (g : qbar ≃ₐ[ℚ] qbar) (τ : qbar →+* ℂ),
      φ.toRingHom = τ.comp (subq P.point.C.sample.s.L) →
      let χ := g.symm.toRingEquiv.toRingHom.comp C.ext.toQ
      qb.comp ((algebraMap A (Cover π N)).comp left.toRingHom) =
        χ.comp (C.g.q (r.level i)).toRingHom →
      qb.comp ((algebraMap A (Cover π N)).comp right.toRingHom) = χ.comp l.T.origin.toRingHom →
      ∃ z ∈ K, ((τ.comp g.toRingEquiv.toRingHom).comp qb).comp (algebraMap A (Cover π N)) =
        z.toRingHom

variable [Algebra.IsAlgebraic ℚ k] (q : A →ₐ[k] k)
  (hl : q.comp left = l.T.origin) (hr : q.comp right = l.T.origin)
  (hopen : IsOpenImmersion (pairMap l.T left right))

include hl hr hopen in
/-- Choose the compact even before fixing the marked samples. -/
theorem compact_samples :
    letI : Algebra f.π.F A := ((algebraMap k A).comp f.π.incl).toAlgebra
    ∃ K : Set (Sol (algebraMap f.π.F ℂ) A), IsCompact K ∧
      ∀ᶠ u in 𝓝 (0 : (model f.π.A).pt (Vertical.base f.π.F ℂ)),
        Captures left right π N K u := by
  let : Algebra f.π.F A := ((algebraMap k A).comp f.π.incl).toAlgebra
  obtain ⟨K, hK, H⟩ := compact_pairMap_cover f.π.toProjector l.T left right q hl hr hopen
    (E := N) π
  refine ⟨K, hK, ?_⟩
  filter_upwards [H] with u hu
  intro C₁ r E s D B W t i q P a σ ρ w z T α F n M C φ h qb g τ he χ h₁ h₂
  apply hu qb g τ C.ext.toQ (C.g.q (r.level i)) h₁ h₂
  rw [← h]
  exact C.arch_projection τ φ he

end LocalSplitting.Receiver.Pullback

open LocalSplitting.Receiver.Pullback
open RowAssembly RowLaws VolumeComparison.PriceSelection
open PadicSchanuel.LocalWeights Construction MarkedLimits RowAssembly.Lists

namespace MarkedSelection.Selection

variable [NumberField f.π.F] [Algebra.IsAlgebraic ℚ k]
  {d : ℕ} {R : Roof qbar Set.univ}
  {g : ℕ → Frame D}
  {Q : ∀ m i, Level r E B t d R (g m).plan i → Prop}
  {place : Reverse.Place p}
  (v : Selection r E B t d R place g Q)
  {ha : r.Affine} {w : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((design ha v.costs w).plan.experiments sel).s.Schedule)

/-- At all sufficiently late indices the working compact contains
all readings above the chosen embedding, with their original labels.
Use `arch` and `arch_eq` on the retained level to obtain the reading
at the sampled infinite place itself. -/
theorem compact_retained (hn : Narrows g) (q : A →ₐ[k] k)
    (hl : q.comp left = l.T.origin) (hr : q.comp right = l.T.origin)
    (hopen : IsOpenImmersion (pairMap l.T left right)) :
    letI : Algebra f.π.F A := ((algebraMap k A).comp f.π.incl).toAlgebra
    ∃ K : Set (Sol (algebraMap f.π.F ℂ) A), IsCompact K ∧
      ∀ᶠ i in atTop, Captures left right π N K (location u i) := by
  let : Algebra f.π.F A := ((algebraMap k A).comp f.π.incl).toAlgebra
  obtain ⟨K, hK, H⟩ := compact_samples left right π N q hl hr hopen
  exact ⟨K, hK, (v.toward u hn).eventually H⟩

end MarkedSelection.Selection
end
end SectionConjecture.LogBound
