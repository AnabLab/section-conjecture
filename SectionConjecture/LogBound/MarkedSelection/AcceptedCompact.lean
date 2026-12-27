import SectionConjecture.LogBound.MarkedSelection.ArchCompact
import SectionConjecture.LogBound.PeriodBoxes.Embedding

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
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres Marking AGp.Mark JointPlan PeriodBoxes Sampling
open AffinePackets.Graph.Extensions AlgebraicGeometry
attribute [local instance] Packet.ground Packet.tower

variable [Algebra f.π.F ℂ] {A D₀ : Type} [CommRing A] [Algebra k A] [CommRing D₀]
  (left right : l.T.R →ₐ[k] A) (π : D₀ →+* A) (N : Type) [CommRing N] [Algebra D₀ N]

namespace LocalSplitting.Receiver.Pullback

variable [Algebra.IsAlgebraic ℚ k] (q : A →ₐ[k] k)
  (hl : q.comp left = l.T.origin) (hr : q.comp right = l.T.origin)
  (hopen : IsOpenImmersion (pairMap l.T left right))

include hl hr hopen in
/-- Choose a compact set and a neighbourhood of zero before the packet.
For every accepted label in a smaller set, all compatible readings restrict
to points of the same compact set after the change of coefficients. -/
theorem compact_accepted :
    letI : Algebra f.π.F A := ((algebraMap k A).comp f.π.incl).toAlgebra
    ∃ K : Set (Sol (algebraMap f.π.F ℂ) A), IsCompact K ∧
      ∃ U₀ ∈ 𝓝 (0 : (model f.π.A).pt (Vertical.base f.π.F ℂ)), ∀ W₀ ⊆ U₀,
        ∀ {C₁ : ℕ} {r : Stages f C₁} {E : IntermediateField f.π.F ℂ_[p]}
          {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
          {t i q : ℕ} {P : Packet r E D B W t i q} {a : P.Label}
          {σ ρ : Type} {w : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero w}
          {α : Rate T.forms} {F : IntermediateField ℚ k} {n : ℕ} {H : D.ListOnOpen z α F n}
          (C : Centre P a H) (g : qbar ≃ₐ[ℚ] qbar) (τ : qbar →+* ℂ),
          PeriodBoxes.accepted (W := W₀) P.point.Z.points P.point.C.sample.s P.readings.shift a
            (τ.comp (subq P.point.C.sample.s.L)) →
          ∀ {Γ : Type} (qb : Γ → Cover π N →+* qbar),
            let χ := g.symm.toRingEquiv.toRingHom.comp C.ext.toQ
            (∀ j, (qb j).comp ((algebraMap A (Cover π N)).comp left.toRingHom) =
              χ.comp (C.g.q (r.level i)).toRingHom) →
            (∀ j, (qb j).comp ((algebraMap A (Cover π N)).comp right.toRingHom) =
              χ.comp l.T.origin.toRingHom) →
            ∀ j, ∃ z ∈ K, (τ.comp (g.toRingEquiv.toRingHom.comp (qb j))).comp
              (algebraMap A (Cover π N)) = z.toRingHom := by
  have h0 := compact_samples left right π N q hl hr hopen
  obtain ⟨K, hK, H⟩ := h0
  -- An eventual statement is the membership of its set in the filter.
  refine ⟨K, hK, _, H, fun W₀ hW₀ => ?_⟩
  intro C₁ r E s D B W t i q' P a σ ρ w z T α F n M C g τ accepted Γ qb χ h₁ h₂ j
  -- Acceptance gives the algebra map, its restriction and the location in `W₀`.
  obtain ⟨φ, hφ, hloc⟩ := accepted
  exact hW₀ hloc C φ rfl (qb j) g τ hφ (h₁ j) (h₂ j)

end LocalSplitting.Receiver.Pullback
end
end SectionConjecture.LogBound
