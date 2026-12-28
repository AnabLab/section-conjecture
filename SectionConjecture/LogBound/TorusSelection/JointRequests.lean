import SectionConjecture.LogBound.TorusSelection.SeedProducer

/-!
# The ordinary requests of a finite family on a single pointed centre

Trmark 153–209. Tag each original occurrence by its live plan before
taking the common centre. Each plan keeps its own chosen derivations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  {σ : k →+* ℂ}

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

open SeedEstimates.GeneratingLine

set_option maxHeartbeats 400000 in
/-- With the generic evaluation fixed, choose one spread, one injection and
one family of desk marks for all the plans on the refined desk. -/
theorem ordinary_seed_joint (a : U.At 0)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    (δ₀ : Ed.1.A →+* K₁) (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    {J : Type} [Finite J]
    (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    (ts : J → Finset Ed.1.A) (hts : ∀ j, ∀ h ∈ ts j, h ≠ 0) :
    let q := fun j => Ordinary.requests.{0, 0} (s j).plan (s j).allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (B : Centre U (2 * p) K L),
      FiniteDimensional K L ∧ Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ S : SeedSpread B σ, letI : TopologicalSpace B.Fibre := ⊥;
        ∃ (A : S.Actual) (occ : S.Λ ≃ Σ j, Σ c, (q j c).Slot),
          let req := fun x => (q (occ x).1 (occ x).2.1).ask (occ x).2.2
          ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
            (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
            (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
              (carr x).left (carr x).right)
            (m : B.Fibre → (Ed.1 : Hall).Mark),
            Function.Bijective S.kind ∧ Function.Injective δ ∧
            B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧ (∀ j, ∀ h ∈ ts j, IsUnit (δ h)) ∧
            S.Marked A req carr mk diag ∧ S.Central req carr δ ∧ S.DeskMarked req carr δ m := by
  classical
  intro q
  let Λ := Σ j, Σ c, (q j c).Slot
  let req : Λ → Ordinary.PairRequest Bt Ed := fun x => (q x.1 x.2.1).ask x.2.2
  letI := Fintype.ofFinite J
  let tests := Finset.univ.biUnion ts
  have inj : Function.Injective δ₀ := by
    intro x y hxy
    apply Ed.1.generic
    exact (RingHom.congr_fun hδ₀ x).symm.trans
      ((congrArg e hxy).trans (RingHom.congr_fun hδ₀ y))
  have nonzero : ∀ h ∈ tests, δ₀ h ≠ 0 := by
    intro h hh hzero
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hh
    exact hts j h hj (inj (hzero.trans (map_zero δ₀).symm))
  obtain ⟨L, iL, iKL, iK₁L, iT, H, fd, nonempty, card, sep, S, occ, carr, δ, bij,
    comp, units, central, geo⟩ := pair_requests_algebraic a i req δ₀ e he hδ₀ tests nonzero
  obtain ⟨paths, A, mk, diag, marked⟩ := S.exists_marked (req ∘ occ) carr geo nonempty bij
  obtain ⟨m, desk⟩ := S.exists_deskMarked (req ∘ occ) carr δ δ₀ e he hδ₀ comp central
  refine ⟨L, iL, iKL, iK₁L, iT, H, fd, nonempty, card, sep, S.complete paths, A, occ, carr,
    δ, mk, diag, m, bij, ?_, comp, ?_, marked, central, desk⟩
  · intro x y hxy
    apply inj
    apply (algebraMap K₁ L).injective
    exact (RingHom.congr_fun comp x).symm.trans
      ((congrArg H.M.e hxy).trans (RingHom.congr_fun comp y))
  · exact fun j h hh => units h (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hh⟩)

end
end SectionConjecture.LogBound.TorusSelection.Coverage
