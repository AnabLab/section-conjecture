import SectionConjecture.LogBound.TorusSelection.CodeSeed
import SectionConjecture.LogBound.SeedEstimates.PulledSeed

/-!
# Use the composite frame on the line of the joint seed graph

Trmark 163–209. Evaluate both loop systems over the original
generic point, regardless of the reference used on the new hall.
The level equality concerns the full system on the new line.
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
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

open SeedEstimates.GeneratingLine
open scoped Polynomial

open SeedEstimates SeedEstimates.RootedSweep MarkedCharts.HallFrames
open Transport
open SectionConjecture.LogBound.LegendreBlock

variable [CharZero k] [IsAlgClosed k]

namespace CodeSeed

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {O₀ : VariationTuple}
    {V₀ : TensorPresentation O₀ I₀} (a : CodeSeed σ B.spreadChart V₀)
    {Z : Type} {x₀ : Z → B.ring}
    (M : LineModel B.spreadChart a.lift a.spec a.Q 0 x₀)


open Matrix Polynomial
local instance codeSeedDigit : Digit := ⟨2, Nat.prime_two⟩

variable {J₁ : Hall} {C₁ : Cage J₁}

set_option maxHeartbeats 400000 in
/-- At the realized line, take the same projections of the ordered tensor
and full frames of their common pullback. -/
theorem named [Nonempty I₀] (g : Hom J₁ a.J) (x : J₁.Pt) (hx : g.pt x = a.J.a)
    (r : Pass C₁.W a.C.W) (cage : C₁ = a.C.pull g)
    (base : a.C.baseHom.comp r.toHom = g.comp C₁.baseHom)
    (par : r.ψ a.C.w = C₁.w)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J₁.Pt}
    (placement : Placement C₁ P (fun t => (π t).toRingHom))
    {d n : ℕ} (l : ColumnLoops V₀ d) (q : ColumnLoops V₀.dual d)
    {δ : ℝ} (clear : ∀ j, ClearLoops (O₀.B j) (fun i => Sum.elim l.path q.path i j) δ)
    (shadow : Shadows a.formula {a.J.a ∘ a.u}
      (tupleLoops a.line.centre (Sum.elim l.path q.path)) δ)
    (anti : ∀ x, IteratedPeriods.Antipodal V₀.B 0 (V₀.F x))
    (cost : d ≤ n) (bright : V₀.CenteredVariation d) :
    ∃ G : NamedFrame V₀ (fun j => (a.legs.arm j).comp r) placement n l.M.det.natAbs
        (n.factorial * (n + 1) ^ n),
      ∀ (cov : IsCoveringMap π) {Tag : Type} (W : Tag → Set T),
        (⟨(G.cover cov W).C.W, (G.cover cov W).toSeedFrames⟩ : Σ J, SeedFrames J) =
          ⟨C₁.W, (SeedFrames.ofIntegral (composite_integral V₀ a.legs.arm)).pull r⟩ := by
  apply a.line.named_on_pass g cage r base par l q placement clear shadow x
  · rw [hx]
    exact Set.mem_singleton _
  · exact fun w hw hd good => (a.legs.domain (g.pt x) w).mpr ⟨hw, hd, good⟩
  · exact anti
  · exact cost
  · exact bright
  · rw [cage]
    exact a.C.map_cusp g.ψ a.cusp
  · rw [cage]
    exact a.large.trans_eq (a.C.map_card g.ψ).symm

end CodeSeed
end
end SectionConjecture.LogBound.TorusSelection.Coverage
