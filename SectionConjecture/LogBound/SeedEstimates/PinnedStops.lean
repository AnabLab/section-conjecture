import SectionConjecture.LogBound.TorusCharts.PinnedPaths
import SectionConjecture.LogBound.SeedEstimates.TowerStops

/-!
# Use all the original marked stops after the joint translation

Trmark 163–220. The preliminary cover only supplies sections in the
rational chart. Transfer the table to the actual joint pullback before
reading any of its levels, with the same chart and frames.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open Vertical AV TorusCharts PeriodBounds HodgeBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Transport MarkedCharts TraceCharts
open RootedSweep HallFrames
open scoped Polynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {U₀ : Universal G g} {U : ScalarOpen U₀.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} (σ : k →+* ℂ)
    {O : OriginChart G} (r₀ : U₀.family.Normalized O) {ι : Type} (z₀ : ι → O.R)
    {R : Type} [CommRing R] [IsDomain R]
    {f : MvPolynomial (Fin (g + (model G).dim)) k →+* H.ring} {A : RationalChart f}
    {p : H.ring[X] →+* R} {q : R →+* H.ring} (D : MovingChart A p q)
    {z : H.ring →+* ℂ} {hσ : ∀ i : k, z (f (MvPolynomial.C i)) = σ i}
    {C : Cage (D.orderedHall σ z hσ)}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {π : T → (D.orderedHall σ z hσ).Pt} {Y : VariationTuple}
    {V : TensorPresentation Y I} {arm : ∀ j, Pass C.W (Y.U j)}
    {place : Placement C P (fun t => (π t).toRingHom)}
    {n det bound : ℕ} (F : NamedFrame V arm place n det bound) (n₀ : ℕ)


variable {σ r₀ z₀ D F n₀} {aux : C.aux = 1} (u : TowerStops σ r₀ z₀ D F n₀ aux)

namespace TowerStops

/-- The preliminary tour lists all the holes on the centre. Use
the index of each hole as a `ReferenceFeet.Tests` entry. The one
omitted pair is exactly the cusp, by `u.tour.fixed`. -/
theorem lists_line {W : PuncturedLineData H.ring}
    (central : D.toSpread '' (C.holes : Set (D.orderedHall σ z hσ).A) = W.holes) :
    u.tour.R.Listed W 0 := by
  classical
  intro j y hy
  have mem : y ∈ D.toSpread '' (C.holes : Set (D.orderedHall σ z hσ).A) := by
    rw [central]
    exact hy
  obtain ⟨i, hi, rfl⟩ := mem
  by_cases hj : j = cusp
  · by_cases h0 : i = 0
    · refine Or.inl ⟨?_, ?_⟩
      · rw [h0, map_zero]
      · rw [hj]
        exact u.tour.fixed none
    · have ne : (⟨i, hi⟩ : C.holes) ≠ ⟨0, F.cusp⟩ :=
        fun h => h0 (congrArg Subtype.val h)
      exact Or.inr ⟨⟨(j, ⟨i, hi⟩), Or.inr ne⟩, rfl⟩
  · exact Or.inr ⟨⟨(j, ⟨i, hi⟩), Or.inl hj⟩, rfl⟩

/-- Compare every item consumed by the price table or a ticket.
The cover component of the tour is allowed to change. -/
structure SameStops (v : TowerStops σ r₀ z₀ D F n₀ aux) : Prop where
  point : v.y = u.y
  paths : HEq v.design u.design
  depth : v.tour.m = u.tour.m
  time : HEq v.tour.t u.tour.t
  count : v.tour.n = u.tour.n
  positions : HEq v.tour.order u.tour.order
  functions : HEq v.tour.R.w u.tour.R.w
  lift : HEq v.lift u.lift
  centres : HEq v.X.centre u.X.centre

set_option linter.unusedSectionVars false in
/-- Replace only the proof-carrying cover in the original tour.
Use the equality of functions to transport `fixed`, `sings` and
`centre_eq`. The vertex type and the chart of the lifts stay fixed.
Keep the same order even for repeated positions. -/
theorem change_cover
    (W : (diagram (endpoints H.ring) (fun i : C.holes => D.toSpread (Subtype.val i))
      (⟨0, F.cusp⟩ : C.holes)
      (separated_stops (S := D.bottom C 0 (F.levels n₀)) (H := H) D.toSpread rfl aux F.cusp)
      (fun j => sample (u.design j) u.tour.t) u.tour.pos).OnCover r₀ z₀ σ)
    (hw : W.w = u.tour.R.w) :
    ∃ v : TowerStops σ r₀ z₀ D F n₀ aux, v.tour.R.P = W.P ∧ u.SameStops v := by
  obtain ⟨y₁, design₁, ⟨m₁, t₁, first₁, last₁, mono₁, δ₁, pos₁, R₁, start₁, fixed₁, sings₁, n₁,
    order₁⟩, X₁, lift₁, read₁, name₁, det₁, size₁, spread₁, cusp₁, origin₁, tip₁, sections₁⟩ := u
  obtain ⟨w₂, P₂, pres₂, end₂, int₂, edge₂, punc₂⟩ := W
  change w₂ = R₁.w at hw
  subst hw
  exact ⟨⟨y₁, design₁, ⟨m₁, t₁, first₁, last₁, mono₁, δ₁, pos₁, ⟨R₁.w, P₂, pres₂, end₂, int₂,
    edge₂, punc₂⟩, start₁, fixed₁, sings₁, n₁, order₁⟩, ⟨X₁.toSpread, X₁.sigma, X₁.centre,
    X₁.centre_eq, X₁.vertex, X₁.avoid⟩, lift₁, read₁, name₁, det₁, size₁, spread₁, cusp₁,
    origin₁, tip₁, sections₁⟩, rfl, rfl, HEq.rfl, rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    HEq.rfl⟩

/-- The single tour used at the composite seed is over the very
pullback of the translated graph. Neither the names nor the readings
of its ordered excursion table are chosen again. -/
theorem on_joint (ε : ℝ)
    (R : (u.tour.R.pinned.diagram (u.tour.R.pinnedBoxes ε)).OnCover r₀ z₀ σ)
    (fixed : ∀ j, R.w (.inl j) = u.tour.R.w j) :
    ∃ v : TowerStops σ r₀ z₀ D F n₀ aux, v.tour.R.P = R.P ∧ u.SameStops v := by
  obtain ⟨W, hP, hw⟩ := u.tour.R.restore ε R fixed
  obtain ⟨v, hv, h⟩ := u.change_cover W hw
  exact ⟨v, hv.trans hP, h⟩

end TowerStops
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
