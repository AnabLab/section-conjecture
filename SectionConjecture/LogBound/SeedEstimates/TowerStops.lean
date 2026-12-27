import SectionConjecture.LogBound.SeedEstimates.OrderedCover
import SectionConjecture.LogBound.SeedEstimates.NamedFrame
import SectionConjecture.LogBound.SeedEstimates.OrderedMarks

/-!
# Interpolation at every original lift of the chosen torsion point

Trmark 155–220. On each line of the ordered family the points at
the ordinary stops come from the actual zero section. Use the
same full frame for the named excursions and the bottom level.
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

local notation "stops" => endpoints H.ring
local notation "S₀" => D.bottom C 0 (F.levels n₀)
local notation "U₁" => D.coords C 0 (F.levels n₀)
local notation "puncture" => fun i : C.holes => D.toSpread (Subtype.val i)

set_option maxHeartbeats 400000 in
/-- The interpolated route, with the marks at all lifts and the
original fixed positions of the names and stops. -/
structure TowerStops (aux : C.aux = 1) where
  y : H.Fibre → P.Y
  design : ∀ j, PathDesign F.block.gen (y j)
  tour : SelectedTour (H := H) (stops) (puncture) (⟨0, F.cusp⟩ : C.holes)
    (separated_stops (S := S₀) (H := H) D.toSpread rfl aux F.cusp)
    σ r₀ z₀ (B := fun _ => F.block) (y := y) design
  X : OverSpread (S₀) (U₁) tour.R
  lift : Vertex I tour.m → A.R
  read : ∀ j, (π (P.base (y j))).toRingHom = (σ.comp j.toRingHom).comp D.toSpread
  name : ∀ j, (routes (design j) tour.m).name = F.name
  determinant : ∀ j, (routes (design j) tour.m).mat.det.natAbs = det
  size : ∀ j, (routes (design j) tour.m).mat.det.natAbs ≤ bound
  spread : X.toSpread = D.toSpread
  start : X.centre cusp = 0
  ordinary : X.centre origin = 1
  endpt : X.centre tip = C.aux
  sections : ∀ j, A.incl (lift j) = tour.R.w j ∧ X.centre j = D.ψ (Polynomial.C (lift j))

set_option maxHeartbeats 400000 in
/-- Each index is a lift, including the lifts unused by a later walk.
The name and determinant are those chosen before the spread. -/
theorem tower_stops (present : Nonempty H.Fibre)
    (chart : f = H.spreadChart) (aux : C.aux = 1) (onto : Function.Surjective π)
    (extra : ∀ h ∈ (chart_request (H := H) σ (stops)).choose, h ∈ Set.range A.incl)
    (hz : Algebra.adjoin k (Set.range z₀) = ⊤) :
    Nonempty (TowerStops σ r₀ z₀ D F n₀ aux) := by
  have coeff (x : H.Fibre) (i : k) : σ.comp x.toRingHom (f (MvPolynomial.C i)) = σ i := by
    rw [chart]
    exact fibre_point_spreadChart x i
  obtain ⟨y, left, right, read⟩ := ordered_marks D σ z hσ place id
    (fun x : H.Fibre => σ.comp x.toRingHom) aux onto coeff
      (by intro x y h; obtain rfl := Function.injective_id h; rfl)
  obtain ⟨a, u, X, lift, names, hd, hb, hs, h₀, ho, ht, result⟩ :=
    ordered_cover (H := H) σ r₀ z₀ D C aux F.cusp (F.levels n₀) F.block F.name
      present F.design extra hz y left right
  exact ⟨⟨y, a, u, X, lift, read, names, hd, hb, hs, h₀, ho, ht, result⟩⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
