import SectionConjecture.LogBound.SeedEstimates.SpreadStops
import SectionConjecture.LogBound.SeedEstimates.PlacedFeet

/-!
# The ordered bottom over the interpolated cover

Trmark 155–220. Take the spread after ordering the punctures.
The finite request for descent is made before choosing the column
paths. The route vertices are regular functions on that chart, and
the hole tests are taken from its actual punctured line.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open Vertical AV TorusCharts PeriodBounds HodgeBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Transport MarkedCharts TraceCharts
open scoped Polynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {U₀ : Universal G g} {U : ScalarOpen U₀.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} (σ : k →+* ℂ)
    {O : OriginChart G} (r₀ : U₀.family.Normalized O) {ι : Type} (z₀ : ι → O.R)
    {R : Type} [CommRing R] {d : ℕ}
    {f : MvPolynomial (Fin d) k →+* H.ring} {A : RationalChart f}
    {p : H.ring[X] →+* R} {q : R →+* H.ring} (D : MovingChart A p q)
    (C : PuncturedLineData D.R) (aux : C.aux = 1) (hc : 0 ∈ C.holes)
    {G₀ : Type} [Group G₀] [Finite G₀] (F₀ : Torsor C.B G₀)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    (B : MarkedBlock P I) (name : I → B.gen.Name)

local notation "stops" => endpoints H.ring
local notation "S₀" => D.bottom C 0 F₀
local notation "U₁" => D.coords C 0 F₀
local notation "puncture" => fun i : C.holes => D.toSpread (Subtype.val i)
local notation "sep₀" => separated_stops (S := S₀) (H := H) D.toSpread rfl aux hc

set_option maxHeartbeats 400000 in
/-- The chart is on the given spread. Its zero section is the same
map used in the arithmetic sheet cover. -/
theorem ordered_cover {det bound : ℕ}
    (present : Nonempty H.Fibre)
    (design : ∀ y : P.Y, ∃ a : PathDesign B.gen y,
      a.name = name ∧ a.mat.det.natAbs = det ∧ a.mat.det.natAbs ≤ bound)
    (extra : ∀ h ∈ (chart_request (H := H) σ (stops)).choose, h ∈ Set.range A.incl)
    (hz : Algebra.adjoin k (Set.range z₀) = ⊤)
    (y : H.Fibre → P.Y) (start : ∀ j, P.z (y j) = 1)
    (endpt : ∀ j, P.aux (P.base (y j)) = 1) :
    ∃ (a : ∀ j, PathDesign B.gen (y j))
      (u : SelectedTour (H := H) (stops) (puncture) (⟨0, hc⟩ : C.holes) (sep₀)
        σ r₀ z₀ (B := fun _ => B) (y := y) a)
      (X : OverSpread (S₀) (U₁) u.R) (lift : Vertex I u.m → A.R),
      (∀ j, (routes (a j) u.m).name = name) ∧
      (∀ j, (routes (a j) u.m).mat.det.natAbs = det) ∧
      (∀ j, (routes (a j) u.m).mat.det.natAbs ≤ bound) ∧
      X.toSpread = D.toSpread ∧ X.centre cusp = 0 ∧ X.centre origin = 1 ∧
      X.centre tip = C.aux ∧
      ∀ j, A.incl (lift j) = u.R.w j ∧ X.centre j = D.ψ (Polynomial.C (lift j)) := by
  obtain ⟨a, u, lift, names, determinants, cap, reads⟩ :=
    named_tour (H := H) σ (stops) (puncture) (⟨0, hc⟩ : C.holes) (sep₀)
      r₀ z₀ D (RingHom.id _) B name design extra hz y
      (fun j => by rw [start, endpoints, map_one, map_one])
      (fun j => by rw [endpt, endpoints, map_one, map_one])
  obtain ⟨first, second, third, _⟩ :=
    u.chart_stops id D (RingHom.id _) lift (fun x : H.Fibre => σ.comp x.toRingHom)
      (fun j => (reads j).1) rfl rfl rfl (fun _ => rfl)
  let X := u.onSpread (S := S₀) (W := U₁) present D.toSpread (D.sigma C 0 F₀)
    (fun v => D.ψ (Polynomial.C (lift v))) (fun v => (reads v).2) first
    (fun i hi => ⟨⟨i, hi⟩, rfl, fun eq => congrArg Subtype.val eq⟩)
  exact ⟨a, u, X, lift, names, determinants, cap, rfl, first, second,
    third.trans aux.symm, fun j => ⟨(reads j).1, rfl⟩⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
