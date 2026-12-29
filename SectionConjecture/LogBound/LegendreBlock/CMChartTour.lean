import SectionConjecture.LogBound.LegendreBlock.CMChartRequest
import SectionConjecture.LogBound.SeedEstimates.OrderedFeet

/-!
# Interpolate prescribed scalar designs on the descended CM chart

Trmark 163–220. On each original lift fix the mark over one and the
actual column paths there. One subdivision and one set of regular
functions give all the resulting songs. The paths, names and matrices
may vary across lifts. The word, positions and functions are common,
and remain unchanged when the arithmetic level is chosen.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Transport MarkedCharts
open TorusCharts SAV AV Vertical Polynomial

namespace SeedEstimates.ArchSlice.Wire.ReferenceFeet

/-- Read an interior letter of the traversal as a scalar visit.
A return to the ordinary starting point is distinct from the two
exterior visits to the cusp. -/
theorem word_coord {T : Type} [TopologicalSpace T] {P : MarkedLines T} {y : P.Y}
    {I : Type} [Fintype I] [DecidableEq I] {B : Bell P I}
    {m n : ℕ} (a : PathDesign B y) (o : ExcursionOrder (fun _ : I => m + 2) n)
    (f : Vertex I m → ℂ) (start : f origin = P.z y) (aux : f tip = P.aux (P.base y))
    (j : Fin (n + 1)) (nz : j ≠ 0) (last : j ≠ Fin.last n) :
    f (word o j) =
      ExcursionOrder.coord (c := routes a m) o (P.z y) (P.aux (P.base y)) (f ∘ Sum.inr) j := by
  rw [word, ite_eq_right (not_or.mpr ⟨nz, last⟩)]
  change _ = ExcursionOrder.read (d := fun _ : I => m + 2) (P.z y)
    (fun i k => Stop.read (f ∘ Sum.inr) (P.z y) (P.aux (P.base y))
      ((itinerary m i).stop k)) (o.atStep j)
  cases o.atStep j with
  | none => exact start
  | some e =>
    obtain ⟨i, t⟩ := e
    change f (label m i t.succ) =
      Stop.read (f ∘ Sum.inr) (P.z y) (P.aux (P.base y)) ((itinerary m i).stop t.succ)
    rw [read_label f i t.succ, start, aux]

end SeedEstimates.ArchSlice.Wire.ReferenceFeet

namespace TraceCharts.BlockModel.CMFibre

open SeedEstimates.ArchSlice.Wire SeedEstimates.ArchSlice.Wire.ReferenceFeet

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} [TopologicalSpace B.Fibre]
    {J J₁ J₂ : Type} {D : B.Paths J J₁ J₂}
    {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
    {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
    {T : Type} [CommRing T] [IsDomain T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
    {P : PuncturedLineData B.ring} {Q : PuncturedLineData T} {A : Type} {Y : A → T}
    {M : BlockModel C p q P Q Y} {cm : M.HasCMHoles} (W : M.CMFibre cm)
    {I : Type} [Fintype I] [DecidableEq I] (β : MarkedBlock W.lines I)
    (t : B.Fibre → W.lines.Y) (a : ∀ x, PathDesign β.gen (t x))

local notation "stops" => endpoints B.ring
local notation "puncture" => fun i : M.M.line.holes => M.M.D.toSpread (Subtype.val i)

/-- The vertices are lifted functions of the rational base of the
installed model. The tower and the choice of level are absent. -/
structure ScalarTour where
  base : ∀ x, W.lines.base (t x) = x
  start : ∀ x, W.lines.z (t x) = 1
  sep : ∀ x : B.Fibre, ∀ e q, e ≠ none ∨ q ≠ (⟨0, M.holes.cusp⟩ : M.M.line.holes) →
    x (stops e) ≠ x ((puncture) q)
  tour : SelectedTour (H := B) (stops) (puncture) (⟨0, M.holes.cusp⟩ : M.M.line.holes) sep σ s z
    (B := fun _ => β) (y := t) a
  lift : Vertex I tour.m → M.M.A.R
  incl : ∀ j, M.M.A.incl (lift j) = tour.R.w j
  zero : M.M.D.ψ (Polynomial.C (lift ReferenceFeet.cusp)) = 0
  ordinary : M.M.D.ψ (Polynomial.C (lift ReferenceFeet.origin)) = 1
  endpt : M.M.D.ψ (Polynomial.C (lift ReferenceFeet.tip)) = M.M.line.aux

variable {Γ : Type} [Group Γ] [Finite Γ]

/-- The bottom torsor is used only for the separated endpoint test.
No assumption of a uniform choice of names or determinant is needed. -/
theorem scalar_tour [Nonempty I] (F₀ : Torsor M.M.line.B Γ)
    (extra : M.KeepsStops) (hz : Algebra.adjoin k (Set.range z) = ⊤)
    (base : ∀ x, W.lines.base (t x) = x) (start : ∀ x, W.lines.z (t x) = 1) :
    Nonempty (W.ScalarTour β t a) := by
  let sep := separated_stops (S := M.M.D.bottom M.M.line 0 F₀) (H := B)
    M.M.D.toSpread rfl M.holes.aux M.holes.cusp
  obtain ⟨u, lift, reads⟩ :=
    chart_tour (H := B) σ (stops) (puncture) (⟨0, M.holes.cusp⟩ : M.M.line.holes) sep s z M.M.D (RingHom.id _)
      (T := fun _ => B.Fibre) (P := fun _ => W.lines) (B := fun _ => β) (y := t) a
      (fun h hh => extra h hh) hz
      (fun x => by rw [start, endpoints, map_one, map_one])
      (fun x => by rw [W.aux, endpoints, map_one, map_one])
  obtain ⟨first, second, third, -⟩ :=
    u.chart_stops id M.M.D (RingHom.id _) lift (fun x : B.Fibre => σ.comp x.toRingHom)
      (fun j => (reads j).1) rfl rfl rfl (fun _ => rfl)
  exact ⟨⟨base, start, sep, u, lift, fun j => (reads j).1,
    first, second, third.trans M.holes.aux.symm⟩⟩

variable {W β t a} (U₀ : W.ScalarTour β t a)

namespace ScalarTour

/-- The section used at every level on the moving chart. -/
def centre (j : Vertex I U₀.tour.m) : M.M.D.R := M.M.D.ψ (Polynomial.C (U₀.lift j))

theorem restrict (j : Vertex I U₀.tour.m) :
    M.M.D.toSpread (U₀.centre j) = U₀.tour.R.w j := by
  change M.M.D.toSpread (M.M.D.ψ (Polynomial.C (U₀.lift j))) = _
  rw [M.M.D.toSpread_ψ, Polynomial.eval_C, U₀.incl]

/-- Reuse exactly the same tour on any arithmetic level. In particular
the list of punctures here is the list of the CM cage itself. -/
def spread (F₀ : Torsor M.M.line.B Γ) :
    OverSpread (M.M.D.bottom M.M.line 0 F₀) (M.M.D.coords M.M.line 0 F₀) U₀.tour.R :=
  U₀.tour.onSpread M.fibre M.M.D.toSpread (M.M.D.sigma M.M.line 0 F₀)
    U₀.centre U₀.restrict U₀.zero
    (fun i hi => ⟨⟨i, hi⟩, rfl, fun eq => congrArg Subtype.val eq⟩)

theorem read (x : B.Fibre) (j : Vertex I U₀.tour.m) :
    M.cmPoint x (U₀.centre j) = σ (x (U₀.tour.R.w j)) :=
  congrArg (fun h => σ (x h)) (U₀.restrict j)

def values (x : B.Fibre) (j : Places I U₀.tour.m) : ℂ :=
  M.cmPoint x (U₀.centre (.inr j))

theorem sings (x : B.Fibre) :
    (routes (a x) U₀.tour.m).Sings (U₀.values x) (t x) := by
  have eq : U₀.values x = fun j => σ (x (U₀.tour.R.w (.inr j))) :=
    funext fun j => U₀.read x (.inr j)
  rw [eq]
  exact U₀.tour.sings x

/-- This is the interior equation used by the column reservation,
including the ordinary returns between consecutive excursions. -/
theorem middle (x : B.Fibre) (j : Fin (U₀.tour.n + 1)) (nz : j ≠ 0)
    (last : j ≠ Fin.last U₀.tour.n) :
    M.cmPoint x (U₀.centre (word U₀.tour.order j)) =
      ExcursionOrder.coord (c := routes (a x) U₀.tour.m) U₀.tour.order
        (W.lines.z (t x)) (W.lines.aux (W.lines.base (t x))) (U₀.values x) j := by
  refine word_coord (a x) U₀.tour.order (fun i => M.cmPoint x (U₀.centre i)) ?_ ?_ j nz last
  · rw [centre, U₀.ordinary, U₀.start]
    exact map_one (M.cmPoint x)
  · rw [centre, U₀.endpt, M.holes.aux, W.aux]
    exact map_one (M.cmPoint x)

/-- A determinant bound for every actual column matrix on this tour. -/
theorem bounded : ∃ N₀ : ℕ, ∀ x : B.Fibre, (routes (a x) U₀.tour.m).mat.det.natAbs ≤ N₀ := by
  let : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  obtain ⟨N₀, h⟩ := (Set.finite_range
    (fun x : B.Fibre => (routes (a x) U₀.tour.m).mat.det.natAbs)).bddAbove
  exact ⟨N₀, fun x => h (Set.mem_range_self x)⟩

end ScalarTour

end TraceCharts.BlockModel.CMFibre
end SectionConjecture.LogBound
end
