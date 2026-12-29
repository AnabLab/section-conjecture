import SectionConjecture.LogBound.LegendreBlock.CMChartTour
import SectionConjecture.LogBound.TraceCharts.RouteCentre
import SectionConjecture.LogBound.MarkedCharts.SeedFrames
import SectionConjecture.LogBound.MarkedCharts.TableLevel
import SectionConjecture.LogBound.TateSeeds.TateClearance

/-!
# The scalar route at an arbitrary lift and root order

Trmark 187–220. Use the algebraic centre supplied by the interpolated
cover. An increase in the common order changes neither the sheet
assignment nor the coordinates. In particular a repeated visit always
uses the same mark, including the two visits to the cusp.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace SectionConjecture.LogBound.TraceCharts.BlockModel.CMFibre.ScalarTour

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open OAI.AlgebraicGeometry.ZilberPink Transport MarkedCharts Matrix
open TorusCharts SAV AV Vertical Polynomial MovingGates
open SeedEstimates SeedEstimates.ArchSlice.Wire SeedEstimates.ArchSlice.Wire.ReferenceFeet
open scoped Classical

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
variable {W β t a} (U₀ : W.ScalarTour β t a)
    {Γ : Type} [Group Γ] [Finite Γ] (F₀ : Torsor M.M.line.B Γ)
    (χ : k →+* qbar) (x : B.Fibre)
    {b : ℕ} (F : Torsor M.M.line.B (GL I (ZMod (2 ^ b))))
    (red : PuiseuxBounds.Reduces 2 F F₀)
    (e : ℕ+) (he : Nat.card (GL I (ZMod (2 ^ b))) ∣ e.val)

local notation "X₀" => U₀.spread F₀
local notation "lift₀" => Equiv.symm (U₀.tour.R.P.fibreEquiv B.ring) x
local notation "positions" => word U₀.tour.order
local notation "shears" => fun _ => Equiv.refl Unit
local notation "base₀" => M.M.D.bottom M.M.line 0 F₀

/-- The marked chart is taken on the existing bottom of the tour. -/
def atLevel : MarkedChart (base₀) :=
  ((X₀).levelAt χ (lift₀) M.holes.cusp F red).withOrder e he

local notation "level₀" => U₀.atLevel F₀ χ x F red e he

/-- Restrict a lift along the original spread before putting any
marked level or excursion data on it. -/
private theorem restrict_lift (P₀ : B.chart.Pullback s) (y : B.Fibre)
    {R : Type} [CommRing R] (φ : R →+* B.ring) (τ : k →+* ℂ) :
    (τ.comp y.toRingHom).comp φ =
      (τ.comp ((P₀.fibreEquiv B.ring).symm y).toRingHom).comp
        ((P₀.fromSpread B.ring).comp φ) :=
  congrArg (fun z : B.Fibre => (τ.comp z.toRingHom).comp φ)
    ((P₀.fibreEquiv B.ring).apply_symm_apply y).symm

/-- Evaluation at the original lift, for any compatible embedding. -/
theorem atLevel_base {ν : qbar →+* ℂ} (hν : ν.comp χ = σ) :
    (M.cmPoint x).toRingHom = ν.comp (level₀).q := by
  exact (restrict_lift (B := B) (s := s) U₀.tour.R.P x M.M.D.toSpread σ).trans
    ((X₀).levelAt_comp χ (lift₀) M.holes.cusp F red hν).symm

/-- The larger order still fits the same traversal. -/
theorem atLevel_fit : ((X₀).route (positions) (shears)).Fit (level₀) := by
  obtain ⟨ν, hν⟩ := exists_embedding_comp k χ σ
  exact (X₀).route_fit (M := (level₀)) (σ.comp (lift₀).toRingHom) ν
    ((X₀).levelAt_comp χ (lift₀) M.holes.cusp F red hν) _ _

variable (g : Vertex I U₀.tour.m → GL I (ZMod (2 ^ b)))
    (ρ : GL I (ZMod (2 ^ b)) → Equiv.Perm Unit) (weight : ℕ)

/-- Read the chosen arithmetic sheets on the actual traversal. -/
def issued : CuspRoute Unit where
  S := base₀
  U := M.M.D.coords M.M.line 0 F₀
  M := level₀
  ρ := ρ
  r := (X₀).route (positions) (shears)
  fit := U₀.atLevel_fit F₀ χ x F red e he
  γ := (X₀).selected g (positions) (shears) (U₀.atLevel_fit F₀ χ x F red e he)
  C := weight

local notation "run₀" => U₀.issued F₀ χ x F red e he g ρ weight

/-- The full level is the installed one, including the original deck action. -/
def table : TableLevel (run₀).M M.cage F where
  base := RingEquiv.refl _
  line := RingHom.id _
  line_base _ := rfl
  coord := rfl
  read := RingEquiv.refl _
  on_line := rfl
  deck := MulEquiv.refl _
  push _ _ := rfl

local notation "table₀" => U₀.table F₀ χ x F red e he g ρ weight

theorem table_base {ν : qbar →+* ℂ} (hν : ν.comp χ = σ) :
    (M.cmPoint x).toRingHom.comp (table₀).base.toRingHom = ν.comp (run₀).M.q := by
  refine RingHom.ext fun f => ?_
  exact RingHom.congr_fun (U₀.atLevel_base F₀ χ x F red e he hν) f

theorem table_cusp : (table₀).base (run₀).S.c = 0 := rfl

theorem table_holes :
    (table₀).base '' ((run₀).S.C.holes : Set (run₀).S.A) = (M.cage.holes : Set M.hall.A) := by
  change id '' (M.cage.holes : Set M.hall.A) = _
  exact Set.image_id _

/-- The endpoint marks coincide before passing to the cusp-only series. -/
theorem issued_stops : (run₀).Stops := by
  have h := U₀.tour.traversal (X₀) M.fibre U₀.zero
    (show M.M.D.toSpread 0 = endpoints B.ring none from map_zero _)
    U₀.endpt M.holes.cusp
  exact ⟨U₀.tour.order.long, h.1, h.2.1, h.2.2.1,
    h.2.2.2.2.2 (level₀) g (U₀.atLevel_fit F₀ χ x F red e he)⟩

/-- All interior measurements come from the same excursion design,
including an ordinary return to the section at one. -/
theorem issued_middle {ν : qbar →+* ℂ} (hν : ν.comp χ = σ)
    (j : Fin ((run₀).r.n + 1)) (nz : j ≠ 0) (last : j ≠ Fin.last (run₀).r.n) :
    ν ((run₀).M.q ((run₀).r.centre j)) =
      ExcursionOrder.coord (c := routes (a x) U₀.tour.m) U₀.tour.order
        (W.lines.z (t x)) (W.lines.aux (W.lines.base (t x))) (U₀.values x) j := by
  exact (RingHom.congr_fun (U₀.atLevel_base F₀ χ x F red e he hν)
    (U₀.centre (word U₀.tour.order j))).symm.trans (U₀.middle x j nz last)

end SectionConjecture.LogBound.TraceCharts.BlockModel.CMFibre.ScalarTour
end
