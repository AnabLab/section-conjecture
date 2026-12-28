import SectionConjecture.LogBound.MarkedCharts.ChartReturn
import SectionConjecture.LogBound.TraceCharts.EtaleLift
import SectionConjecture.LogBound.GeneratingLine.TargetPair

/-!
# Both arms on a common motion in the original spread

For #2098 and #3672, doubt 1. The ordering of a detector can vary
with the detector. The point of the original spread is common to all
of them. At the endpoint keep the mark used by the input diagram.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Availability Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Polynomial
open scoped Classical
open Metric

section
variable {k E R U : Type} [Field k] [CommRing E] [CommRing R] [CommRing U] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {j : R →+* U} {y : U →+* ℂ}

/-- An independently specified motion in the original spread can be checked
on the original coordinates. It must start at the same point over the same
field. There is no requirement that the endpoint be an algebraic conjugate. -/
theorem LiftedBase.continued (d : LiftedBase f p q z j y)
    {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (hf : f.Etale)
    (x : T → d.B →+* ℂ) (u : T → E →+* ℂ) (t₀ : T)
    (hx : x t₀ = d.point) (hu : u t₀ = z)
    (cx : ∀ a, Continuous fun t => x t a) (cu : ∀ a, Continuous fun t => u t a)
    (field : ∀ t a, x t (d.base (f (MvPolynomial.C a))) = u t (f (MvPolynomial.C a)))
    (coord : ∀ t i, x t (d.base (f (MvPolynomial.X i))) = u t (f (MvPolynomial.X i))) :
    ∀ t, (x t).comp d.base = u t := by
  let : Algebra (MvPolynomial (Fin g) k) E := f.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin g) k) E := RingHom.etale_algebraMap.mp hf
  have same (t : T) : ((x t).comp d.base).comp f = (u t).comp f :=
    MvPolynomial.ringHom_ext (field t) (coord t)
  have start : (x t₀).comp d.base = u t₀ := by rw [hx, hu, d.lies]
  have eq := TraceCharts.EtaleLift.eqOn_of_isPreconnected
    (P := MvPolynomial (Fin g) k) (v := fun t => (x t).comp d.base) (v' := u)
    isPreconnected_univ (fun a => (cx (d.base a)).continuousOn)
    (fun a => (cu a).continuousOn) (fun t _ a => RingHom.congr_fun (same t) a)
    (Set.mem_univ t₀) start
  exact fun t => eq (Set.mem_univ t)

end

namespace OrderedPair

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J ι : Type} [Fintype ι]
    {F₀ F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₀] {B : BoundaryPair F₀ ι}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c v : Option ι ⊕ Option ι → F} {b : Option ι ⊕ Option ι → R}
    {s : Set E} {t : Set R} {P : Formula c v}
    (d : OrderedPair (p := p) (q := q) B σ hz w b s t P)

/-- An independently specified motion in the original spread can be checked
on the original coordinates. It must start at the same point over the same
field. There is no requirement that the endpoint be an algebraic conjugate. -/
theorem continued_base {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (hf : f.Etale)
    (x : T → d.base.B →+* ℂ) (u : T → E →+* ℂ) (t₀ : T)
    (hx : x t₀ = d.base.point) (hu : u t₀ = z)
    (cx : ∀ a, Continuous fun t => x t a) (cu : ∀ a, Continuous fun t => u t a)
    (field : ∀ t a, x t (d.base.base (f (MvPolynomial.C a))) = u t (f (MvPolynomial.C a)))
    (coord : ∀ t i, x t (d.base.base (f (MvPolynomial.X i))) = u t (f (MvPolynomial.X i))) :
    ∀ t, (x t).comp d.base.base = u t := by
  exact d.base.continued hf x u t₀ hx hu cx cu field coord

end OrderedPair

variable [Tangent.Current] {H : Hall} {E R : Type} [CommRing E] [CommRing R] {n : Type}
    [DecidableEq n] [Fintype n] {Y : Availability.HodgeEstimate n}
    (h : Pass H Y.hall) (i : H.A →+* E) (a : Y.ι) (c : H.A)
    (p : E[X] →+* R)
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {q : R →+* E} {z : E →+* ℂ}
    {J : Type} {L : IntermediateField ℚ ℂ}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {e v : Option Y.ι ⊕ Option Y.ι → L}
    {s : Set E} {t : Set R} {Q : Formula e v}
    (d : OrderedPair (p := p) (q := q) Y.B σ hz w (detectorPair h i a c p) s t Q)

/-- Read both arms in the mark of the supplied diagram, on the ordered
window chosen before the motion. The directions themselves can be
evaluated after the endpoint and the return are known. -/
theorem motion_arms (incl : detectorCoeffs h i c ⊆ s) (hf : f.Etale)
    (χ : (Fin g → ℂ) → d.M.A.R →+* ℂ) {ε : ℝ}
    (anchor : χ 0 = d.base.point.comp d.M.A.incl)
    (cont : ∀ b, ContinuousOn (fun t => χ t b) (closedBall 0 ε))
    (coords : ∀ t ∈ closedBall 0 ε, ∀ j,
      χ t (d.M.A.chart (MvPolynomial.X j)) = z (f (MvPolynomial.X j)) + t j)
    {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (u : T → E →+* ℂ)
    (t₀ : T) (ref : u t₀ = z) (cu : ∀ b, Continuous fun t => u t b)
    (scalars : ∀ t a, u t (f (MvPolynomial.C a)) = σ a)
    (δ : T → Fin g → ℂ) (small : ∀ t, δ t ∈ closedBall 0 ε)
    (move : ∀ t j, u t (f (MvPolynomial.X j)) = z (f (MvPolynomial.X j)) + δ t j)
    (t : T) (y : H.Mark) (read : H.eval y = (u t).comp i)
    (l r : Y.ι → ℂ) (left : l = Pi.single a (H.eval y c)) (right : r = 0) :
    ReadsArms (F := Y.flower) (Y.b.arc (h.lift y) l) (Y.b.arc (h.lift y) r) d.u (χ (δ t)) := by
  have zero : δ t₀ = 0 := by
    funext j
    simpa [ref] using (move t₀ j).symm
  have cd : Continuous δ := continuous_pi fun j => by
    have eq : (fun t => δ t j) = fun t =>
        u t (f (MvPolynomial.X j)) - z (f (MvPolynomial.X j)) := by
      funext t
      rw [move, add_sub_cancel_left]
    rw [eq]
    exact (cu _).sub continuous_const
  have cq (b) : Continuous fun t => χ (δ t) b :=
    (cont b).comp_continuous cd small
  have start : d.base.point.comp d.M.A.incl = χ (δ t₀) := by rw [zero, anchor]
  obtain ⟨x, initial, eval, field, cx, _⟩ := d.M.A.extend_family
    (fun t => χ (δ t)) cq t₀ d.base.point start
  have coord (t : T) (j : Fin g) :
      x t (d.base.base (f (MvPolynomial.X j))) = u t (f (MvPolynomial.X j)) := by
    have e := RingHom.congr_fun (eval t) (d.M.A.chart (MvPolynomial.X j))
    rw [RingHom.comp_apply, d.M.A.coord, RingHom.comp_apply] at e
    exact e.trans ((coords _ (small t) j).trans (move t j).symm)
  have same := d.continued_base hf x u t₀ initial ref cx cu
    (fun t b => (field t b).trans ((RingHom.congr_fun d.base.lies _).trans
      ((hz b).trans (scalars t b).symm))) coord
  refine target_arms h i a c p d y l r incl (x t) _ (eval t) ?_ left right
  rw [read, ← same t, RingHom.comp_assoc]

/-- A single displacement, with only membership in each of the two disks.
Restrict the common motion to their intersection. Different detectors need
no agreement on orderings or on the sizes of the ordered chart disks. -/
theorem arms_on_ball (incl : detectorCoeffs h i c ⊆ s) (hf : f.Etale)
    (χ : (Fin g → ℂ) → d.M.A.R →+* ℂ) {ε : ℝ}
    (anchor : χ 0 = d.base.point.comp d.M.A.incl)
    (cont : ∀ b, ContinuousOn (fun t => χ t b) (closedBall 0 ε))
    (coords : ∀ t ∈ closedBall 0 ε, ∀ j,
      χ t (d.M.A.chart (MvPolynomial.X j)) = z (f (MvPolynomial.X j)) + t j)
    (u : (Fin g → ℂ) → E →+* ℂ) {η : ℝ}
    (ref : u 0 = z) (scalars : ∀ t a, u t (f (MvPolynomial.C a)) = σ a)
    (move : ∀ t ∈ closedBall 0 η, ∀ j, u t (f (MvPolynomial.X j)) = z (f (MvPolynomial.X j)) + t j)
    (cu : ∀ b, ContinuousOn (fun t => u t b) (closedBall 0 η))
    (v₀ : Fin g → ℂ) (hχ : v₀ ∈ closedBall 0 ε) (hu : v₀ ∈ closedBall 0 η)
    (y : H.Mark) (read : H.eval y = (u v₀).comp i)
    (l r : Y.ι → ℂ) (left : l = Pi.single a (H.eval y c)) (right : r = 0) :
    ReadsArms (F := Y.flower) (Y.b.arc (h.lift y) l) (Y.b.arc (h.lift y) r) d.u (χ v₀) := by
  let S := closedBall (0 : Fin g → ℂ) (min ε η)
  have hS : v₀ ∈ S := mem_closedBall.mpr (le_min (mem_closedBall.mp hχ) (mem_closedBall.mp hu))
  have start : (0 : Fin g → ℂ) ∈ S :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hS))
  have sub : S ⊆ closedBall 0 η := closedBall_subset_closedBall (min_le_right ..)
  let : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall _ _).isPreconnected
  exact motion_arms h i a c p d incl hf χ anchor cont coords (fun t : S => u t.val)
    ⟨0, start⟩ ref (fun b => continuousOn_iff_continuous_domRestrict.mp ((cu b).mono sub))
    (fun t => scalars t.val) Subtype.val
    (fun t => closedBall_subset_closedBall (min_le_left ..) t.property)
    (fun t => move _ (sub t.property)) ⟨v₀, hS⟩ y read l r left right

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
