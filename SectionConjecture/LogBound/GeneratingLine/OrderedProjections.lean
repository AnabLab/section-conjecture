import SectionConjecture.LogBound.GeneratingLine.LiftedFibre
import SectionConjecture.LogBound.GeneratingLine.Projections
import SectionConjecture.LogBound.GeneratingLine.GroundLift
import SectionConjecture.LogBound.GeneratingLine.KeepOpen

/-!
# A generating line with the two morphisms over its moving model

Trmark 164–209. The cover orders the divisor of the generating line.
Its chosen zero fibre and the input functions determine the point of
the moving chart. On that chart both morphisms use the line that
approximates the prescribed family of loops.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open MarkedCharts Polynomial
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

theorem Ordering.incl_etale {R : Type} [CommRing R] {π : R →+* ℂ} {d : R[X]}
    (o : Ordering π d) : o.incl.Etale :=
  RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway o.d))
    (RingHom.etale_algebraMap.mpr o.etale)

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J ι : Type} [Fintype ι]
    {F₀ F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₀] (B : BoundaryPair F₀ ι)
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)
    (w : J → E)

local notation "I" => Option ι ⊕ Option ι
local notation "left" => (Sum.inl (none : Option ι) : I)
local notation "right" => (Sum.inr (none : Option ι) : I)

variable {c v : Option ι ⊕ Option ι → F} (b : Option ι ⊕ Option ι → R)

set_option maxHeartbeats 400000 in
/-- The parameter and projections descend together. Keep the two
finite sets of extra functions requested on the base and the family. -/
structure OrderedPair
    (s : Set E) (t : Set R) (P : Formula c v) where
  U : Type
  [ring : CommRing U]
  [dom : IsDomain U]
  incl : R →+* U
  point : U →+* ℂ
  chart : incl.Etale
  lies : point.comp incl = z.comp q
  divisor : U[X]
  order : Ordering point divisor
  base : LiftedBase f p q z (order.incl.comp incl) order.point
  M : LineModel (base.base.comp f) base.param base.zero
    (order.line.map base.incl) 0 (base.base ∘ w)
  u : I → M.D.R
  lifts (i) : M.D.incl (u i) = base.incl (order.incl (incl (b i)))
  first : u left = 0
  second : u right = 0
  cusp : M.cusp = 0
  zero : M.line.cusp
  large : M.line.large
  aux : M.line.aux = 1
  extra (a) : a ∈ s → base.base a ∈ Set.range M.A.incl
  moving (a) : a ∈ t → base.incl (order.incl (incl a)) ∈ Set.range M.D.incl
  field : F ≤ (M.D.orderedHall σ base.point (base.point_coeff σ hz)).E
  legs : Projections B (H := M.D.orderedHall σ base.point (base.point_coeff σ hz))
    M.line P u field

attribute [instance] OrderedPair.ring OrderedPair.dom

variable {s : Set E} {t : Set R} {P : Formula c v}

namespace OrderedPair

variable {B σ hz w b}
    (d : OrderedPair (p := p) (q := q) B σ hz w b s t P)

/-- Use the lifted point itself as the anchor of the horizontal chart. -/
abbrev hall : Hall :=
  d.M.D.orderedHall σ d.base.point (d.base.point_coeff σ hz)

/-- Its horizontal coordinates are the original ones on the zero fibre.
This is the point whose parameters must lie in the compact set of the
loop comparison. -/
theorem anchor : d.hall.a ∘ d.u = z ∘ q ∘ b := by
  funext i
  have eq := d.base.anchor σ hz d.M (d.u i) _ (d.lifts i)
  exact eq.trans ((RingHom.congr_fun d.order.lies (d.incl (b i))).trans
    (RingHom.congr_fun d.lies (b i)))

end OrderedPair

variable [FiniteDimensional ℚ F] [Finite J] [Algebra.IsAlgebraic ℚ k] [IsDomain R]

omit [FiniteDimensional ℚ F] [IsDomain R] in
set_option maxHeartbeats 400000 in
/-- Descend a given ordering on an open where the horizontal point lies
on both faces. The same lifts are used in the two morphisms. -/
theorem ordered_pair (h : F₀ ≤ F) (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (bl : b left = 0) (br : b right = 0)
    (diag : ∀ i, c (.inr i) = c (.inl i))
    (s : Set E) (hs : s.Finite) (t : Set R) (ht : t.Finite)
    (a : F →+* k) (F' : IntermediateField ℚ k) [FiniteDimensional ℚ F']
    (ha : ∀ x, σ (a x) = x) (mem : ∀ x, a x ∈ F')
    {U : Type} [CommRing U] [IsDomain U] (i : R →+* U) (π : U →+* ℂ)
    (hi : i.Etale) (hπ : π.comp i = z.comp q)
    (unit : IsUnit (i (parameters p f a b (boundaryProduct B h))))
    {d : U[X]} (o : Ordering π d) (P : Formula c v)
    (eq : ∀ (t : o.T →+* ℂ) (x : I → ℂ),
      (t.comp o.incl).comp (i.comp (parameters p f a b)) = (MvPolynomial.aeval x).toRingHom →
      ∀ w : ℂ, (∀ h ∈ o.line.holes, w ≠ t h) ↔
        w ≠ 0 ∧ aeval w P.D ≠ 0 ∧
          chartOpen left right (boundaryProduct B h) (P.atPoint (Formula.onFace left right x) w)) :
    Nonempty (OrderedPair (p := p) (q := q) B σ hz w b s t P) := by
  have he := RingHom.Etale.stableUnderComposition _ _ hi o.incl_etale
  have keep : o.point.comp (o.incl.comp i) = z.comp q := by
    rw [← RingHom.comp_assoc, show o.point.comp o.incl = π from o.lies, hπ]
  obtain ⟨L⟩ := lift_moving hf hp hq he keep
  obtain ⟨M, u, field, hu, hc, hc', hl, ha', -, hs', ht'⟩ :=
    L.descend F' o.line o.cusp o.large o.aux w b s hs t ht
  have le := M.D.orderedHall_contains σ L.point (L.point_coeff σ hz) F a ha
    (fun x => field (mem x))
  have h₁ : u left = 0 := by
    apply M.D.inj
    rw [hu, bl, map_zero, map_zero, map_zero]
  have h₂ : u right = 0 := by
    apply M.D.inj
    rw [hu, br, map_zero, map_zero, map_zero]
  have fibre := L.fibre σ hz M a ha b u hu left right h₁ h₂ (boundaryProduct B h) P eq
  have base := L.horizontal σ hz M a ha b u hu (boundaryProduct B h) (unit.map o.incl)
  obtain ⟨legs⟩ := projections B h (H := M.D.orderedHall σ L.point (L.point_coeff σ hz))
    M.line P u le ha' h₁ h₂ base diag fibre
  exact ⟨⟨U, i, π, hi, hπ, _, o, L, M, u, hu, h₁, h₂,
    hc, hc', hl, ha', hs', ht', le, legs⟩⟩

set_option maxHeartbeats 400000 in
/-- Choose a single line and chart before specializing the horizontal
coordinates. No connectedness assumption on the ordering cover is needed. -/
theorem ordered_projections (h : F₀ ≤ F)
    (dense : DenseRange (algebraMap F ℂ))
    (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (bl : b left = 0) (br : b right = 0) (vl : v left = 1) (vr : v right = 1)
    (face : MvPolynomial.aeval (z ∘ q ∘ b) (boundaryProduct B h) ≠ 0)
    (diag : ∀ i, c (.inr i) = c (.inl i))
    (aux : (algebraMap F ℂ ∘ c) ∘ Sum.inl ∈ B.open.good ∧
      (algebraMap F ℂ ∘ c) ∘ Sum.inr ∈ B.open.good)
    (K : Set (I → ℂ)) (hK : IsCompact K) {Λ : Type} [Finite Λ]
    (γ : Λ → Path (algebraMap F ℂ ∘ c) (algebraMap F ℂ ∘ c)) (δ : ℝ) (hδ : 0 < δ)
    (s : Set E) (hs : s.Finite) (t : Set R) (ht : t.Finite) :
    ∃ P : Formula c v, Shadows P K γ δ ∧ Nonempty (OrderedPair (p := p) (q := q) B σ hz w b s t P) := by
  obtain ⟨a, F', hF', ha, mem⟩ := exists_ground_lift σ F
  have xl : (z ∘ q ∘ b) left = 0 := by simp [bl]
  have xr : (z ∘ q ∘ b) right = 0 := by simp [br]
  let m := parameters p f a b
  have hm := parameters_zero σ hz a ha hq b
  have hface : (z.comp q) (m (boundaryProduct B h)) ≠ 0 :=
    (RingHom.congr_fun hm _).trans_ne face
  obtain ⟨U, _, _, i, π, hi, hπ, unit⟩ := keep_open (z.comp q) _ hface
  have hmi : π.comp (i.comp m) = (MvPolynomial.aeval (z ∘ q ∘ b)).toRingHom := by
    rw [← RingHom.comp_assoc, hπ]
    exact hm
  obtain ⟨P, d, e, o, shadow, -, -, -, -, -, eq⟩ := ordered_formula dense c v K hK
    (z ∘ q ∘ b) left right (by simp) xl xr vl vr (boundaryProduct B h) face
    ((paired_open B h _).mpr aux) γ δ hδ (i.comp m) π hmi
  exact ⟨P, shadow, ordered_pair B σ hz w b h hf hp hq bl br diag s hs t ht a F' ha mem
    i π hi hπ unit o P eq⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
