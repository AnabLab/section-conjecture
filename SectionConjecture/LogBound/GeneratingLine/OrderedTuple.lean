import SectionConjecture.LogBound.GeneratingLine.OrderedProjections
import SectionConjecture.LogBound.GeneratingLine.TupleProjections

/-!
# A common ordered model for all occurrences of a tensor

Trmark 155–174. Descend the ordered family at the prescribed point and
retain the original coordinates on the horizontal chart. Each occurrence
has its own restriction to the zero section and its own auxiliary centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open MarkedCharts Polynomial RootedSweep
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ} (O : VariationTuple)
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)
    (w : J → E)


variable {c v : TupleIndex O → F} (b : TupleIndex O → R)

set_option maxHeartbeats 400000 in
/-- The parameter and projections descend together. Keep the two
finite sets of extra functions requested on the base and the family. -/
structure OrderedTuple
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
  u : TupleIndex O → M.D.R
  lifts (i) : M.D.incl (u i) = base.incl (order.incl (incl (b i)))
  zero_axis (j : O.J) : u ⟨j, none⟩ = 0
  cusp : M.cusp = 0
  zero : M.line.cusp
  large : M.line.large
  aux : M.line.aux = 1
  extra (a) : a ∈ s → base.base a ∈ Set.range M.A.incl
  moving (a) : a ∈ t → base.incl (order.incl (incl a)) ∈ Set.range M.D.incl
  field : F ≤ (M.D.orderedHall σ base.point (base.point_coeff σ hz)).E
  legs : TupleProjections O (H := M.D.orderedHall σ base.point (base.point_coeff σ hz))
    M.line P u field

attribute [instance] OrderedTuple.ring OrderedTuple.dom

variable {s : Set E} {t : Set R} {P : Formula c v}

namespace OrderedTuple

variable {O σ hz w b}
    (d : OrderedTuple (p := p) (q := q) O σ hz w b s t P)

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

end OrderedTuple

/-- The ordered neighbourhood and its initial lift, fixed before
requesting functions on a further étale base. -/
structure TupleOrigin (f : MvPolynomial (Fin g) k →+* E)
    (p : E[X] →+* R) (q : R →+* E) (z : E →+* ℂ) where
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

attribute [instance] TupleOrigin.ring TupleOrigin.dom

/-- The replacement must use the same ordered neighbourhood and point. -/
abbrev TupleOrigin.Lift (e : TupleOrigin f p q z) :=
  LiftedBase f p q z (e.order.incl.comp e.incl) e.order.point

/-- A model on the supplied base. Requests from both horizontal
rings are included in this one descent. -/
structure TupleAt (s : Set E) (t : Set R) (P : Formula c v)
    (e : TupleOrigin f p q z) (L : e.Lift) (extra₀ : Set L.B) where
  M : LineModel (L.base.comp f) L.param L.zero
    (e.order.line.map L.incl) 0 (L.base ∘ w)
  u : TupleIndex O → M.D.R
  lifts (i) : M.D.incl (u i) = L.incl (e.order.incl (e.incl (b i)))
  zero_axis (j : O.J) : u ⟨j, none⟩ = 0
  cusp : M.cusp = 0
  zero : M.line.cusp
  large : M.line.large
  aux : M.line.aux = 1
  extra (a) : a ∈ s → L.base a ∈ Set.range M.A.incl
  moving (a) : a ∈ t → L.incl (e.order.incl (e.incl a)) ∈ Set.range M.D.incl
  field : F ≤ (M.D.orderedHall σ L.point (L.point_coeff σ hz)).E
  legs : TupleProjections O (H := M.D.orderedHall σ L.point (L.point_coeff σ hz))
    M.line P u field
  kept (x) : x ∈ extra₀ → x ∈ Set.range M.A.incl

variable {O σ hz w b} in
/-- Forget the extra requests. The underlying lifted base is still
definitionally the one at which descent was requested. -/
def TupleAt.tuple {e : TupleOrigin f p q z} {L : e.Lift} {extra₀ : Set L.B}
    (a : TupleAt O σ hz w b s t P e L extra₀) :
    OrderedTuple (p := p) (q := q) O σ hz w b s t P :=
  ⟨e.U, e.incl, e.point, e.chart, e.lies, e.divisor, e.order, L, a.M, a.u, a.lifts, a.zero_axis,
    a.cusp, a.zero, a.large, a.aux, a.extra, a.moving, a.field, a.legs⟩

section Early

variable [Algebra.IsAlgebraic ℚ k]

set_option maxHeartbeats 400000 in
/-- Choose the first horizontal lift. Descent then works over any
replacement lift of this same ordering, with extra base requests. -/
theorem ordered_tuple_early (h : ∀ j, (O.t j).E ≤ F) (hf : f.Etale) (hp : p.Etale)
    (hq : q.comp p = evalRingHom 0)
    (zero : ∀ j, b ⟨j, none⟩ = 0)
    (a : F →+* k) (F' : IntermediateField ℚ k) [FiniteDimensional ℚ F']
    (ha : ∀ x, σ (a x) = x) (mem : ∀ x, a x ∈ F')
    {U : Type} [CommRing U] [IsDomain U] (i : R →+* U) (π : U →+* ℂ)
    (hi : i.Etale) (hπ : π.comp i = z.comp q)
    (unit : IsUnit (i (parameters p f a b (tupleProduct O h))))
    {d : U[X]} (o : Ordering π d) (P : Formula c v)
    (eq : ∀ (t : o.T →+* ℂ) (x : TupleIndex O → ℂ),
      (t.comp o.incl).comp (i.comp (parameters p f a b)) = (MvPolynomial.aeval x).toRingHom →
      (∀ j, x ⟨j, none⟩ = 0) → ∀ w : ℂ, (∀ h ∈ o.line.holes, w ≠ t h) ↔
        w ≠ 0 ∧ aeval w P.D ≠ 0 ∧
          tupleOpen O h (P.atPoint x w)) :
    ∃ e : TupleOrigin f p q z, ∀ (L : e.Lift) {J : Type} [Finite J] (w : J → E)
      (s : Set E), s.Finite → ∀ (t : Set R), t.Finite → ∀ (extra : Set L.B), extra.Finite →
        Nonempty (TupleAt O σ hz w b s t P e L extra) := by
  have he := RingHom.Etale.stableUnderComposition _ _ hi o.incl_etale
  have keep : o.point.comp (o.incl.comp i) = z.comp q := by
    rw [← RingHom.comp_assoc, show o.point.comp o.incl = π from o.lies, hπ]
  obtain ⟨L₀⟩ := lift_moving hf hp hq he keep
  let e : TupleOrigin f p q z := ⟨U, i, π, hi, hπ, _, o, L₀⟩
  refine ⟨e, ?_⟩
  intro L J _ w s hs t ht extra hextra
  obtain ⟨M, u, field, hu, hc, hc', hl, ha', -, hs', ht'⟩ :=
    L.descend_on F' o.line o.cusp o.large o.aux w b (L.base '' s ∪ extra)
      ((hs.image _).union hextra) t ht
  have le := M.D.orderedHall_contains σ L.point (L.point_coeff σ hz) F a ha
    (fun x => field (mem x))
  have axis (j : O.J) : u ⟨j, none⟩ = 0 := by
    apply M.D.inj
    rw [hu, zero, map_zero, map_zero, map_zero]
  have fibre (s₁ : (M.D.orderedHall σ L.point (L.point_coeff σ hz)).Pt) (w₁ : ℂ) :
      (∀ d ∈ M.line.holes, w₁ ≠ s₁ d) ↔
        w₁ ≠ 0 ∧ aeval w₁ P.D ≠ 0 ∧ tupleOpen O h (P.atPoint (s₁ ∘ u) w₁) := by
    obtain ⟨t₁, hc₁, hv₁, he₁⟩ := L.read_point σ hz M b u hu s₁
    rw [he₁]
    have ht₁ : (t₁.comp (o.incl.comp i)).comp (parameters p f a b) =
        (MvPolynomial.aeval (s₁ ∘ u)).toRingHom :=
      parameters_read σ a ha b _ hc₁ _ hv₁
    exact eq t₁ _ ht₁
      (fun j => (congrArg s₁ (axis j)).trans (map_zero s₁.toRingHom)) w₁
  have base := L.horizontal σ hz M a ha b u hu (tupleProduct O h) (unit.map o.incl)
  obtain ⟨legs⟩ := tuple_projections O (H := M.D.orderedHall σ L.point (L.point_coeff σ hz))
    M.line P u h le axis base fibre
  exact ⟨⟨M, u, hu, axis, hc, hc', hl, ha',
    fun x hx => hs' _ (Or.inl ⟨x, hx, rfl⟩), ht', le, legs,
    fun x hx => hs' x (Or.inr hx)⟩⟩

end Early

variable [FiniteDimensional ℚ F] [Finite J] [Algebra.IsAlgebraic ℚ k] [IsDomain R]

omit [FiniteDimensional ℚ F] [IsDomain R] in
set_option maxHeartbeats 400000 in
/-- Descend a given ordering on an open where the horizontal point lies
on every face. The same lifts are used in all the morphisms. -/
theorem ordered_tuple (h : ∀ j, (O.t j).E ≤ F) (hf : f.Etale) (hp : p.Etale)
    (hq : q.comp p = evalRingHom 0)
    (zero : ∀ j, b ⟨j, none⟩ = 0)
    (s : Set E) (hs : s.Finite) (t : Set R) (ht : t.Finite)
    (a : F →+* k) (F' : IntermediateField ℚ k) [FiniteDimensional ℚ F']
    (ha : ∀ x, σ (a x) = x) (mem : ∀ x, a x ∈ F')
    {U : Type} [CommRing U] [IsDomain U] (i : R →+* U) (π : U →+* ℂ)
    (hi : i.Etale) (hπ : π.comp i = z.comp q)
    (unit : IsUnit (i (parameters p f a b (tupleProduct O h))))
    {d : U[X]} (o : Ordering π d) (P : Formula c v)
    (eq : ∀ (t : o.T →+* ℂ) (x : TupleIndex O → ℂ),
      (t.comp o.incl).comp (i.comp (parameters p f a b)) = (MvPolynomial.aeval x).toRingHom →
      (∀ j, x ⟨j, none⟩ = 0) → ∀ w : ℂ, (∀ h ∈ o.line.holes, w ≠ t h) ↔
        w ≠ 0 ∧ aeval w P.D ≠ 0 ∧
          tupleOpen O h (P.atPoint x w)) :
    Nonempty (OrderedTuple (p := p) (q := q) O σ hz w b s t P) := by
  obtain ⟨e, choose⟩ := ordered_tuple_early O σ hz b h hf hp hq zero a F' ha mem i π hi hπ unit o P eq
  obtain ⟨r⟩ := choose e.base w s hs t ht ∅ Set.finite_empty
  exact ⟨r.tuple⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
