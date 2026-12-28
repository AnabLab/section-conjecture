import SectionConjecture.LogBound.GeneratingLine.DetectorModel
import SectionConjecture.LogBound.GeneratingLine.SeparatedTupleCentre

/-!
# The ordered pair over a replacement lift

Trmark 155–209. The pair version of `TupleAt` and `ordered_tuple_early`. Fix the
ordered neighbourhood and the first lift of the generating line (a `TupleOrigin`, which
does not depend on the number of faces) before requesting functions. Descent then
works over any replacement lift of the same ordering, with extra requests on its base.
In particular over the lift `onCentre m j` rebased to the final centre along
`Comparisons`: the pair keeps its ordering, its line model, its face coordinates and
both projections, now on the ring of the final centre.

Step 4 of the split of `ordinary_seed_algebraic` (#3672, doubt 13): the transport of
the pairs of step 2 from the first centre to the final one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open MarkedCharts Polynomial
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {ι : Type} [Fintype ι]
    {F₀ F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₀] (B : BoundaryPair F₀ ι)
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)

local notation "I" => Option ι ⊕ Option ι
local notation "left" => (Sum.inl (none : Option ι) : I)
local notation "right" => (Sum.inr (none : Option ι) : I)

variable {c v : Option ι ⊕ Option ι → F} (b : Option ι ⊕ Option ι → R)

set_option maxHeartbeats 400000 in
/-- **The pair over a replacement lift.** A model on the base of the supplied lift `L`
of the ordering `e`, with the requests from both horizontal rings and the extra
requests on the new base in one descent. -/
structure PairAt {J : Type} (w : J → E) (s : Set E) (t : Set R) (P : Formula c v)
    (e : TupleOrigin f p q z) (L : e.Lift) (extra₀ : Set L.B) where
  M : LineModel (L.base.comp f) L.param L.zero
    (e.order.line.map L.incl) 0 (L.base ∘ w)
  u : I → M.D.R
  lifts (i) : M.D.incl (u i) = L.incl (e.order.incl (e.incl (b i)))
  first : u left = 0
  second : u right = 0
  cusp : M.cusp = 0
  zero : M.line.cusp
  large : M.line.large
  aux : M.line.aux = 1
  extra (a) : a ∈ s → L.base a ∈ Set.range M.A.incl
  moving (a) : a ∈ t → L.incl (e.order.incl (e.incl a)) ∈ Set.range M.D.incl
  field : F ≤ (M.D.orderedHall σ L.point (L.point_coeff σ hz)).E
  legs : Projections B (H := M.D.orderedHall σ L.point (L.point_coeff σ hz))
    M.line P u field
  kept (x) : x ∈ extra₀ → x ∈ Set.range M.A.incl

variable {B σ hz b} in
/-- Forget the extra requests. The underlying lifted base is definitionally `L`, so
for `L := onCentre m j` the pair lives on the ring of the final centre. -/
def PairAt.pair {J : Type} {w : J → E} {s : Set E} {t : Set R} {P : Formula c v}
    {e : TupleOrigin f p q z} {L : e.Lift} {extra₀ : Set L.B}
    (a : PairAt B σ hz b w s t P e L extra₀) :
    OrderedPair (p := p) (q := q) B σ hz w b s t P :=
  ⟨e.U, e.incl, e.point, e.chart, e.lies, e.divisor, e.order, L, a.M, a.u, a.lifts, a.first,
    a.second, a.cusp, a.zero, a.large, a.aux, a.extra, a.moving, a.field, a.legs⟩

variable [Algebra.IsAlgebraic ℚ k]

set_option maxHeartbeats 400000 in
/-- **Choose the ordering and the first lift first.** Descent then works over any
replacement lift of this same ordering, with extra requests on its base. -/
theorem ordered_pair_early (h : F₀ ≤ F) (hf : f.Etale) (hp : p.Etale)
    (hq : q.comp p = evalRingHom 0)
    (bl : b left = 0) (br : b right = 0)
    (diag : ∀ i, c (.inr i) = c (.inl i))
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
    ∃ e : TupleOrigin f p q z, ∀ (L : e.Lift) {J : Type} [Finite J] (w : J → E)
      (s : Set E), s.Finite → ∀ (t : Set R), t.Finite → ∀ (extra : Set L.B), extra.Finite →
        Nonempty (PairAt B σ hz b w s t P e L extra) := by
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
  exact ⟨⟨M, u, hu, h₁, h₂, hc, hc', hl, ha', fun x hx => hs' _ (Or.inl ⟨x, hx, rfl⟩), ht',
    le, legs, fun x hx => hs' x (Or.inr hx)⟩⟩

section Models

open FlagGeneration.CurveDetection HodgeBounds MarkedCharts.HallFrames
open SectionConjecture.LogBound.LegendreBlock

variable {n : Type} [DecidableEq n] [Fintype n] [IsDomain R] [FiniteDimensional ℚ F]

set_option maxHeartbeats 400000 in
/-- `generating_model` with the ordering and first lift chosen before the lift: the
spanning comparison holds for the pair over every replacement lift. -/
theorem generating_model_early (V : ArithmeticSystem 2 B.U n)
    (G : VariationBase B) (gen : G.Generates V) (h : F₀ ≤ F)
    (dense : DenseRange (algebraMap F ℂ))
    (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (bl : b (.inl none) = 0) (br : b (.inr none) = 0)
    (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (face : MvPolynomial.aeval (z ∘ q ∘ b) (boundaryProduct B h) ≠ 0)
    (hc : algebraMap F ℂ ∘ c =
      Sum.elim (B.open.coord (B.U.loc G.cp)) (B.open.coord (B.U.loc G.cp))) :
    ∃ P : Formula c v, ∃ e : TupleOrigin f p q z,
    ∀ (L : e.Lift) {J : Type} [Finite J] (w : J → E) (s : Set E), s.Finite →
      ∀ (t : Set R), t.Finite → ∀ (extra : Set L.B), extra.Finite →
      ∃ d : PairAt B σ hz b w s t P e L extra, d.legs.Everywhere V := by
  obtain ⟨γ, δ, hd, hγ, hγ', clear⟩ := choose_loops V G gen
  have diag (i : Option ι) : c (.inr i) = c (.inl i) :=
    (algebraMap F ℂ).injective ((congrFun hc (.inr i)).trans (congrFun hc (.inl i)).symm)
  have aux : (algebraMap F ℂ ∘ c) ∘ Sum.inl ∈ B.open.good ∧
      (algebraMap F ℂ ∘ c) ∘ Sum.inr ∈ B.open.good := by
    rw [hc]
    exact ⟨B.open.good_coord _, B.open.good_coord _⟩
  obtain ⟨a, F', hF', ha, mem⟩ := exists_ground_lift σ F
  have xl : (z ∘ q ∘ b) (.inl none) = 0 := by simp [bl]
  have xr : (z ∘ q ∘ b) (.inr none) = 0 := by simp [br]
  let m := parameters p f a b
  have hm := parameters_zero σ hz a ha hq b
  have hface : (z.comp q) (m (boundaryProduct B h)) ≠ 0 :=
    (RingHom.congr_fun hm _).trans_ne face
  obtain ⟨U, _, _, i, π, hi, hπ, unit⟩ := keep_open (z.comp q) _ hface
  have hmi : π.comp (i.comp m) = (MvPolynomial.aeval (z ∘ q ∘ b)).toRingHom := by
    rw [← RingHom.comp_assoc, hπ]
    exact hm
  obtain ⟨P, d, e, o, shadow, -, -, -, -, -, eq⟩ := ordered_formula dense c v
    {z ∘ q ∘ b} isCompact_singleton
    (z ∘ q ∘ b) (.inl none) (.inr none) (by simp) xl xr vl vr (boundaryProduct B h) face
    ((paired_open B h _).mpr aux) (pairedLoops B hc γ) δ hd (i.comp m) π hmi
  obtain ⟨e', take⟩ := ordered_pair_early B σ hz b h hf hp hq bl br diag a F' ha mem
    i π hi hπ unit o P eq
  refine ⟨P, e', fun L J _ w s hs t ht extra hextra => ?_⟩
  obtain ⟨pair⟩ := take L w s hs t ht extra hextra
  exact ⟨pair, pair.pair.legs.everywhere V pair.aux hc γ hγ hγ' clear shadow
    (Set.mem_singleton_iff.mpr pair.pair.anchor)⟩

set_option maxHeartbeats 400000 in
/-- `paired_model` with the ordering and first lift chosen before the lift. -/
theorem paired_model_early (u u' : ι → R) (V : ArithmeticSystem 2 B.U n)
    (G : VariationBase B) (gen : G.Generates V)
    (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (hl : z ∘ q ∘ u ∈ B.face.good) (hr : z ∘ q ∘ u' ∈ B.face.good) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F) (h : F₀ ≤ F)
      (P : Formula (pairedCentre G h) (pairedNormal F ι)) (e : TupleOrigin f p q z),
      ∀ (L : e.Lift) {J : Type} [Finite J] (w : J → E) (s : Set E), s.Finite →
        ∀ (t : Set R), t.Finite → ∀ (extra : Set L.B), extra.Finite →
        ∃ d : PairAt B σ hz (pairedBase u u') w s t P e L extra, d.legs.Everywhere V := by
  let : NumberField F₀ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF, h, hd⟩ := exists_dense_nf F₀
  have dense : DenseRange (algebraMap F ℂ) := hd.denseRange_val
  have := hF.to_finiteDimensional
  have hface : MvPolynomial.aeval (z ∘ q ∘ pairedBase u u') (boundaryProduct B h) ≠ 0 := by
    have eq : z ∘ q ∘ pairedBase u u' =
        Sum.elim (splice (z ∘ q ∘ u) 0) (splice (z ∘ q ∘ u') 0) := by
      funext i
      rcases i with (i | i) <;> cases i <;> simp [pairedBase, splice]
    rw [eq]
    exact (boundaryProduct_face B h _ _).mpr ⟨hl, hr⟩
  have hc : algebraMap F ℂ ∘ pairedCentre G h =
      Sum.elim (B.open.coord (B.U.loc G.cp)) (B.open.coord (B.U.loc G.cp)) := by
    rw [G.coord]
    funext i
    cases i <;> rfl
  obtain ⟨P, e, take⟩ := generating_model_early (c := pairedCentre G h) (v := pairedNormal F ι)
    B σ hz (pairedBase u u') V G gen h dense hf hp hq rfl rfl rfl rfl hface hc
  exact ⟨F, hF.to_finiteDimensional, h, P, e, take⟩

end Models

section Detector

open Availability
open scoped Classical

variable [Tangent.Current] {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {Y : Availability.HodgeEstimate n} {m : ℕ} (hY : Pass H Y.hall) [IsDomain R]
    (i : H.A →+* E) (a₀ : Y.ι) (c₀ : H.A)

set_option maxHeartbeats 400000 in
/-- **`detector_model` with the origin first.** The ordering and first lift of the
detector's generating line are chosen on the first spread; the pair, with both
projections and `Everywhere`, then exists over every replacement lift, in particular over
the rebased lift `onCentre m j` on the final centre. -/
theorem detector_model_early (ready : Y.flower.Ready m)
    (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (y : H.Mark) (ref : H.eval y = z.comp i) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F) (le : Y.E ≤ F)
      (P : Formula (pairedCentre Y.G le) (pairedNormal F Y.ι)) (e : TupleOrigin f p q z),
      ∀ (L : e.Lift) {J : Type} [Finite J] (w : J → E) (s : Set E), s.Finite →
        ∀ (t : Set R), t.Finite → ∀ (extra : Set L.B), extra.Finite →
        ∃ d : PairAt Y.B σ hz (detectorPair hY i a₀ c₀ p) w (detectorCoeffs hY i c₀ ∪ s) t P
          e L extra, d.legs.Everywhere Y.V.toArithmeticSystem := by
  let l (j : Y.ι) := p (C (detectorBase hY i j) + X * C ((Pi.single a₀ (i c₀) : Y.ι → E) j))
  let r (j : Y.ι) := p (C (detectorBase hY i j))
  have eq (j : Y.ι) :
      z (detectorBase hY i j) = Y.B.face.coord (Y.hall.loc (hY.lift y)) j := by
    change (z.comp i) (hY.ψ _) = Y.hall.eval (hY.lift y) _
    rw [hY.eval_lift, ref]
    rfl
  have hl : z ∘ q ∘ l = Y.B.face.coord (Y.hall.loc (hY.lift y)) := by
    funext j
    change z ((q.comp p) _) = _
    rw [hq]
    simpa using eq j
  have hr : z ∘ q ∘ r = Y.B.face.coord (Y.hall.loc (hY.lift y)) := by
    funext j
    change z ((q.comp p) _) = _
    rw [hq]
    simpa using eq j
  obtain ⟨F, hF, le, P, e, take⟩ := paired_model_early Y.B σ hz l r Y.V.toArithmeticSystem
    Y.G ready.good.generates hf hp hq (by rw [hl]; exact Y.B.face.good_coord _)
    (by rw [hr]; exact Y.B.face.good_coord _)
  exact ⟨F, hF, le, P, e, fun L J _ w s hs t ht extra hextra =>
    take L w _ ((detectorCoeffs_finite hY i c₀).union hs) t ht extra hextra⟩

end Detector

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TupleOrigin

open SAV OAI.NumberTheory.Transcendence
open Vertical AV TorusCharts MvPolynomial
open scoped Polynomial

variable {k : Type} [Field k] {G : AbVar k} {g N N₀ : ℕ} {V : Universal G g}
    {U : ScalarOpen V.family} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra K ℂ]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] {L₀ : IntermediateField K Ω}
    (B : Centre U N₀ K L₀) (τ : Ω →+* ℂ)
    {R J : Type} [CommRing R] {p : B.ring[X] →+* R} {q : R →+* B.ring}
    (o : J → TupleOrigin B.spreadChart p q (τ.comp B.M.genericPoint))
    [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [CharZero K] [IsFractionRing (MvPolynomial (Fin g) U.C.R) K] [Finite J]

/-- **The pairs on the final centre.** Whatever holds over every replacement lift of each
origin (for the pairs of `detector_model_early`: a `PairAt` with `Everywhere`, with any
extra requests on the new base) holds over the rebased lifts `onCentre m j` of one final
centre `H`, chosen as in `common_centre_separated`. -/
theorem common_centre_lifts {P : V.family.B k} (regular : U.At P) (hN : 0 < N)
    (extendsK : τ.comp (algebraMap K Ω) = algebraMap K ℂ) (i : Fin (g + (model G).dim))
    (Good : ∀ j, (o j).Lift → Prop) (take : ∀ j L, Good j L) :
    ∃ L : IntermediateField K ℂ, FiniteDimensional K L ∧
      ∀ t : Set L, t.Finite → ∃ (H : Centre U N K L) (m : Comparisons B τ o H),
        t ⊆ Set.range H.M.e ∧ (∀ y ∈ t, y ≠ 0 → ∃ u : H.ringˣ, H.M.e u = y) ∧
        Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L ∧
        IsUnit ((H.chart.y i).val - 1) ∧ ∀ j, Good j (onCentre m j) := by
  obtain ⟨L, fd, hL⟩ := common_centre_separated B τ o regular hN extendsK i
  refine ⟨L, fd, fun t ht => ?_⟩
  obtain ⟨H, ⟨m⟩, hsub, hunit, hne, hcard, hi⟩ := hL t ht
  exact ⟨H, m, hsub, hunit, hne, hcard, hi, fun j => take j _⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TupleOrigin
