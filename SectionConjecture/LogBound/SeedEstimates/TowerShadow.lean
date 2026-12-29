import SectionConjecture.LogBound.SeedEstimates.RequestTower

/-!
# Retain both loop systems of the ordered tuple beyond a further descent

Trmark 155–220. The realized composite seed is over a further marked
pass. Its base point maps to the original anchor. Keep the clearance
and the simultaneous shadow at this point, so that the same loops can
be realized on the new line. The determinant must be the original one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix FlagGeneration.CurveDetection HodgeBounds HodgeBounds.FourierGates
open RootedSweep GeneratingLine MarkedCharts.HallFrames Polynomial
open SectionConjecture.LogBound.LegendreBlock
open scoped Classical

/-- The anchor of the tuple avoids every boundary test of the product. -/
private theorem anchor_face {O : VariationTuple} {E R : Type} [CommRing E] [CommRing R]
    {p : E[X] →+* R} {q : R →+* E} {z : E →+* ℂ} (a m : ∀ j, (O.t j).ι → E)
    {F : IntermediateField ℚ ℂ} (h : ∀ j, (O.t j).E ≤ F)
    (hq : q.comp p = evalRingHom 0) (face : ∀ j, z ∘ a j ∈ (O.B j).face.good) :
    MvPolynomial.aeval (z ∘ q ∘ tupleBase O p a m) (GeneratingLine.tupleProduct O h) ≠ 0 := by
  apply (GeneratingLine.tupleProduct_good O h _).mpr
  intro j
  have e : (z ∘ q ∘ tupleBase O p a m) ∘ (Sigma.mk j : _ → TupleIndex O) =
      OAI.AlgebraicGeometry.ZilberPink.Transport.splice (z ∘ a j) 0 := by
    funext i
    cases i with
    | none => simp [tupleBase, OAI.AlgebraicGeometry.ZilberPink.Transport.splice]
    | some i =>
      change z ((q.comp p) (Polynomial.C (a j i) + Polynomial.X * Polynomial.C (m j i))) =
        z (a j i)
      rw [hq]
      simp
  rw [e]
  exact ((O.B j).good_face _).mp (face j)

/-- The line in the descent is used unchanged for both families of loops. -/
private theorem frame_on_tower {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c : TupleIndex O → F} {b : TupleIndex O → R}
    {s : Set E} {t : Set R} {Q : Formula c (tupleJet O F)}
    (d : OrderedTuple (p := p) (q := q) O σ hz w b s t Q)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {m n : ℕ}
    {V : TensorPresentation O I} (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    (l : ColumnLoops V m) (r : ColumnLoops V.dual m)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F x))
    (cost : m ≤ n) (bright : V.CenteredVariation m)
    (loops : ∀ {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → d.hall.Pt}
      (a : Placement (H := d.hall) d.M.line P (fun t => (π t).toRingHom)),
      RootedSweep.Realizes (placed a) d.legs.arm l.path ∧
        RootedSweep.Realizes (placed a) d.legs.arm r.path)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → d.hall.Pt}
    (a : Placement (H := d.hall) d.M.line P (fun t => (π t).toRingHom)) :
    Nonempty (NamedFrame V d.legs.arm a n l.M.det.natAbs (n.factorial * (n + 1) ^ n)) :=
  (d.line hc).named_frame a l r (loops a).1 (loops a).2 anti cost bright d.zero d.large

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}
    {a : q.Emission} (u : Assembly q a)
    {k L R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [CommRing L] [CommRing R] [IsDomain R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* L} {p : L[X] →+* R}
    {e : R →+* L} {z₀ : L →+* ℂ}
    (σ : k →+* ℂ) (hz : ∀ i : k, z₀ (f (MvPolynomial.C i)) = σ i)
    (h : E.1.A →+* L)

local notation "A₀" => u.atArcs q.template
local notation "O₀" => GradePresentation.O (u.atArcs q.template)
local notation "V₀" => GradePresentation.V (u.atArcs q.template)
local notation "Y₀" => fun ℓ p' => u.atArcs (q.arcsAt ℓ p')


variable {σ hz h u}

/-- These data are fixed before forming the joint coefficient field. -/
def TowerPlan.Shadowed {M : ℕ} (t : TowerPlan (p := p) (e := e) u σ hz h M) : Prop :=
  let b := fun j => h ∘ t.eqs.base j
  let m := fun j => h ∘ t.eqs.slope j
  ∃ (l : ColumnLoops (V₀) u.fee) (r : ColumnLoops (V₀).dual u.fee) (δ : ℝ),
    0 < δ ∧ t.det = l.M.det.natAbs ∧
    (∀ j, ClearLoops ((O₀).B j) (fun i => Sum.elim l.path r.path i j) δ) ∧
    Shadows t.formula {z₀ ∘ e ∘ tupleBase (O₀) p b m}
      (tupleLoops t.centre (Sum.elim l.path r.path)) δ

variable (u σ hz h)

set_option maxHeartbeats 400000 in
/-- Choose the tower at the prescribed equations together with its two shadowed
loop systems. Follow `Assembly.tower_for_equations`, retaining the clearance
and the shadow from the construction of `tuple_model_early`. The compact
test is the singleton anchor, independent of all extra descent requests.
No change to the tower or to `tuple_model_early` is needed. -/
theorem Assembly.tower_shadow
    (v : GradePresentation.Equations (E := E) (A₀) (Y₀)) {M : ℕ} (cost : u.fee ≤ M)
    (hf : f.Etale) (hp : p.Etale) (he : e.comp p = evalRingHom 0)
    (y : E.1.Mark) (hy : E.1.eval y = z₀.comp h) :
    ∃ t : TowerPlan (p := p) (e := e) u σ hz h M, t.eqs = v ∧ t.Shadowed := by
  obtain ⟨hn, _, _, bright, anti, _⟩ := u.template_data cost
  have face : ∀ j, z₀ ∘ (fun j => h ∘ v.base j) j ∈ ((O₀).B j).face.good := by
    have hy₀ := v.good y
    rwa [hy] at hy₀
  obtain ⟨F, hF, hle, dense, c, hc⟩ := centre_field (O₀)
  obtain ⟨l⟩ := choose_columns (V₀) bright.1
  obtain ⟨r⟩ := choose_columns (V₀).dual bright.2
  obtain ⟨δ, pos, clear⟩ := tuple_clearance (Sum.elim l.path r.path)
  let K : Set (TupleIndex (O₀) → ℂ) :=
    {z₀ ∘ e ∘ tupleBase (O₀) p (fun j => h ∘ v.base j) (fun j => h ∘ v.slope j)}
  have zero (x) (hx : x ∈ K) (j) : x ⟨j, none⟩ = 0 := by
    obtain rfl : x = z₀ ∘ e ∘ tupleBase (O₀) p (fun j => h ∘ v.base j)
      (fun j => h ∘ v.slope j) := hx
    simp [tupleBase, OAI.AlgebraicGeometry.ZilberPink.Transport.splice]
  obtain ⟨Q, shadow, o, pick⟩ := tuple_formula_early (O₀) σ hz
    (tupleBase (O₀) p (fun j => h ∘ v.base j) (fun j => h ∘ v.slope j))
    (v := tupleJet (O₀) F) hle dense hf hp he (fun _ => rfl) (fun _ => rfl)
    (anchor_face (fun j => h ∘ v.base j) (fun j => h ∘ v.slope j) hle he face) hc K
    isCompact_singleton zero
    (tupleLoops hc (Sum.elim l.path r.path)) δ pos
  refine ⟨⟨v, F, hF, c, hc, l.M.det.natAbs, Int.natAbs_ne_zero.mpr l.det, Q, o, ?_⟩, rfl, ?_⟩
  · dsimp only
    intro H J inst w s hs t ht extra hextra
    have fin : (tupleCoeffs (O₀) (fun j => h ∘ v.base j) (fun j => h ∘ v.slope j) ∪ s).Finite :=
      (tupleCoeffs_finite _ _).union hs
    obtain ⟨A⟩ := pick H w _ fin t ht extra hextra
    refine ⟨A, fun a => frame_on_tower A.tuple hc l r anti cost bright.1 (fun a' => ?_) a⟩
    exact (A.tuple.line hc).both_loops a' l r clear shadow A.tuple.hall.a A.tuple.anchor
      (A.tuple.liftable A.tuple.hall.a)
  · unfold TowerPlan.Shadowed
    exact ⟨l, r, δ, pos, rfl, clear, shadow⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
