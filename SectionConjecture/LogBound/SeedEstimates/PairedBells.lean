import SectionConjecture.LogBound.SeedEstimates.LineMonodromy
import SectionConjecture.LogBound.LegendreBlock.Section
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Variation

/-!
The auxiliary section of the paired detector. The two arms need only
agree on points at the auxiliary section. Their markings can differ.
As in LegendreBlock.Section and LegendreBlock.Marked, the identity in
those coordinates is the integral matrix changing one marking to the
other. The trace uses its inverse transpose.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport HodgeMetric
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix Filter
open SectionConjecture.LogBound.LegendreBlock
open scoped Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {n : Type} [DecidableEq n] [Fintype n]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {H : Hall}

/-- The agreement is imposed on the underlying detector points, with
the same two passes that define the tensor on the generating line. -/
structure Diagonal (a : Marking P H) (V : PeriodVariation B n) (f g : Pass H B.U) : Prop where
  good : V.Good
  same (x : P.Y) (hx : x ∈ P.landing) :
    B.U.loc (g.lift (a.mark x)) = B.U.loc (f.lift (a.mark x))

namespace Diagonal

variable {a : Marking P H} {V : PeriodVariation B n} {f g : Pass H B.U}
    (D : Diagonal a V f g)

/-- The integral lift in the prescribed detector lattice. -/
def shift (x y : B.U.Mark) (e : B.U.loc x = B.U.loc y) : GL n ℤ :=
  (D.good.bettiIntegral x y e).choose

theorem shiftQ (x y : B.U.Mark) (e : B.U.loc x = B.U.loc y) :
    GeneralLinearGroup.map (algebraMap ℤ ℚ) (D.shift x y e) = V.shift x y e :=
  (D.good.bettiIntegral x y e).choose_spec

theorem shiftC (x y : B.U.Mark) (e : B.U.loc x = B.U.loc y) :
    GeneralLinearGroup.map (algebraMap ℤ ℂ) (D.shift x y e) = V.P y * (V.P x)⁻¹ := by
  rw [D.good.P_eq x y e, mul_inv_cancel_right, ← D.shiftQ]
  apply Units.ext
  ext i j
  change algebraMap ℤ ℂ _ = algebraMap ℚ ℂ (algebraMap ℤ ℚ _)
  simp

private theorem shift_trans (x y z : B.U.Mark) (e : B.U.loc x = B.U.loc y)
    (d : B.U.loc y = B.U.loc z) :
    D.shift x z (e.trans d) = D.shift y z d * D.shift x y e := by
  apply injectiveQ
  rw [D.shiftQ, map_mul, D.shiftQ, D.shiftQ, ArithmeticSystem.shift_trans]

private theorem locally {T : Type} [TopologicalSpace T] (u v : C(T, B.U.Mark))
    (s : Set T) (eq : ∀ x ∈ s, B.U.loc (u x) = B.U.loc (v x))
    (x : T) (hx : x ∈ s) :
    ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ s,
      D.shift (u z) (v z) (eq z hz) = D.shift (u x) (v x) (eq x hx) := by
  let M (z : s) := D.shift (u z) (v z) (eq z z.property)
  have co (i j : n) : Continuous fun z : s => (M z).val i j := by
    apply Complex.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
    have f : Continuous fun z : s => V.P (v z) * (V.P (u z))⁻¹ :=
      (D.good.cont.comp (v.continuous.comp continuous_subtype_val)).mul
        (D.good.cont.comp (u.continuous.comp continuous_subtype_val)).inv
    change Continuous fun z : s =>
      (GeneralLinearGroup.map (algebraMap ℤ ℂ) (M z)).val i j
    simp only [M, D.shiftC]
    exact (show Continuous (fun A : GL n ℂ => A.val i j) by fun_prop).comp f
  have all (i j : n) : ∀ᶠ z in 𝓝 (⟨x,hx⟩ : s), (M z).val i j = (M ⟨x,hx⟩).val i j :=
    (co i j).continuousAt.eventually (show ∀ᶠ w in 𝓝 ((M ⟨x,hx⟩).val i j),
      w = (M ⟨x,hx⟩).val i j by simp [nhds_discrete])
  suffices hs : ∀ᶠ z in 𝓝[s] x, ∀ hz : z ∈ s, M ⟨z,hz⟩ = M ⟨x,hx⟩ from
    (eventually_nhdsWithin_iff.mp hs).mono fun _ h hz => h hz hz
  apply (eventually_nhds_subtype_iff s ⟨x,hx⟩ _).mp
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (all i)] with z hz
  intro _
  exact Units.ext (Matrix.ext hz)

private theorem overlaps (a : Marking P H) (x y : P.Y) (h : P.co x = P.co y) :
    H.loc (a.mark x) = H.loc (a.mark y) := by
  rw [a.agrees, a.agrees, show P.loc x = P.loc y from Subtype.ext h]

/-- Value of the identity in the two lifted markings. -/
def sectionZ (x : P.Y) (hx : x ∈ P.landing) : GL n ℤ :=
  D.shift _ _ (D.same x hx)

/-- The two arms act on a matrix by left and inverse right multiplication. -/
def move (x z : P.Y) (p : P.co x = P.co z) : GL (n × n) ℤ :=
  glTens (D.shift _ _ (f.overlaps (overlaps a x z p)),
    glDual (D.shift _ _ (g.overlaps (overlaps a x z p))))

abbrev system (V : PeriodVariation B n) (f g : Pass H B.U) :=
  (V.toArithmeticSystem.pull f).tensor (V.toArithmeticSystem.dual.pull g)

theorem moveQ (x z : P.Y) (p : P.co x = P.co z) (e) :
    GeneralLinearGroup.map (algebraMap ℤ ℚ) (D.move x z p) =
      (system V f g).shift (a.mark x) (a.mark z) e := by
  unfold move
  rw [map_glTens, map_glDual, D.shiftQ, D.shiftQ]
  rfl

/-- Cold is the identity and hot is the trace. -/
def note (hot : Bool) (x : P.Y) (hx : x ∈ P.landing) (p : n × n) : ℤ :=
  (Lines.orient hot (D.sectionZ x hx)).val p.1 p.2

theorem note_move (hot : Bool) (x z : P.Y) (p : P.co x = P.co z)
    (hx : x ∈ P.landing) (hz : z ∈ P.landing) :
    D.note hot z hz = (Lines.orient hot (D.move x z p)).val *ᵥ D.note hot x hx := by
  let M (r : Pass H B.U) := D.shift _ _ (r.overlaps (overlaps a x z p))
  have eq : D.sectionZ z hz = M f * D.sectionZ x hx * (M g)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq).mpr
    unfold sectionZ M
    rw [← D.shift_trans, ← D.shift_trans]
  have change : Lines.orient hot (D.move x z p) =
      glTens (Lines.orient hot (M f), glDual (Lines.orient hot (M g))) := by
    cases hot <;> rfl
  unfold note
  rw [change, acting, eq]
  cases hot
  · rfl
  · simp only [Lines.orient, ite_true, map_mul, map_inv]

theorem note_ne [Nonempty n] (hot : Bool) (x : P.Y) (hx : x ∈ P.landing) :
    D.note hot x hx ≠ 0 := by
  intro h
  apply (Lines.orient hot (D.sectionZ x hx)).ne_zero
  exact Matrix.ext fun i j => congrFun h (i,j)

open Classical in
/-- One named section in each direction, on the original marked cover. -/
def bell (hot : Bool) : Bell P (n × n) where
  Name := Unit
  note _ x := if h : x ∈ P.landing then D.note hot x h else 0
  local_note _ x hx := by
    filter_upwards [D.locally (g.lift.comp a.mark) (f.lift.comp a.mark)
      P.landing D.same x hx] with z hz
    intro h
    rw [dite_eq_left h, dite_eq_left hx]
    have he : D.sectionZ z h = D.sectionZ x hx := hz h
    funext p
    unfold note
    rw [he]

theorem bell_note (hot : Bool) (x : P.Y) (hx : x ∈ P.landing) :
    (D.bell hot).note () x = D.note hot x hx := by
  simp [bell, hx]

theorem bell_move (hot : Bool) (x z : P.Y) (p : P.co x = P.co z) (hx : x ∈ P.landing) :
    (D.bell hot).note () z =
      (Lines.orient hot (D.move x z p)).val *ᵥ (D.bell hot).note () x := by
  have hz : z ∈ P.landing := by
    change (P.co z).2 = P.aux (P.co z).1
    rw [← p]; exact hx
  rw [D.bell_note hot z hz, D.bell_note hot x hx]
  exact D.note_move hot x z p hx hz

variable [Nonempty n] (full : ∀ x ∈ P.landing, a.Full (system V f g) x)

include full in
theorem spans : (D.bell false).Spans ∧ (D.bell true).Spans := by
  refine both_spans a _ full (B := D.bell false) (D := D.bell true) () () ?_ ?_ ?_ ?_
  · intro x z hx p e
    rw [D.bell_move false x z p hx, ← D.moveQ x z p e]
    exact funext (RingHom.map_mulVec (algebraMap ℤ ℚ) _ _)
  · intro x z hx p e
    rw [D.bell_move true x z p hx, ArithmeticSystem.dual_shift, ← D.moveQ x z p e, ← map_glDual]
    exact funext (RingHom.map_mulVec (algebraMap ℤ ℚ) _ _)
  · intro x hx
    rw [D.bell_note false x hx]
    exact D.note_ne false x hx
  · intro x hx
    rw [D.bell_note true x hx]
    exact D.note_ne true x hx

omit [Nonempty n] in
private theorem local_arm (r : Pass H B.U) (x z : P.Y) (p : P.co x = P.co z) :
    ∀ᶠ y : P.Y × P.Y in 𝓝 (x,z), ∀ q : P.co y.1 = P.co y.2,
      D.shift _ _ (r.overlaps (overlaps a y.1 y.2 q)) =
        D.shift _ _ (r.overlaps (overlaps a x z p)) :=
  D.locally ((r.lift.comp a.mark).comp ⟨_,continuous_fst⟩)
    ((r.lift.comp a.mark).comp ⟨_,continuous_snd⟩) {y : P.Y × P.Y | P.co y.1 = P.co y.2}
    (fun y h => r.overlaps (overlaps a y.1 y.2 h)) (x,z) p

/-- The marked block on these very sheets. The span premise is given
by Formula.full_of_shadows on each auxiliary fibre. -/
def marked (full : ∀ x ∈ P.landing, a.Full (system V f g) x) : MarkedBlock P (n × n) where
  change := D.move
  change_same x := by
    apply injectiveQ
    rw [D.moveQ _ _ _ rfl, ArithmeticSystem.shift_rfl, map_one]
  change_trans x y z p q := by
    apply injectiveQ
    rw [map_mul, D.moveQ _ _ _ (overlaps a x y p), D.moveQ _ _ _ (overlaps a y z q),
      D.moveQ _ _ _ ((overlaps a x y p).trans (overlaps a y z q)), ArithmeticSystem.shift_trans]
  change_local x z p := by
    filter_upwards [D.local_arm f x z p, D.local_arm g x z p] with y h k
    intro q
    unfold move
    rw [h q, k q]
  gen := D.bell false
  dual := D.bell true
  spans := (D.spans full).1
  spans_dual := (D.spans full).2
  gen_move _ := D.bell_move false
  dual_move _ := D.bell_move true

end Diagonal
end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
