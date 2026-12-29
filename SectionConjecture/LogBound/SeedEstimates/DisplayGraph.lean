import SectionConjecture.LogBound.SeedEstimates.DisplayIntegral
import SectionConjecture.LogBound.SeedEstimates.ReadGraph

/-!
# Reading the same finite graph on the displayed lattice

Trmark 372–378. Keep the source action and the registered finite relation
while passing to the integral display. The change on the output of the
measurement must commute with the actual marked return.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid PadCalculus Wire Wire.Register ValuedLattice

/-- Keep each label of the output wire in its original order even
when the type indexing the measurement is changed. -/
theorem WireGraph.same_output :
    ∀ᵂ M, ∀ [WireKit M] {A B C X Y : Wire} {code : ★(X.W → Y.W → Prop)}
      {R : A.E → B.E → Prop} {w : Hom C B},
      C = B → SameHom w (.id B) → WireGraph code R →
      WireGraph code (A := A) (B := C) (fun x y => R x (w y)) := by
  eventually M =>
  intro _ A B C X Y code R w hC hw h
  subst C
  have e : w = .id _ := by
    unfold SameHom at hw
    transfer +merge [hw]
    exact eq_of_heq hw
  simpa only [e, Hom.id_apply] using h

/-- Use the integral change of both flags and gauges to put the drop on
the displayed lattice. Its finite output labels still read the same graph. -/
theorem ReadsGraph.display :
    ∀ᵂ M, ∀ [Arith M] [BandRules M]
    {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I] [Fintype J] [DecidableEq J] [FrameIx J]
    {k β : ★ℝ} {a : ★ Arena} {t : Temp} {v : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog k) a t} {μ : Measure k β v N b.toValuedLattice}
    {K : Band} {A : Matrix J I (★ℤ)} {B : Matrix I J (★ℤ)}
    {L : Type} {U : Wire} {x : L → U.Register a}
    {s : Hom U U} {P : GL I (★ℤ_[2])} (T : GL J (★ℤ_[2]))
    {V Z : Wire} {code : ★(V.W → Z.W → Prop)}
    (_valid : Valid k K) (_ab : A * B = 1) (_ba : B * A = 1)
    (X : L → Case I) (Y : L → Case J)
    (_gx : ∀ l, (X l).Good k) (_gy : ∀ l, (Y l).Good k)
    (_act : ∀ l, (Y l).F = FlagInterpolation.push ((A.map zReal).map cxMap) (X l).F)
    (_dorm : ∀ l, (Y l).G = FlagInterpolation.push ((A.map zReal).map cxMap) (X l).G)
    (_fwd : ∀ l, ComparisonGauge (Subpower k) (X l).D (Y l).D (A.map zReal))
    (_rev : ∀ l, ComparisonGauge (Subpower k) (Y l).D (X l).D (B.map zReal))
    (w : Hom (K.line J) (K.line I)) (_eq : K.line J = K.line I)
    (_word : SameHom w (Hom.id (K.line I)))
    (_sq : (K.pMap P.val).comp w = (K.zMap B).comp (K.pMap T.val))
    (_read : ReadsGraph (b := b) μ K s P 1 code x X (fun _ => 1)),
    ReadsGraph (b := b) μ K s T 1 code x Y (fun _ => 1) := by
  eventually M =>
  intro _ _ I J _ _ _ _ _ _ k β a t v N b μ K A B L U x s P T V Z code valid ab ba
    X Y gx gy act dorm fwd rev w eq word sq read
  have right : (K.zMap A).comp (K.zMap B) = .id _ := by rw [← Band.zMap_mul, ab, Band.zMap_one]
  have left : (K.zMap B).comp (K.zMap A) = .id _ := by rw [← Band.zMap_mul, ba, Band.zMap_one]
  obtain ⟨R, wire, S, cmp, measured⟩ := read
  have onto : (K.zMap A).Surj := Hom.surj_of_rightInverse right
  have post := measured.post (.ofSurj _ onto)
  refine ⟨_, ‡WireGraph.same_output eq word wire, _, ?_, post.congr (fun _ _ => Iff.rfl) ?_⟩
  · intro u y
    change R u (w y) ↔ ∃ v, S (s u) v ∧ K.zMap A v = Hom.id _ (K.pMap T.val y)
    rw [Hom.id_apply, cmp, ← Hom.comp_apply, sq, Hom.comp_apply]
    constructor
    · exact fun e => ⟨_, e, by rw [← Hom.comp_apply, right, Hom.id_apply]⟩
    · rintro ⟨v, h, e⟩
      rw [← e, ← Hom.comp_apply, left, Hom.id_apply]
      exact h
  · intro l
    simp only [map_one, inv_one, mul_one, residue_ofSurj, untwist_one]
    exact integral_measure valid ab ba (gx l) (gy l) (act l) (dorm l) (fwd l) (rev l)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
