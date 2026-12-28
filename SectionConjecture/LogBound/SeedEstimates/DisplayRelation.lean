import SectionConjecture.LogBound.SeedEstimates.RelationChange
import SectionConjecture.LogBound.SeedEstimates.DisplayIntegral

/-!
# The measured relation in the integral display

Trmark 372–378, trcal 114–189. Read the same two ends as the issued
instruction. The inverse integral change and the output marking can be
applied on the right of the relation, so they require no extra sources.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.ReadsIn

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid PadCalculus Wire Wire.Register ValuedLattice
open JointPlan.ProbePairing (pull_eq_push)

variable [M : World] [Arith M] [BandRules M]
    {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I] [Fintype J] [DecidableEq J] [FrameIx J]
    {k β : ★ℝ} {a : ★ Arena} {t : Temp} {v : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog k) a t} {μ : Measure k β v N b.toValuedLattice}
    {K : Band} {A : Matrix J I (★ℤ)} {B : Matrix I J (★ℤ)}
    {L : Type} {U : Wire} {x : L → U.Register a}

/-- The three premises of the central sample calculation, with one drop
for every label. The output of the issued relation is written back into
its root coordinates by w. -/
theorem display (T : GL J (★ℤ_[2])) (valid : Valid k K)
    (ab : A * B = 1) (ba : B * A = 1) (X : L → Case I) (Y : L → Case J)
    (gx : ∀ l, (X l).Good k) (gy : ∀ l, (Y l).Good k)
    (act : ∀ l, (Y l).F = FlagInterpolation.push ((A.map zReal).map cxMap) (X l).F)
    (dorm : ∀ l, (Y l).G = FlagInterpolation.push ((A.map zReal).map cxMap) (X l).G)
    (fwd : ∀ l, ComparisonGauge (Subpower k) (X l).D (Y l).D (A.map zReal))
    (rev : ∀ l, ComparisonGauge (Subpower k) (Y l).D (X l).D (B.map zReal))
    {s : Hom U U} {c : Hom (K.line I) (K.line I)} {R : U.E → (K.line I).E → Prop}
    (read : ReadsIn b s c R x (fun l => untwist 1 (μ.run K (X l))))
    (w : Hom (K.line J) (K.line I))
    (sq : c.comp w = (K.zMap B).comp (K.pMap T.val)) :
    ∃ (δ : DropSpec U (K.line I)) (u : Hom (K.line J) (K.line I)),
      (∀ x y, R x (w y) ↔ δ.q (s x) = δ.i (u y)) ∧
      ∀ l, Live (sLog k) t (x l) ∧
        pull u (residue δ (b.obj (x l))) = untwist (dyGL T) (μ.run K (Y l)) := by
  obtain ⟨δ, e, h⟩ := read.observation
  refine ⟨δ, c.comp w, fun x y => by rw [Hom.comp_apply, e], fun l => ⟨(h l).1, ?_⟩⟩
  rw [(h l).2, untwist_one, sq, pull_comp, untwist_dy,
    pull_eq_push (g := K.zMap A) (by rw [← Band.zMap_mul, ab, Band.zMap_one])
      (by rw [← Band.zMap_mul, ba, Band.zMap_one]),
    integral_measure valid ab ba (gx l) (gy l) (act l) (dorm l) (fwd l) (rev l)]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.ReadsIn
