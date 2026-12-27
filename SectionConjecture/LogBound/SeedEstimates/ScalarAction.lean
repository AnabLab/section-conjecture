import SectionConjecture.LogBound.SeedEstimates.SelectedDetection
import SectionConjecture.LogBound.SeedCategory.RayDoubles
import SectionConjecture.LogBound.SeedCategory.PulledFrame
import SectionConjecture.LogBound.SeedCategory.RayGriff
import SectionConjecture.LogBound.SeedEstimates.DetectorMaps
import SectionConjecture.LogBound.SeedEstimates.QuotientGriff
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Auxiliary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality

/-!
# Scalar action on the original ordinary generator

For #2721 and #3672, step 6c, trperiod 1129–1157. Use the same active
flags for detection and doubling. Their images on the residue quotient
supply all the tests on that quotient. Order zero supplies playability
of the original generator before the loss of the operator is chosen.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped PowerSeries LaurentSeries

/-- Apply the frame calculation to this ray at the prescribed centre. -/
theorem Ray.griff [Tangent.Current] {X : SystemData} {n : FI}
    {Y : HodgeEstimate n} {w : DetectorData X Y}
    {H : Hall} {f : Pass H X.X.H} {a : Y.ι} {c : H.A} (r : Ray w f a c)
    {K : Type} [Field K] [CharZero K] (ψ : H.A →+* K)
    {d : ℕ} (good : Y.Good d) (reg : r.Regular)
    (δ : Option (_root_.Derivation ℚ K K)) :
    (r.active K ψ).F.Griff (covL (((Y.c.panel.pull w.j).pull f).matrix ψ) δ) := by
  have ready := (reg K ψ).1
  exact r.griff_of_flat ψ ready (pulled_frame good ((PowerSeries.map ψ).comp r.line) ready) δ

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization SeedCategory
open scoped LaurentSeries

variable [Tangent.Current] [HodgeMetric.Rules] {K : IntermediateField ℚ ℂ}
    {D₀ : Desk K} {d : Subtype (principal D₀)} {N : Generators d}
    (B : Tests N) {X : SystemData} {f : Pass d.1 X.X.H} (x : N X f)
    (M : Model (admissible d B.selection))
    (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K)
    (u : Starts X) (mono : u.Mono)

include hK mono in
/-- Detect on the active arms and test their images on a single quotient
with its prescribed horizontal connection. -/
theorem Tests.projected_tests (m : ℕ)
    (Q : Detector.QuotientData (D := d.1) ((B X f x).test m).w f) :
    let A := (B X f x).test m
    let e := principal.refine_open d.property Q.i Q.principal
    let q := Q.q.dR.map Q.E.val
    ∃ (F : K → ModuleFlag K⸨X⸩ A.n) (E : M.C.FlagObject (Fin Q.rank)),
      E.obj = M.obj (Q.obj e) ∧ E.conn = Q.conn ∧
      Detects (((pulledResidue A.w.j A.Y.V).map f.ψ).map d.1.val)
        ((A.w.π.pull f).dR.map d.1.val) F (m : ℤ) ∧
      Doubles F ∧ ∀ b, E.Test ((F b).map (castL q)) := by
  intro A e q
  obtain ⟨F, rays, lr, detect⟩ := B.quotient_detects x m M hK Q u mono
  have centre (V : Subtype (principal D₀)) (j : Q.E ≤ V.1) :
      V.1.val.comp (Q.rayPass j).ψ = d.1.val.comp f.ψ :=
    RingHom.ext fun a => Desk.arrow_val (Q.i.trans j) (f.ψ a)
  have db : Doubles F := by
    apply Detector.doubles_of_rays (w := A.w) (d.1.val.comp f.ψ) F
    intro b
    obtain ⟨V, j, c, r, hc, _, _, hf⟩ := rays b
    exact ⟨V.1, Q.rayPass j, V.1.val, c, r, centre V j, hc, hf⟩
  have gr (b : K) (δ : Option (_root_.Derivation ℚ K K)) :
      ((F b).map (castL q)).Griff (covL Q.conn δ) := by
    obtain ⟨V, j, c, r, _, reg, _, hf⟩ := rays b
    rw [hf]
    exact Q.griff_of_agree (h := Q.rayPass j) (centre V j)
      (r.griff V.1.val A.bounded.good reg δ)
  let E : M.C.FlagObject (Fin Q.rank) :=
    ⟨M.obj (Q.obj e), Q.conn, _, lr 0, gr 0⟩
  exact ⟨F, E, rfl, rfl, detect.detects, db, fun b => ⟨lr b, gr b⟩⟩

omit [Tangent.Current] [HodgeMetric.Rules] in
/-- The image of a test supplies the first test of its target. This
constructs the two fields required before bundling a flag object. -/
theorem playable_of_projection {K : Type} [Field K] [CharZero K]
    {C : FlagCategory.{1} K} {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J] {E : C.FlagObject I} {Z : C.Obj J}
    {A : Coeff K J} {p : Matrix J I K}
    {F : ModuleFlag K⸨X⸩ I} (test : E.Test F)
    (map : C.Map E.obj Z p) (hor : Horizontal E.conn A p)
    (onto : Function.Surjective p.mulVec) :
    C.LR Z (F.map (castL p)) ∧ ∀ δ, (F.map (castL p)).Griff (covL A δ) := by
  exact ⟨C.lr_map map onto test.1, fun δ => (test.2 δ).map (hor.covL_mulVec δ)⟩

include x hK mono in
/-- The object and connection on the initial desk are fixed for all
losses. Only the detector and its quotient depend on the order. -/
theorem Tests.scalar_action :
    ∃ Z : M.C.FlagObject X.X.n,
      Z.obj = M.obj (⟨d, X.X.V.pull f⟩ : Object (principal D₀) X.X.n) ∧
      Z.conn = (X.X.V.pull f).matrix d.1.val ∧
      M.C.one.Hom Z ((u.pull f).dR.map d.1.val) ∧
      Z.HasScalarAction := by
  let Z₀ := M.obj (⟨d, X.X.V.pull f⟩ : Object (principal D₀) X.X.n)
  let A := (X.X.V.pull f).matrix d.1.val
  have good := (B X f x).good
  have quot (m : ℕ) :
      Nonempty (Detector.QuotientData (D := d.1) ((B X f x).test m).w f) :=
    Detector.detectorQuotient (D := d.1) _ f good ((B X f x).test m).bounded
  have factor (m : ℕ) (Q : Detector.QuotientData (D := d.1) ((B X f x).test m).w f)
      (E : M.C.FlagObject (Fin Q.rank))
      (obj : E.obj = M.obj (Q.obj (principal.refine_open d.property Q.i Q.principal)))
      (conn : E.conn = Q.conn) :
      M.C.Map E.obj Z₀ (Q.g.dR.map Q.E.val) ∧ Horizontal E.conn A (Q.g.dR.map Q.E.val) := by
    rw [obj, conn]
    exact ⟨Q.factor_in_model (d := d) (X := X) M (principal.refine_open d.property Q.i Q.principal),
      Q.factor_horizontal⟩
  have play : ∃ G, M.C.LR Z₀ G ∧ ∀ δ, G.Griff (covL A δ) := by
    obtain ⟨Q⟩ := quot 0
    obtain ⟨F, E, obj, conn, _, _, tests⟩ := B.projected_tests x M hK u mono 0 Q
    let : Clarity := Clarity.holds
    obtain ⟨map, hor⟩ := factor 0 Q E obj conn
    exact ⟨_, playable_of_projection (tests 0) map hor ((Q.g.dR_surj Q.E.val).mp Q.factor_epi)⟩
  let Z : M.C.FlagObject X.X.n := ⟨Z₀, A, play⟩
  obtain ⟨map, hor, inj⟩ := M.starts_map (d := d) (X := X) f good.sound u mono
  have hu : M.C.one.Hom Z ((u.pull f).dR.map d.1.val) := ⟨map, hor⟩
  refine ⟨Z, rfl, rfl, hu, ?_⟩
  intro ℓ T
  obtain ⟨Q⟩ := quot ℓ.toNat
  obtain ⟨F, E, obj, conn, det, db, tests⟩ :=
    B.projected_tests x M hK u mono ℓ.toNat Q
  have hp : E.Hom Z (Q.g.dR.map Q.E.val) := factor ℓ.toNat Q E obj conn
  exact T.routed hu inj (by omega) det db hp Q.surj Q.exact_residue Q.deRham tests

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
