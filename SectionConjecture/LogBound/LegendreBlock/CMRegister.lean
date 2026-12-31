import SectionConjecture.LogBound.LegendreBlock.CMActual
import SectionConjecture.LogBound.TateSeeds.CMVisits
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AnalyticCoordinates
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.QuasiUnipotence
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Both measured ends of the scalar register

Trmark 164–220 and trcal 194–258. The integral Betti block giving the
auxiliary columns also gives the playable chart on the original cage.
Transport the full scalar page with the same correction on the ray.
The visit translates the issued sheet to the Betti frame, so reading
an included character on that sheet uses the inverse visit label.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace SectionConjecture.LogBound

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open BoundaryCosts.Physical ShearCalibration MarkedSystems DigitWindows
open Coefficients LegendreFamily FlagGeneration.CurveDetection Tangent Groups Grid
open PlaneAnchor.PlaneChart.Cubic IntegralCusp SeedEstimates SeedEstimates.CuspRoute
open SeedEstimates.ArchSlice.Wire
open scoped Grid Alphabet UpperHalfPlane Classical

namespace SeedEstimates.CuspRoute

variable {b : TensorBand} {w : CuspRoute Unit}
    {H : Hall} {C : Cage H} {X : ArithmeticSystem 2 C.W b.n} {I : X.Integral}
    (F : ArithmeticSystem.TorsorFrame I) {n : ℕ} (level : TableLevel w.M C (F.T n))
    {o s t : C.W.Mark} (l : C.W.loc o = C.W.loc s) (h : C.W.loc o = C.W.loc t)
    (r : C.W.Route (C.W.loc o) (C.W.loc o))

local notation "deck" => onLevel (b := b) (w := w) F level

private theorem carries_factor (q : C.W.Route (C.W.loc s) (C.W.loc t))
    (u v g : w.M.G)
    (factor : g = v * level.deck (ArithmeticSystem.toDigitRing n (I.trZ s t q)) * u⁻¹) :
    Carries (b := b) (w := w) F level q u v g := by
  have eq : level.deck.symm g = level.deck.symm v *
      ArithmeticSystem.toDigitRing n (I.trZ s t q) * (level.deck.symm u)⁻¹ := by
    rw [factor, map_mul, map_mul, map_inv, level.deck.symm_apply_apply]
  have carry : (F.T n).pushSol (level.deck.symm g)
      (q.sol ((F.T n).pushSol (level.deck.symm u) (F.frame n s))) =
      (F.T n).pushSol (level.deck.symm v) (F.frame n t) := by
    exact (LevelTorsors.edge_discrepancy (F.T n) q _ _
      (ArithmeticSystem.toDigitRing n (I.trZ s t q)) _ _ _ (F.tr_frame n s t q)).mpr eq
  unfold Carries
  rw [← level.deck.apply_symm_apply g, level.push, ← Torsor.pushSol_toRingHom, carry]

/-- Compare the two full frames before restricting any labels. Both
dock transports cancel, including on a repeated visit with a different
mark over the same point. Only the two issued shifts remain. -/
theorem carries_between (D D' : GL b.n ℤ_[2]) :
    Carries (b := b) (w := w) F level (between l h r)
      (deck (I.trZ o s (C.W.dock l) * D))⁻¹
      (deck (I.trZ o t (C.W.dock h) * D'))⁻¹
      (deck (D'⁻¹ * I.trZ o o r * D)) := by
  let M := I.trZ o s (C.W.dock l)
  let N := I.trZ o t (C.W.dock h)
  let q := between l h r
  have sq : I.trZ s t q * M = N * I.trZ o o r := by
    have back : X.tr s o (C.W.dock l.symm) * X.tr o s (C.W.dock l) = 1 := by
      rw [← X.tr_trans, ← Hall.dock_trans, Hall.dock_rfl, X.tr_refl]
    apply ArithmeticSystem.Integral.up_injective
    simp only [map_mul, M, N, q, between, ArithmeticSystem.Integral.up_trZ]
    rw [X.tr_trans s o t, X.tr_trans o o t, mul_assoc _ (X.tr s o _), back, mul_one]
  let u := (deck (M * D))⁻¹
  let v := (deck (N * D'))⁻¹
  let g := deck (D'⁻¹ * I.trZ o o r * D)
  have factor : g = v * deck (I.trZ s t q) * u⁻¹ := by
    have eq : (N * D')⁻¹ * I.trZ s t q * (M * D) = D'⁻¹ * I.trZ o o r * D := by
      rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc (I.trZ s t q), sq]
      group
    unfold g u v
    rw [inv_inv, ← map_inv, ← map_mul, ← map_mul, eq]
  exact carries_factor (b := b) (w := w) F level q u v g factor

end SeedEstimates.CuspRoute

namespace LegendreBlock.TateLanding.Actual

variable {H : Hall} {C : Cage H} {T : Type} [TopologicalSpace T]
    {P : MarkedLines T} {π : T → H.Pt} {hi : Complex.I ∈ H.E}
    {p : HallFrames.Placement C P (fun t => (π t).toRingHom)}
    {hc : C.cusp} (A : Actual hi p hc)

/-- The same weight-zero coefficient as the full integral input. -/
abbrev power (a : ℕ) := (Coeff.plus^[a]) (A.V.sym (2*a))

/-- The Betti form and the moving Hodge flag in the chosen marking. -/
def periodChart (a : ℕ) (B : MarkedBlock P (Fin (2*a+1))) : ArchChart B where
  B _ := (A.power a).B
  F x := (A.power a).flag (A.f.lift (p.mark x))

private theorem glass {g : ℂ → P.Y} {z : ℂ}
    (cont : ContinuousAt g z) (an : AnalyticAt ℂ (P.z ∘ g) z) :
    Glass (fun u => A.f.lift (p.mark (g u))) z := by
  refine ⟨A.f.lift.continuous.continuousAt.comp (p.mark.continuous.continuousAt.comp cont), ?_⟩
  intro f
  apply (line H.E).analyticAt (f := fun u => (line H.E).H.loc (A.f.lift (p.mark (g u)))) _ f
  rintro ⟨⟩
  refine ((analyticAt_const (v := Complex.I)).mul an).congr (Eventually.of_forall fun u => ?_)
  change Complex.I * P.z (g u) = (line H.E).H.eval (A.f.lift (p.mark (g u))) ((line H.E).X ())
  rw [A.f.eval_lift, RingHom.comp_apply, A.projection, map_mul]
  let i : H.E := ⟨Complex.I, hi⟩
  exact congrArg₂ (· * ·) ((C.W.loc (p.mark (g u))).commutes i).symm (p.val (g u)).symm

private theorem plays (a : ℕ) (B : MarkedBlock P (Fin (2*a+1)))
    (good : (A.power a).Good) (weight : (A.power a).w = 0)
    (betti : ∀ x y q, GeneralLinearGroup.map (algebraMap ℤ ℚ) (B.change x y q) =
      ((A.power a).toArithmeticSystem.pull A.f).shift (p.mark x) (p.mark y) (p.mark_eq x y q))
    (tones : ∀ x ∈ P.landing, ∀ hot (i : (B.bell hot).Name),
      Tone hot ((A.periodChart a B).F x) (fun j => ((B.bell hot).note i x j : ℂ)))
    {N : ℕ} (hN : (A.power a).B.L ≤ N) : (A.periodChart a B).Plays N := by
  let W := A.power a
  let y (x : P.Y) := A.f.lift (p.mark x)
  have turn (x z : P.Y) (q : P.co x = P.co z) :
      B.turn x z q =
        (W.shift (y x) (y z) (A.f.overlaps (p.mark_eq x z q))).val.map (algebraMap ℚ ℂ) := by
    have eq : GeneralLinearGroup.map (algebraMap ℤ ℚ) (B.change x z q) =
        W.shift (y x) (y z) (A.f.overlaps (p.mark_eq x z q)) := betti x z q
    rw [← eq]
    ext i j
    change (Int.castRingHom ℂ) _ = algebraMap ℚ ℂ (algebraMap ℤ ℚ _)
    simp
  refine ⟨?_, ?_, IsLocallyConstant.const _, ?_, ?_, ?_, tones⟩
  · intro x
    have h := good.anti (y x)
    rw [weight] at h
    exact h
  · intro x
    have h := (good.anti (y x)).1
    exact FlagInterpolation.Fits.mono ⟨h.anti, h.top, h.bot⟩ hN
  · intro x z q
    rw [turn]
    exact good.sound.isom _ _ _
  · intro x z q
    rw [turn]
    change W.flag (y z) = push _ (W.flag (y x))
    rw [Coeff.flag, Coeff.flag, good.P_eq _ _ (A.f.overlaps (p.mark_eq x z q)),
      Units.val_mul, push_mul] <;> rfl
  · intro g z cont _ an
    exact good.horizontal (A.glass cont an)

/-- Choose the CM generators before the level, table, pitch and angles.
The column bound for a booked excursion is for the same block which
plays on the measured line. -/
theorem booked_visits (a : ℕ) :
    ∃ B : MarkedBlock P (Fin (2*a+1)),
      (∀ N, (A.power a).B.L ≤ N → (A.periodChart a B).Plays N) ∧
      ∀ (K : Region) {w : CuspRoute Unit}
        (F : ArithmeticSystem.TorsorFrame (powerIntegral A.spec A.f a))
        {n : ℕ} (level : TableLevel w.M C (F.T n)) (size : K.len ≤ n)
        {Z : Type} (c : ShearRoutes B.gen Z)
        (o : ExcursionOrder (fun i => (c.line i).n) w.r.n)
        (Q : Pool) (S : Bool → ℝ) (N d : ℕ),
      w.Stops → level.base '' (w.S.C.holes : Set w.S.A) = (C.holes : Set H.A) →
      ∃ col, Prescribed (b := fullBand a K) (w := w)
        F level size p (A.periodChart a B) c o Q S N d col := by
  obtain ⟨good, weight, -, -, B, shift, move, tones⟩ := A.powers a
  have betti (x y : P.Y) (q : P.co x = P.co y) := shift x y q (p.mark_eq x y q)
  refine ⟨B, fun _ hN => A.plays a B good weight betti tones hN, ?_⟩
  intro K w F n level size Z c o Q S N d st holes
  exact prescribed_columns (b := fullBand a K) (w := w)
    F level size p (A.periodChart a B) c o Q S N d betti move st holes

variable [Current] (x : H.Pt) (ray : MarkedRay C.W (CuspLine.edge C hc) x.toRingHom)

/-- Fix one split quotient for all exponents. Restore before the change
of marking or after it. On the same table as the visits, conjugate the
arithmetic return by the two prescribed lifts. No sheet action or
matrix comparison is assumed on the intervening edge. -/
theorem registered :
    ∃ (U : GL Ix ℚ) (S : IntegralCusp
      (⟨ray, U⟩ : CurveAnchor.Corrected (CuspLine.edge C hc) Ix x)
      (A.spec.good.integral.pull A.f)),
    ∀ {J : FI} (a : J.α → ℕ) {K : J.α → Region} {L : Region}
      (len : ∀ j, (K j).len = L.len) {s t : J.α → T}
      (α : ∀ j, HyperbolicMarking P (s j)) (β : ∀ j, HyperbolicMarking P (t j))
      (l : ∀ j, C.W.loc (ray.lift 1) = C.W.loc (p.mark (α j).atMark))
      (h : ∀ j, C.W.loc (ray.lift 1) = C.W.loc (p.mark (β j).atMark)),
    let src := IntegralCusp.project A.spec A.f S a len l
    let dst := IntegralCusp.project A.spec A.f S a len h
    let left := restore A.spec A.f S a len l
    let right := restore A.spec A.f S a len h
    let changeMark := IntegralCusp.move A.spec A.f a (K := K)
      (fun j => p.mark (α j).atMark) (fun j => p.mark (β j).atMark)
      (fun j => C.W.dock ((l j).symm.trans (h j)))
    src.comp left = AddMonoidHom.id _ ∧ dst.comp right = AddMonoidHom.id _ ∧
    (∀ z, dst (changeMark z) = src z) ∧ (∀ z, changeMark (left z) = right z) ∧
    ∀ (r : H.Route x x) (j : J.α) (B : MarkedBlock P (Fin (2*a j+1)))
      {w : CuspRoute Unit} (F : ArithmeticSystem.TorsorFrame (powerIntegral A.spec A.f (a j)))
      {n : ℕ} (level : TableLevel w.M C (F.T n)) (size : (K j).len ≤ n)
      (pos : Fin (2*a j+1) ↪ Fin w.r.n)
      (col : Fin (2*a j+1) → Fin (2*a j+1) → Word (K j))
      (inside : ∀ i, (pos i).succ ≠ Fin.last w.r.n)
      (D D' : GL (Fin (2*a j+1)) ℤ_[2]),
    let I := powerIntegral A.spec A.f (a j)
    let E := A.periodChart (a j) B
    let b := fullBand (a j) (K j)
    let start := visitGrade (b := b) E (α j)
      (I.trZ (ray.lift 1) (p.mark (α j).atMark) (C.W.dock (l j))) D
    let stop := visitGrade (b := b) E (β j)
      (I.trZ (ray.lift 1) (p.mark (β j).atMark) (C.W.dock (h j))) D'
    let table := sheetTable (b := b) (w := w) F level size pos col
    let rows := Rows.ofTable (w := w) table inside
    let g := onLevel (b := b) (w := w) F level
      (D'⁻¹ * I.trZ (ray.lift 1) (ray.lift 1) (ray.up ray r) * D)
    let inc := (PairedData.pi (family a K)).tr (Band.regionWire L J)
    ∀ y, rows.main g ((((HodgeState.labels start (K j)).toEquiv : Equiv.Perm b.X)⁻¹)
      (inc src y j)) = (((HodgeState.labels stop (K j)).toEquiv : Equiv.Perm b.X)⁻¹)
        (inc dst (weights a (H.chi 2 r).val y) j) := by
  obtain ⟨U, S, booked⟩ := A.booked x ray
  refine ⟨U, S, ?_⟩
  intro J a K L len s t α β l h src dst left right changeMark
  obtain ⟨split, read⟩ := booked a len l h
  obtain ⟨proj, lift⟩ := project_dock A.spec A.f S a len l h
  refine ⟨split, (booked a len h l).1, proj, lift, ?_⟩
  intro r j B w F n level size pos col inside D D' I E b start stop table rows g inc y
  have edge := carries_between (b := b) (w := w) F level (l j) (h j) (ray.up ray r) D D'
  have act := read r j (w := w) F level size pos col inside _ _ _ edge y
  unfold start stop
  rw [visitGrade_labels (b := b) (w := w) F level size E (α j) pos col,
    visitGrade_labels (b := b) (w := w) F level size E (β j) pos col]
  simp only [map_inv] at act
  exact act

end LegendreBlock.TateLanding.Actual
end SectionConjecture.LogBound
end
