import SectionConjecture.LogBound.JointPlan.Centres.MovingRanks
import SectionConjecture.LogBound.SeedEstimates.DisplayReadings
import SectionConjecture.LogBound.SeedEstimates.WindowBlocks

/-!
# Uniform simultaneous moving frames on a marked slice

Only the two original tapes are used. The source of the active and
dormant equations is the same rational read in the adjusted columns.
Rank comparisons at the kernel suffice for all preliminary stages.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres JointPlan.Centres.WireSide MarkedWires Matrix
open FlagInterpolation (push push_mul push_one)

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D Y F s} (a : DisplayColumns p) (b : a.u.Basis)
    {band : CentralBand} (forgotten : a.u.forgotten.α → ℝ)
    (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    {J : Ranks.Hodge h d R} {S S' : MarkedWires.Shape}
    {A : HodgeData S J} {A' : HodgeData S' J} {arc arc' : Bool}
    {loc : Location A arc} {loc' : Location A' arc'}
    {E : Extension loc} {E' : Extension loc'}

namespace DisplayColumns

local notation "side₀" => DisplayColumns.side a b forgotten poly
local notation "Win" => Bare.Window (a.cold.live.table π onto) a.cold.live.plan

set_option maxHeartbeats 400000 in
/-- Read the chosen tapes themselves. No scalar frames or adapted replacements
are needed to evaluate the ranks at this stage. -/
theorem moving_readings_of_lands (w : Win) (v : EmbeddingReturn D.1)
    (L M : BlockFrame a.W.α) (hb : w.b = 1) (land : w.Lands v L.tape M.tape)
    (read : p.ReadsAt v E) :
    (∀ r P' D', (∃ z, b.movingVector z P' D' ∈ L.tape r) ↔ E.movingActive r P' D') ∧
    (∀ r P' D', (∃ z, b.movingVector z P' D' ∈ M.tape r) ↔ E.movingDormant r P' D') := by
  have eqL : L.tape = push (a.cold.live.root.shot v).P.val
      (a.cold.live.root.flag ℂ (D.1.eval v.y)).sp := by
    rw [land.active, hb, Units.val_one, one_mul] <;> rfl
  have eqM : M.tape = quiescent (a.cold.live.root.shot v).H := by
    rw [land.dormant, hb, Units.val_one, push_one] <;> rfl
  have act : p.read.Carries (push ((a.a.rationalColumns a.b).map (algebraMap ℚ ℂ)) L.tape)
      (push (Y.P v.y).val (p.evaluate (D.1.eval v.y))) := by
    rw [eqL, a.cold.active v, ← push_mul, ← Matrix.map_mul, a.cold.right,
      Matrix.map_one _ (map_zero _) (map_one _), push_one]
    exact p.active v
  have dorm : p.read.Carries (push ((a.a.rationalColumns a.b).map (algebraMap ℚ ℂ)) M.tape)
      (quiescent (v.shot Y).H) := by
    rw [eqM, a.cold.dormant v, ← push_mul, ← Matrix.map_mul, a.cold.right,
      Matrix.map_one _ (map_zero _) (map_one _), push_one,
      PointComparison.H, PointComparison.H, quiescent_mu, quiescent_mu]
    exact p.dormant v
  exact ⟨fun r P' D' => (a.moving_read b act r P' D').trans (read r P' D').1,
    fun r P' D' => (a.moving_read b dorm r P' D').trans (read r P' D').2⟩

set_option maxHeartbeats 400000 in
/-- The rank input on two windows from the kernel comparison on the common open. -/
theorem window_movingRanks (wb wa : Win) (v w : EmbeddingReturn D.1)
    (L M L' M' : BlockFrame a.W.α) (hb : wb.b = 1) (ha : wa.b = 1)
    (lb : wb.Lands v L.tape M.tape) (la : wa.Lands w L'.tape M'.tape)
    (read : p.ReadsAt v E) (read' : p.ReadsAt w E')
    (ranks : Bare.Window.KernelRanks side₀ wb wa v w) :
    ∀ r q : ℤ, 1 ≤ q → q ≤ 4 →
      (side₀).movingIntersection L r q = (side₀).movingIntersection L' r q ∧
      (side₀).movingIntersection M r q = (side₀).movingIntersection M' r q := by
  obtain ⟨hL, hM⟩ := a.moving_readings_of_lands b π onto wb v L M hb lb read
  obtain ⟨hL', hM'⟩ := a.moving_readings_of_lands b π onto wa w L' M' ha la read'
  have hk (r : ℤ) : Module.finrank ℂ ((side₀).forgottenTape L r) =
      Module.finrank ℂ ((side₀).forgottenTape L' r) := by
    change (side₀).kernelRank L.tape r = (side₀).kernelRank L'.tape r
    rw [lb.active, la.active]
    exact ranks.active r
  have hk' (r : ℤ) : Module.finrank ℂ ((side₀).forgottenTape M r) =
      Module.finrank ℂ ((side₀).forgottenTape M' r) := by
    change (side₀).kernelRank M.tape r = (side₀).kernelRank M'.tape r
    rw [lb.dormant, la.dormant]
    exact ranks.dormant r
  intro r q lo hi
  exact ⟨(side₀).movingIntersection_active_eq (F := L) (G := L')
    (E := E) (E' := E') hL hL' hk r q lo hi,
    (side₀).movingIntersection_dormant_eq (F := M) (G := M')
    (E := E) (E' := E') hM hM' hk' r q lo hi⟩

set_option maxHeartbeats 400000 in
/-- The extension can vary arbitrarily with the return. Only the ordinary
frame matrices must be continuous on this compact slice. -/
theorem compact_movingBounds {T : Type} [TopologicalSpace T]
    (C : Set T) (hc : IsCompact C) (w : Win) (hb : w.b = 1)
    (v : T → EmbeddingReturn D.1) (L M : T → BlockFrame a.W.α)
    (cL : ContinuousOn (fun x => (L x).mat) C) (cM : ContinuousOn (fun x => (M x).mat) C)
    (deg : ∀ x ∈ C, ∀ y ∈ C, (L y).degree = (L x).degree ∧ (M y).degree = (M x).degree)
    (land : ∀ x ∈ C, w.Lands (v x) (L x).tape (M x).tape)
    (read : ∀ x ∈ C, ∃ (A₀ : HodgeData S J) (u : Bool) (b₀ : Location A₀ u)
      (E₀ : Extension b₀), p.ReadsAt (v x) E₀)
    (ranks : ∀ x ∈ C, ∀ y ∈ C, Bare.Window.KernelRanks side₀ w w (v x) (v y)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ C,
      (side₀).MovingSimultaneous (L x) B ∧ (side₀).MovingSimultaneous (M x) B := by
  have compare (x) (hx : x ∈ C) (y) (hy : y ∈ C) (r q : ℤ) (lo : 1 ≤ q) (hi : q ≤ 4) :
      (side₀).movingIntersection (L x) r q = (side₀).movingIntersection (L y) r q ∧
      (side₀).movingIntersection (M x) r q = (side₀).movingIntersection (M y) r q := by
    obtain ⟨_, _, _, E₁, h₁⟩ := read x hx
    obtain ⟨_, _, _, E₂, h₂⟩ := read y hy
    exact a.window_movingRanks b forgotten poly π onto w w (v x) (v y) (L x) (M x) (L y) (M y)
      hb hb (land x hx) (land y hy) h₁ h₂ (ranks x hx y hy) r q lo hi
  obtain ⟨B, hB, u⟩ := (side₀).compact_movingSimultaneous_of_degrees L C hc cL
    (fun x hx y hy => (deg x hx y hy).1)
    (fun x hx y hy i q lo hi => (compare x hx y hy ((L x).degree i) q lo hi).1)
  obtain ⟨B', _, u'⟩ := (side₀).compact_movingSimultaneous_of_degrees M C hc cM
    (fun x hx y hy => (deg x hx y hy).2)
    (fun x hx y hy i q lo hi => (compare x hx y hy ((M x).degree i) q lo hi).2)
  exact ⟨max B B', hB.trans (le_max_left _ _), fun x hx =>
    ⟨(u x hx).mono (le_max_left _ _), (u' x hx).mono (le_max_right _ _)⟩⟩

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
