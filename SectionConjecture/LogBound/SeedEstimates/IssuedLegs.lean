import SectionConjecture.LogBound.SeedEstimates.RegisteredGate
import SectionConjecture.LogBound.SeedEstimates.IssuedAt

/-!
# The issued display and both lifted legs on the registered desk

The reference mark and the compact set of actual paths fit in a single
issued window. Frame estimates are required only along the paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags Function
open SeedCategory FlagRealization SAV AV Vertical TorusCharts

attribute [local instance] Clarity.holds

universe z v v'

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D₀ : Desk K}
    {src D : Subtype (principal D₀)} {N : Generators src} {B : Tests N}
    {s : LivePlan (admissible src B.selection) D} {ι : Type} [Finite ι]
    {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Surjective π}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}
    {Y Y' : Panel 2 D.1 (PeriodFlags.Ix h d R)}
    {q : CentralPlan (admissible src B.selection) D Y' (shiftedFlag H d R) s}
    {Z : SystemData} {j : Pass src.1 Z.X.H}
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {V : Vertical.Family G n} {O : OriginChart G}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {sec : V.Normalized O} {P : U.Pullback sec}
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    [Module.Free (Localization.Away P.d) (P.Cover A)]
    [Module.Finite (Localization.Away P.d) (P.Cover A)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover A)]

variable {c : JetChart t D.1} {ι₀ : D.1.A →+* A} {x : D.1.A}
    {closed : ∀ i j l, H.δ i (H.dlog (H.δ j) l) = H.δ j (H.dlog (H.δ i) l)}

/-- The complete window data needed before choosing any compact sample,
with the exact mark used in the change of origin retained. -/
def PreparedTilt.RegisteredAt (a : PreparedTilt q)
    (ι₀ : D.1.A →+* A) (c : JetChart t D.1)
    (closed : ∀ i j l, H.δ i (H.dlog (H.δ j) l) = H.δ j (H.dlog (H.δ i) l))
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (x : D.1.A) (o : D.1.Mark) (f : Pass D.1 Z.X.H) : Prop :=
  a.cols.RankedAt x ∧
  ∃ (W : Set D.1.Mark) (m m' : a.cols.cold.live.root.n.α → ℤ),
    W.Nonempty ∧ IsCompact W ∧
    JetChart.LegsOn (P := P) c a.cols.cold.live π onto ι₀ m m' W ∧
    (∀ y ∈ insert o W, D.1.eval y x ≠ 0 ∧ D.1.eval y (c.logGate closed) ≠ 0 ∧
      q.evaluate (D.1.eval y) = (c.target (D.1.eval y)).shift (R : ℤ)) ∧
    ∀ tests : Set D.1.A, tests.Finite →
      LivePlan.PathDisplayAt.{z,v,v'} (B := B) (Z := Z) a.cols.cold.live π onto a.wt f tests x

set_option maxHeartbeats 400000 in
theorem LivePlan.GateAt.issue
    (gate : LivePlan.GateAt.{z,v} (P := P) (B := B) s Y c closed π onto ι₀ x)
    (good : Z.X.Good) (share : SharedReturns N Z j) (hj : j.Principal) (iD : src ≤ D)
    (o : D.1.Mark) (ho : D.1.eval o x ≠ 0)
    (a : PreparedTilt q)
    (ev : ∀ {L : Type} [Field L] (φ : D.1.A →+* L), φ x ≠ 0 →
      q.evaluate φ = (c.target φ).shift (R : ℤ))
    (rank : a.cols.RankedAt x) :
    PreparedTilt.RegisteredAt.{z,v,v'} (B := B) (Z := Z) (P := P) a ι₀ c closed π onto x o
      (j.comp (Desk.arrow (show src.1 ≤ D.1 from iD))) := by
  let _ : HodgeMetric.Rules := HodgeMetric.rules
  obtain ⟨m, m', legs⟩ := gate.legs
  obtain ⟨W, hw, hc, reg, paths⟩ := c.compact_legs (P := P) (B := B)
    (a.cols.cold.lifted_legs (P := P) (B := B) legs) gate.unit gate.place
  refine ⟨rank, W, m ∘ a.cols.cold.numbering.symm, m' ∘ a.cols.cold.numbering.symm,
    hw, hc, paths, ?_, ?_⟩
  · intro y hy
    have h : D.1.eval y x ≠ 0 := by
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ho
      · exact reg y hy
    exact ⟨h, gate.log y h, ev _ h⟩
  · intro tests fin
    exact LivePlan.issued_paths_at.{z,v,v'} (B := B) a.cols.cold.live π onto
      good share hj iD tests fin a.wt (a.cols.cold.landing_at (B := B) gate.landing)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
