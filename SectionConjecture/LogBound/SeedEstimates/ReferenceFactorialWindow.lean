import SectionConjecture.LogBound.SeedEstimates.RegisteredWindow
import SectionConjecture.LogBound.SeedEstimates.FactorialPair

/-!
# Use the same registered window for both factorial readings

The pointwise tests on the enlarged compact set apply to the lifted tape.
The moving bound is uniform over all bands and both scalar index sets.
The cap in this statement is the one to pass to DisplayColumns.factorial_band.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags Function
open SeedCategory FlagRealization SAV AV Vertical TorusCharts MarkedWires
open FlagInterpolation (std)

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

open JointPlan.Centres.Restriction JointPlan.Centres.Restriction.Basis

set_option maxHeartbeats 400000 in
/-- The rational flag used in the issued pattern is preserved by each
local change of paths. Its integer weights are twice the moving markers. -/
theorem PreparedTilt.path_weight {c : PreparedTilt q}
    (b : c.cols.u.Basis) (forgotten : c.cols.u.forgotten.α → ℝ)
    (down : ∀ i j, b.moving i j ≠ 0 → c.cols.marker i ≤ Sum.elim forgotten movingWeight j)
    (back : ∀ j i, b.project j i ≠ 0 → Sum.elim forgotten movingWeight j ≤ c.cols.marker i)
    (z₀ : Fin h → ℤ) :
    c.cols.cold.live.root.weight.map
        ((b.pathChange (translateGL d z₀)).val.map (Int.castRingHom ℚ)) =
      FlagInterpolation.std (-c.wt) := by
  let g := b.pathChange (translateGL d z₀)
  have low := b.pathChange_weights (translateGL d z₀) down back (translateGL_degree d z₀)
  rw [c.weight]
  change FlagInterpolation.push (g.val.map (Int.castRingHom ℚ)) (FlagInterpolation.std (-c.wt)) = _
  refine FlagInterpolation.Maps.push_eq (FlagInterpolation.maps_std.mpr ?_)
    (GeneralLinearGroup.map (Int.castRingHom ℚ) g).isUnit
  intro i j hij
  rw [Matrix.map_apply]
  suffices g.val i j = 0 by rw [this, map_zero]
  by_contra nz
  have hh := low i j nz
  rw [c.marker, c.marker] at hh
  have le : c.wt i ≤ c.wt j := by
    have le' : (c.wt i : ℝ) ≤ c.wt j := by linarith
    exact_mod_cast le'
  simp only [Pi.neg_apply] at hij
  omega

set_option maxHeartbeats 400000 in
theorem PreparedTilt.RegisteredAt.factorial_window
    {o : D.1.Mark} {a : PreparedTilt q} {f : Pass D.1 Z.X.H}
    (ready : PreparedTilt.RegisteredAt.{z,v,v'} (P := P) (B := B) (Z := Z) a ι₀ c closed
      π onto x o f) :
    let l := a.cols.cold.live
    ∃ (W : Set D.1.Mark) (m m' : l.root.n.α → ℤ),
      W.Nonempty ∧ IsCompact W ∧ JetChart.LegsOn (P := P) c l π onto ι₀ m m' W ∧
      (∀ y ∈ insert o W, D.1.eval y x ≠ 0) ∧
      ∀ tests : Set D.1.A, tests.Finite →
      ∃ (cap mref : ℕ) (r : Z.X.H.A), mref ≤ cap ∧ f.Inlet r ∧ HomeOn Z r ∧
      ∃ win : (l.table π onto).Window l.plan,
        win.W = {p | p.y ∈ insert o W} ∧ win.b = 1 ∧ win.Specializes ∧ win.SourceGoal ∧
        LivePlan.IssuedOn.{z,v,v'} (B := B) (Z := Z) l (insert o W) win a.wt cap mref f r tests ∧
        (∀ (b : a.cols.u.Basis) (forgotten : a.cols.u.forgotten.α → ℝ),
          (∀ i j, b.moving i j ≠ 0 → a.cols.marker i ≤ Sum.elim forgotten movingWeight j) →
          (∀ j i, b.project j i ≠ 0 → Sum.elim forgotten movingWeight j ≤ a.cols.marker i) →
          ∀ z₀ : Fin h → ℤ,
            LivePlan.IssuedOn.{z,v,v'} (B := B) (Z := Z) l (insert o W)
              (win.rebase (b.pathGL (translateGL d z₀))) a.wt cap mref f r tests) ∧
        (∀ y ∈ insert o W, D.1.eval y (c.logGate closed) ≠ 0) ∧
        (∀ v : EmbeddingReturn D.1, v.y ∈ insert o W →
          q.evaluate (D.1.eval v.y) = (c.target (D.1.eval v.y)).shift (R : ℤ)) ∧
        ∀ (b : a.cols.u.Basis) (forgotten : a.cols.u.forgotten.α → ℝ),
          ∃ C : ℝ, 1 ≤ C ∧ ∀ (band : CentralBand) (V₀ G₀ : FI),
            let side := a.cols.side (band := band) b forgotten (band.neutralPolynomial h)
            ∀ pb pa : EmbeddingReturn D.1, pb.y ∈ insert o W → pa.y ∈ insert o W →
              pb ∈ win.W ∧ pa ∈ win.W ∧ Bare.Window.KernelRanks side win win pb pa ∧
              (∀ Q : BlockBases (FactorialColumns.systems V₀ G₀ a.cols.W h d R),
                win.Lands pb Q.moving.tape Q.dormantMoving.tape →
                  side.MovingSimultaneous Q.moving C ∧ side.MovingSimultaneous Q.dormantMoving C) ∧
              (∀ Q : BlockBases (FactorialColumns.systems V₀ G₀ a.cols.W h d R),
                win.Lands pa Q.moving.tape Q.dormantMoving.tape →
                  side.MovingSimultaneous Q.moving C ∧ side.MovingSimultaneous Q.dormantMoving C) := by
  intro l
  obtain ⟨W, m, m', ne, comp, legs, reg, issue⟩ := ready.window
  refine ⟨W, m, m', ne, comp, legs, reg, ?_⟩
  intro tests finite
  obtain ⟨cap, mref, r, le, inlet, home, win, hw, hb, spec, source, issued, changes, read, _⟩ :=
    issue tests finite
  have mem (v : EmbeddingReturn D.1) (hv : v.y ∈ insert o W) : v ∈ win.W := by
    rw [hw]
    exact hv
  refine ⟨cap, mref, r, le, inlet, home, win, hw, hb, spec, source, issued, ?_, ?_,
    fun v hv => (read v (mem v hv)).2, ?_⟩
  · intro b forgotten down back z₀
    exact changes (b.pathChange (translateGL d z₀)) (PreparedTilt.path_weight (c := a) b forgotten down back z₀)
  · intro y hy
    let v : EmbeddingReturn D.1 := ⟨y, y, RingHom.id _, rfl⟩
    exact (read v (mem v hy)).1
  · intro b forgotten
    exact a.cols.factorial_pair b forgotten π onto ready.1
      ⟨o, Set.mem_insert _ _⟩ (comp.insert o) reg win hw hb

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
