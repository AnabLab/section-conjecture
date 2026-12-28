import SectionConjecture.LogBound.SeedEstimates.IssuedLegs

/-!
# Read the reference and both legs on one issued chart

For each finite test family use the cap and inlet belonging to that
family. The base reading and all weight-preserving changes use the
same window on the compact set enlarged by the chosen reference.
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

set_option maxHeartbeats 400000 in
theorem PreparedTilt.RegisteredAt.window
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
        (∀ basis : GL l.root.n.α ℤ,
          l.root.weight.map (basis.val.map (Int.castRingHom ℚ)) = std (-a.wt) →
          LivePlan.IssuedOn.{z,v,v'} (B := B) (Z := Z) l (insert o W)
            { win with b := (GeneralLinearGroup.map (Int.castRingHom ℂ) basis :
              GL (l.table π onto).root.n.α ℂ) * win.b } a.wt cap mref f r tests) ∧
        (∀ p ∈ win.W, D.1.eval p.y (c.logGate closed) ≠ 0 ∧
          q.evaluate (D.1.eval p.y) = (c.target (D.1.eval p.y)).shift (R : ℤ)) ∧
        ∀ (b : a.cols.u.Basis) {band : CentralBand}
          (forgotten : a.cols.u.forgotten.α → ℝ)
          (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)
          (v w : EmbeddingReturn D.1), v ∈ win.W → w ∈ win.W →
          Bare.Window.KernelRanks (a.cols.side b forgotten poly) win win v w := by
  intro l
  obtain ⟨rank, W, m, m', ne, comp, legs, reg, issue⟩ := ready
  refine ⟨W, m, m', ne, comp, legs, fun y hy => (reg y hy).1, ?_⟩
  intro tests fin
  obtain ⟨cap, mref, r, le, inlet, home, _, _, _, _, _, land⟩ := issue tests fin
  obtain ⟨win, _, hw, hb, _, spec, source, read⟩ := land (insert o W)
    ⟨o, Set.mem_insert _ _⟩ (comp.insert o) (fun y hy => (reg y hy).1)
  have inside (p : EmbeddingReturn D.1) (hp : p ∈ win.W) : p.y ∈ insert o W := by
    rw [hw] at hp
    exact hp
  refine ⟨cap, mref, r, le, inlet, home, win, hw, hb, spec, source, ?_, read,
    fun p hp => (reg _ (inside p hp)).2, ?_⟩
  · have base := read 1 (by
      rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), ModuleFlag.map_one_mat]
      exact a.weight)
    have one : (GeneralLinearGroup.map (Int.castRingHom ℂ) (1 : GL l.root.n.α ℤ) :
        GL (l.table π onto).root.n.α ℂ) * win.b = win.b :=
      (congrArg (fun g : GL (l.table π onto).root.n.α ℂ => g * win.b)
        (_root_.map_one (GeneralLinearGroup.map (Int.castRingHom ℂ)))).trans (one_mul _)
    erw [one] at base
    exact base
  · intro b band forgotten poly v w hv hw
    exact rank.2.2 b forgotten poly π onto win win v w hb hb
      (reg _ (inside v hv)).1 (reg _ (inside w hw)).1 (band := band)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
