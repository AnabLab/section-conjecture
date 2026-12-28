import SectionConjecture.LogBound.SeedEstimates.IssuedLegs
import SectionConjecture.LogBound.AbelianPanel.OddReference

/-!
# One regular origin, one integral division convention and one display

The same translated panel supplies the arithmetic comparison and
the symmetric power used in the central restriction. The compact
leg estimates and issuance both use the original registered element.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags Function
open SeedCategory FlagRealization SAV AV Vertical TorusCharts
open AlgebraicGeometry GeometricFamilies AGp Cell AbelianPanel

attribute [local instance] Clarity.holds

universe z v v'

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D₀ : Desk K}
    {src D : Subtype (principal D₀)} {N : Generators src} {B : Tests N}
    {s : LivePlan (admissible src B.selection) D} {ι : Type} [Finite ι]
    {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Surjective π}
    {h d R : ℕ} {S : FlagData K h} {t : FrameData S d R}
    {data : SystemData} {j : Pass src.1 data.X.H}
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G₀ : SAV.AbVar k} {n₀ : ℕ} {V : Vertical.Family G₀ n₀} {O : OriginChart G₀}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {sec : V.Normalized O} {P : U.Pullback sec}
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    [Module.Free (Localization.Away P.d) (P.Cover A)]
    [Module.Finite (Localization.Away P.d) (P.Cover A)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover A)]

variable {c : JetChart t D.1} {ι₀ : D.1.A →+* A} {x : D.1.A}
    {closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l)}

variable {H : Hall} {G : AGp (Sp H.E)} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))} {n : ℕ}
    {m : G.Mark (AbelianPanel.base H) (Fin h)}
    {L : C(H.Mark, E.total.Lie (AbelianPanel.base H))}
    [ExpTheory] [PreconnectedSpace (G.pt (AbelianPanel.base H))]
    {r : Pass D.1 H} {X : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}
    {Q : Panel 2 H (Unit ⊕ Fin h)}
    {units : Fin h → H.Aˣ} {logs : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ i v, Complex.exp (logs i v) = H.eval v (units i)}

set_option maxHeartbeats 400000 in
/-- The regularity and torsion assumptions are the pointwise outputs
of `JetChart.regular_origin_marks`. The final `RegisteredAt` includes
the full path lifts, ranks, jet comparison and all later issued windows. -/
theorem LivePlan.GateAt.reference_display_sized
    (gate : LivePlan.GateAt.{z,v} (P := P) (B := B) s
      ((tilt (jetSum (R := R) X W) R).pull r) c closed π onto ι₀ x)
    (good : data.X.Good) (share : SharedReturns N data j) (hj : j.Principal) (iD : src ≤ D)
    (raw : Standard E Z m.betti L) (hg : G.AbVar) (hu : E.Universal) (hm : m.Integral)
    (hL : ∀ y, E.total.exp (AbelianPanel.base H) (L y) = atMark E.total Z y)
    (lat : raw.F.m.Lattice) (integral : raw.F.P.toArithmeticSystem.Integral)
    (hc : ∀ a, pullN 1 (extensionMap E Z) (raw.F.c (.inr a)) =
      relativeInvariant (raw.b.coord a) Z)
    (rawPow : PolynomialPower raw.F.P d X) (torus : PolynomialPower Q (R - 1) W)
    (boundary : CommonBoundary hz Q)
    (o : D.1.Mark) (ho : D.1.eval o x ≠ 0) (hn : Odd n)
    (torsion : n • E.total.exp (AbelianPanel.base H) (L (r.lift o)) = 0) :
    let L₀ := L (r.lift o)
    let h₀ := torsion_lattice E hn.pos torsion
    ∃ (newPanel : Standard E Z m.betti (subtractOrigin E L L₀))
      (u : newPanel.F.P.Map raw.F.P) (num : Fin h → ℤ)
      (hA : newPanel.F.P.toArithmeticSystem.Integral),
      newPanel.b = raw.b ∧ newPanel.d = raw.d ∧ newPanel.Ω = raw.Ω ∧
      newPanel.support = raw.support ∧ newPanel.F.c = raw.F.c ∧
      u.dR = 1 ∧ u.β = bettiTranslation (bettiOffset E hg m.betti L₀ h₀) ∧
      n • L₀ = (E.liftZ (AbelianPanel.base H) (m.int hm num)).val ∧
      (∀ i, (n : ℚ) * bettiOffset E hg m.betti L₀ h₀ i = (num i : ℚ)) ∧
      ShiftedDivisionComparison E Z hg m hm L hL num hn hA ∧
      ∃ X', PolynomialPower newPanel.F.P d X' ∧
        ∃ (q : CentralPlan (admissible src B.selection) D
            ((tilt (jetSum (R := R) X' W) R).pull r) (shiftedFlag S d R) s)
          (a : PreparedTilt q),
          PreparedTilt.RegisteredAt.{z,v,v'} (P := P) (B := B) (Z := data) a ι₀ c closed
            π onto x o (j.comp (Desk.arrow (show src.1 ≤ D.1 from iD))) ∧
          a.cols.W = FI.of (Fin (Fintype.card s.root.n.α)) := by
  intro L₀ h₀
  obtain ⟨newPanel, u, num, hA, eb, ed, eΩ, support, ec, dr, bt, lift, clear, shifted⟩ :=
    raw.odd_reference hg hu hm hL lat integral hc L₀ hn torsion
  have fixed (v : H.Mark) (j : Unit ⊕ Fin h) :
      (newPanel.F.P.P v).val j (.inl ()) = if j = .inl () then 1 else 0 := by
    rw [newPanel.row]
    rcases j with ⟨⟩ | j <;> simp
  obtain ⟨X', pow, q, a, ev, rank, size⟩ := s.prepare_rebased_sized (r := r) c x gate.ranks
    rawPow torus boundary u dr fixed hA newPanel.weight
  exact ⟨newPanel, u, num, hA, eb, ed, eΩ, support, ec, dr, bt, lift, clear, shifted,
    X', pow, q, a, gate.issue good share hj iD o ho a ev rank, size⟩

set_option maxHeartbeats 400000 in
/-- Forget the chosen register size. -/
theorem LivePlan.GateAt.reference_display
    (gate : LivePlan.GateAt.{z,v} (P := P) (B := B) s
      ((tilt (jetSum (R := R) X W) R).pull r) c closed π onto ι₀ x)
    (good : data.X.Good) (share : SharedReturns N data j) (hj : j.Principal) (iD : src ≤ D)
    (raw : Standard E Z m.betti L) (hg : G.AbVar) (hu : E.Universal) (hm : m.Integral)
    (hL : ∀ y, E.total.exp (AbelianPanel.base H) (L y) = atMark E.total Z y)
    (lat : raw.F.m.Lattice) (integral : raw.F.P.toArithmeticSystem.Integral)
    (hc : ∀ a, pullN 1 (extensionMap E Z) (raw.F.c (.inr a)) =
      relativeInvariant (raw.b.coord a) Z)
    (rawPow : PolynomialPower raw.F.P d X) (torus : PolynomialPower Q (R - 1) W)
    (boundary : CommonBoundary hz Q)
    (o : D.1.Mark) (ho : D.1.eval o x ≠ 0) (hn : Odd n)
    (torsion : n • E.total.exp (AbelianPanel.base H) (L (r.lift o)) = 0) :
    let L₀ := L (r.lift o)
    let h₀ := torsion_lattice E hn.pos torsion
    ∃ (newPanel : Standard E Z m.betti (subtractOrigin E L L₀))
      (u : newPanel.F.P.Map raw.F.P) (num : Fin h → ℤ)
      (hA : newPanel.F.P.toArithmeticSystem.Integral),
      newPanel.b = raw.b ∧ newPanel.d = raw.d ∧ newPanel.Ω = raw.Ω ∧
      newPanel.support = raw.support ∧ newPanel.F.c = raw.F.c ∧
      u.dR = 1 ∧ u.β = bettiTranslation (bettiOffset E hg m.betti L₀ h₀) ∧
      n • L₀ = (E.liftZ (AbelianPanel.base H) (m.int hm num)).val ∧
      (∀ i, (n : ℚ) * bettiOffset E hg m.betti L₀ h₀ i = (num i : ℚ)) ∧
      ShiftedDivisionComparison E Z hg m hm L hL num hn hA ∧
      ∃ X', PolynomialPower newPanel.F.P d X' ∧
        ∃ (q : CentralPlan (admissible src B.selection) D
            ((tilt (jetSum (R := R) X' W) R).pull r) (shiftedFlag S d R) s)
          (a : PreparedTilt q),
          PreparedTilt.RegisteredAt.{z,v,v'} (P := P) (B := B) (Z := data) a ι₀ c closed
            π onto x o (j.comp (Desk.arrow (show src.1 ≤ D.1 from iD))) := by
  intro L₀ h₀
  obtain ⟨newPanel, u, num, hA, eb, ed, eΩ, support, ec, dr, bt, lift, clear, shifted,
      X', pow, q, a, ready, _⟩ :=
    LivePlan.GateAt.reference_display_sized.{z,v,v'} gate good share hj iD raw hg hu hm
      hL lat integral hc rawPow torus boundary o ho hn torsion
  exact ⟨newPanel, u, num, hA, eb, ed, eΩ, support, ec, dr, bt, lift, clear, shifted,
    X', pow, q, a, ready⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
