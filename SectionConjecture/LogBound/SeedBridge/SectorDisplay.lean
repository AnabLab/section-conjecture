import SectionConjecture.LogBound.SeedBridge.MarkedDisplays

/-!
# The marked display used by the register of a stage

Trmark 45–62 and trlist 1–36. The five readings use the same moving
presentation. Apply `marked_sector_displays` at this degree and order
before choosing a desk or any centre. Keep the two polynomial panels,
the original jet frame and the issued cold display on this desk.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection Period
open SeedEstimates.CircleSeed.GeometricTree Ordinary PeriodFlags Filter
open SeedCategory FormalFlags FlagInterpolation KummerPanel PlaneAnchor

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D : Desk K} {h : ℕ}

/-- Use `curve.system`, its original identity map, the marked flag data,
the relative panel on the desk and the common boundary panel, in order. -/
structure MarkedSource (D : Desk K) (h : ℕ) where
  Z : SystemData
  home : Pass D Z.X.H
  T : FlagData K h
  relative : Panel 2 D (Unit ⊕ Fin h)
  boundary : Panel 2 D (Unit ⊕ Fin h)

abbrev initialDesk (D : Desk K) : Subtype (principal D) := ⟨D, principal.self D⟩

variable {N : Generators (initialDesk D)} (B : Tests N)
    (S : MarkedSource D h) (a R : ℕ)

/-- One live plan and its actual preparation. Both displays are on the same
surjection and the central plan uses precisely the prescribed shifted flag. -/
structure SectorDisplay where
  Ed : Subtype (principal D)
  le : initialDesk D ≤ Ed
  P : Panel 2 D (Request h a)
  V : Panel 2 D (Request h (R - 1))
  frame : FrameData S.T a R
  first : PolynomialPower S.relative a P
  second : PolynomialPower S.boundary (R - 1) V
  m : ℕ
  π : MvPolynomial (Fin m) ℚ →+* Ed.1.A
  onto : Function.Surjective π
  s : LivePlan (admissible (initialDesk D) B.selection) Ed
  plan : CentralPlan (admissible (initialDesk D) B.selection) Ed
    ((tilt (jetSum (R := R) P V) R).pull (Desk.arrow (show D ≤ Ed.1 from le)))
    (shiftedFlag S.T a R) s
  prepared : PreparedTilt plan
  chart : JetChart frame Ed.1
  live : (s.table π onto).Exhibits s.plan
  cold : (prepared.cols.cold.live.table π onto).Exhibits prepared.cols.cold.live.plan
  same : requests.{0,0} (B := B) prepared.cols.cold.live.plan prepared.cols.cold.live.allowed =
    requests.{0,0} (B := B) s.plan s.allowed
  identity : ∀ ts : Set Ed.1.A, ts.Finite →
    LivePlan.IdentityDisplay.{0,0,0} (B := B) (Z := S.Z) prepared.cols.cold.live π onto
      prepared.wt (S.home.comp (Desk.arrow (show D ≤ Ed.1 from le))) ts

/-- The final family in `marked_sector_displays` at the original tests,
before any degree, order, or refinement has been chosen. -/
def MarkedSource.Offers : Prop :=
  ∀ {I : Type} [Finite I] (d r : I → ℕ),
    ∃ (P : ∀ j, Panel 2 D (Request h (d j)))
      (V : ∀ j, Panel 2 D (Request h (r j - 1)))
      (frame : ∀ j, FrameData S.T (d j) (r j)),
      (∀ j, PolynomialPower S.relative (d j) (P j) ∧
        PolynomialPower S.boundary (r j - 1) (V j)) ∧
      ∀ᶠ E : Subtype (principal D) in atTop,
      ∃ (le : initialDesk D ≤ E) (m : ℕ) (π : MvPolynomial (Fin m) ℚ →+* E.1.A)
        (onto : Function.Surjective π), ∀ j,
        ∃ (s : LivePlan (admissible (initialDesk D) B.selection) E)
          (pl : CentralPlan (admissible (initialDesk D) B.selection) E
            ((tilt (jetSum (R := r j) (P j) (V j)) (r j)).pull
              (Desk.arrow (show D ≤ E.1 from le))) (shiftedFlag S.T (d j) (r j)) s)
          (c : PreparedTilt pl),
          Nonempty (JetChart (frame j) E.1) ∧
          (s.table π onto).Exhibits s.plan ∧
          (c.cols.cold.live.table π onto).Exhibits c.cols.cold.live.plan ∧
          requests.{0,0} (B := B) c.cols.cold.live.plan c.cols.cold.live.allowed =
            requests.{0,0} (B := B) s.plan s.allowed ∧
          ∀ ts : Set E.1.A, ts.Finite →
            LivePlan.IdentityDisplay.{0,0,0} (B := B) (Z := S.Z) c.cols.cold.live π onto
              c.wt (S.home.comp (Desk.arrow (show D ≤ E.1 from le))) ts

variable {B S}

/-- Choose the fixed presentation once for this stage. The receiver
and H read the same columns, even if a label is used repeatedly. -/
theorem MarkedSource.Offers.at_order (offers : S.Offers B) :
    Nonempty (SectorDisplay B S a R) := by
  obtain ⟨P, V, frame, powers, late⟩ :=
    offers (I := Unit) (fun _ => a) (fun _ => R)
  obtain ⟨E, le, m, π, onto, all⟩ := late.exists
  obtain ⟨s, pl, c, ⟨chart⟩, live, cold, same, identity⟩ := all ()
  exact ⟨⟨E, le, P (), V (), frame (), (powers ()).1, (powers ()).2, m, π, onto, s, pl, c,
    chart, live, cold, same, identity⟩⟩

end SectionConjecture.LogBound.SeedBridge
