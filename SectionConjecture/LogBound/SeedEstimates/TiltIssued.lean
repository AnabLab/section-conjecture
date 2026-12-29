import SectionConjecture.LogBound.SeedEstimates.PreparedTilt
import SectionConjecture.LogBound.SeedEstimates.TiltOpen
import SectionConjecture.LogBound.SeedEstimates.LiveIssued
import SectionConjecture.LogBound.SeedEstimates.CoordinateWeight

/-!
# Issuing the shifted plan in its adapted integral basis

Use the actual cold vertex for the issued display. Its root is already
in the adapted coordinates, so the integral and complex changes at the
window are both the identity. The degrees, cap and open precede the
choice of compact set, as for the original live display.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix Transport Period SeedCategory FlagRealization PeriodFlags
open FlagInterpolation (std)

universe z v v'

variable {K : IntermediateField ℚ ℂ} {Z : SystemData} [Tangent.Current]
    {D₀ : Desk K} {d E : Subtype (principal D₀)} {N : Generators d} {B : Tests N}
    {j : Pass d.1 Z.X.H} {ι : Type} [Finite ι]

/-- All the choices common to the two landings, with the identity change
of the original moving columns. -/
def LivePlan.IdentityDisplay (s : LivePlan (admissible d B.selection) E)
    (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π)
    (wt : s.root.n.α → ℤ) (f : Pass E.1 Z.X.H) (T : Set E.1.A) : Prop :=
  ∃ (cap mref : ℕ) (r : Z.X.H.A) (x : E.1.A), mref ≤ cap ∧ f.Inlet r ∧ HomeOn Z r ∧ x ≠ 0 ∧
    ∃ (N₀ m₀ : ℕ) (e : Fin m₀ ≃ s.root.n.α) (degrees : Fin m₀ → ℤ),
    ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
    ∃ win : (s.table π onto).Window s.plan, (∃ hm : win.m = m₀,
      win.order = (finCongr hm).trans e ∧ win.deg = degrees ∘ finCongr hm) ∧
      win.W = {v | v.y ∈ W} ∧ win.b = 1 ∧ win.N = N₀ ∧ win.Specializes ∧ win.SourceGoal ∧
      LivePlan.IssuedOn.{z,v,v'} (B := B) (Z := Z) s W win wt cap mref f r T

set_option maxHeartbeats 400000 in
/-- Prescribe the identity in the issuance theorem before any compact set
is selected. The evidence needed is precisely the displayed weight. -/
theorem LivePlan.issued_identity (s : LivePlan (admissible d B.selection) E)
    (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π)
    (good : Z.X.Good) (share : SharedReturns N Z j) (hj : j.Principal) (iE : d ≤ E)
    (T : Set E.1.A) (fin : T.Finite) (wt : s.root.n.α → ℤ) (hw : s.root.weight = std (-wt)) :
    LivePlan.IdentityDisplay.{z,v,v'} (B := B) (Z := Z) s π onto wt
      (j.comp (Desk.arrow (show d.1 ≤ E.1 from iE))) T := by
  unfold LivePlan.IdentityDisplay
  refine LivePlan.issued.{z,v,v'} (B := B) s π onto good share hj iE T fin
    Coordinates.rational_flag 1 1 ?_ wt ?_
  · rw [Units.val_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), ModuleFlag.map_one_mat]
    exact hw

variable {h a R : ℕ} {Y : Panel 2 E.1 (PeriodFlags.Ix h a R)}
    {F : ModuleFlag K (PeriodFlags.Ix h a R)} {s : LivePlan (admissible d B.selection) E}
    {p : CentralPlan (admissible d B.selection) E Y F s}

/-- Issue the prepared cold plan itself, with the same weights that give
the half-integral markers in both applications. -/
theorem PreparedTilt.issued (c : PreparedTilt p)
    (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π)
    (good : Z.X.Good) (share : SharedReturns N Z j) (hj : j.Principal) (iE : d ≤ E)
    (T : Set E.1.A) (fin : T.Finite) :
    LivePlan.IdentityDisplay.{z,v,v'} (B := B) (Z := Z) c.cols.cold.live π onto c.wt
      (j.comp (Desk.arrow (show d.1 ≤ E.1 from iE))) T :=
  LivePlan.issued_identity.{z,v,v'} (B := B) c.cols.cold.live π onto good share hj iE T fin
    c.wt c.weight

set_option maxHeartbeats 400000 in
/-- Use the same issued window on the intersection with the shifted chart
open. The chart equation holds for every continuation in that window. -/
theorem PreparedTilt.issued_chart {S : FlagData K h} {t : FrameData S a R}
    {q : CentralPlan (admissible d B.selection) E Y (shiftedFlag S a R) s}
    (c : PreparedTilt q) (chart : JetChart t E.1)
    {π : MvPolynomial ι ℚ →+* E.1.A} {onto : Function.Surjective π}
    {f : Pass E.1 Z.X.H} {T : Set E.1.A}
    (issued : LivePlan.IdentityDisplay.{z,v,v'} (B := B) (Z := Z)
      c.cols.cold.live π onto c.wt f T) :
    let l := c.cols.cold.live
    ∃ (cap mref : ℕ) (r : Z.X.H.A) (x : E.1.A), mref ≤ cap ∧ f.Inlet r ∧ HomeOn Z r ∧ x ≠ 0 ∧
      ∃ (n m : ℕ) (e : Fin m ≃ l.root.n.α) (k : Fin m → ℤ),
      ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ w ∈ W, E.1.eval w x ≠ 0) →
      ∃ win : (l.table π onto).Window l.plan, (∃ hm : win.m = m,
        win.order = (finCongr hm).trans e ∧ win.deg = k ∘ finCongr hm) ∧
        win.W = {z | z.y ∈ W} ∧ win.b = 1 ∧ win.N = n ∧ win.Specializes ∧ win.SourceGoal ∧
        LivePlan.IssuedOn.{z,v,v'} (B := B) (Z := Z) l W win c.wt cap mref f r T ∧
        ∀ z ∈ win.W, q.evaluate (E.1.eval z.y) = (chart.target (E.1.eval z.y)).shift (R : ℤ) := by
  intro l
  obtain ⟨x, hx, agree⟩ := q.shifted_jet_open (LivePlan.onChart (B := B) s) chart
  unfold LivePlan.IdentityDisplay at issued
  obtain ⟨cap, mref, r, y, le, inlet, home, hy, n, m, e, k, land⟩ := issued
  refine ⟨cap, mref, r, x * y, le, inlet, home, mul_ne_zero hx hy, n, m, e, k, ?_⟩
  intro W nonempty compact reg
  have both (w) (hw : w ∈ W) : E.1.eval w x ≠ 0 ∧ E.1.eval w y ≠ 0 := by
    simpa only [_root_.map_mul, ne_eq, mul_eq_zero, not_or] using reg w hw
  obtain ⟨win, order, window, hb, hn, spec, src, live⟩ :=
    land W nonempty compact (fun w hw => (both w hw).2)
  refine ⟨win, order, window, hb, hn, spec, src, live, ?_⟩
  intro z hz
  rw [window] at hz
  exact agree _ (both z.y hz).1

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
