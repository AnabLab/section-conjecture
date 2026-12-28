import SectionConjecture.LogBound.ScalarSteps.DomeLoops
import SectionConjecture.LogBound.ScalarSteps.DomeStrips
import SectionConjecture.LogBound.ScalarSteps.FlagLoops

/-!
# Scalar menus at the played endpoints

The scalar comparison in trcal 449–495 uses the same recentered
representatives at the two junctions as in the initial comparison.
For a single step, keep the full flag labels and obtain the disk
and both strip approximations on a common cast, as in pojunction
187–201 and the addendum's Proposition B.1(a).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit CAT Presentation Filter Matrix
open HodgeBounds RecoveryOrders PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames
open scoped Alphabet Topology

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy]
  [Fact (FlagTests.FlagTemplateLaws F.C)] {A : Arena} [A.Fold]
  {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]
  {s : Shape} {N : ℕ} [NeZero N] {w : s.Code} {i : s.Q}
  {pc : GL s.Wire (ZMod N) →* Equiv.Perm X} {read : GL s.Wire ℂ → A X}
  {D H J L M τ B δ β α ρ ζ : ℝ} {C K : ℕ} {ι : Type} {scale : ThermalScale ι}

/-- The selected flag menu works for the drifting log disks. On one
common cast, both strip estimates and all the transferred loops use
exactly the given plays of the recentered endpoints. -/
theorem FlagReading.played_menu (q : FlagReading pc read H K L δ β)
    (p : F.SynchronizedShift A) (hk : 1 < F.k) (hd : 0 ≤ D) (hM : 0 ≤ M)
    (hw : width X ≤ D * Real.log F.k) (hJ : 0 ≤ J) (hL : L + J ≤ M)
    (room : 2 * L * √D < √2 * B) (hb : 0 ≤ β)
    (small : δ + (β + α) < √2 * √(Real.log F.k) * (τ / 2))
    (hρ : 0 < ρ) (hζ : 0 < ζ)
    (supply : DiskEstimates s C K τ H) (order : H ^ K ≤ (N : ℝ))
    (code : s.CodeBounds w (H ^ C))
    {u : Bool → s.Q → ℂ} {v : Bool → ι → s.Q → ℂ}
    (ends : ∀ a, s.AdmissibleEndpoint w H (u a))
    (off : ∀ a b, EqOutside i (u a) (u b))
    (drift : ∀ a, Tendsto (v a) scale.U (𝓝 (u a)))
    (fixed : ∀ a b, ∀ᶠ j in scale.U, EqOutside i (v a j) (v b j))
    (add : ∀ e ∈ s.returns w i (ZMod N), ∀ x y, pc e (x + y) = pc e x + pc e y)
    (x : Bool → A X) (cap : ∀ a, Arena.Caps 0 L (x a))
    (near : ∀ a Z, s.GradedGLBounds H K Z → s.Close H Z (s.flag w (u a)) →
      dist (read Z) (x a) ≤ α)
    (y : Bool → ∀ c : Visor.Window p, Dome F.C F.Bin (F.page c.n X))
    (hy : ∀ a, p.season.Plays (thaw p.G J (x a)) (y a)) :
    ∃ menu : Bool → Bool → Finset (s.Label w i N),
      (∀ a b, ∀ l ∈ menu a b, HasHorizontalDisk τ H K (u a) (u b) l) ∧
      (∀ a b, ∃ B', ∀ᶠ j in scale.U, HasLogDisks H B' (menu a b) (v a j) (v b j)) ∧
      ∀ᶠ c : Visor.Window p in p.season.L,
        StripApprox c.n (fun a => y a c) (stripDepth (40 * M * √D) ρ) ρ ∧
        StripApprox c.n (fun a => y a c) (stripDepth (40 * M * √D) ζ) ζ ∧
        ∀ a b, ∀ l ∈ menu a b, ∃ f : C(Circle, Dome F.C F.Bin (F.page c.n X)),
          dist (wCenter f) (y b c) ≤ signal F.k c.n * τ / 2 ∧
          (∀ z, dist (f z) (y a c) ≤ signal F.k c.n * B) ∧ ∀ z ∈ l.good,
            dist (f z).val.cell
              (run (MatrixIso.perm fun j => pageAction F c.n pc j (l.jump z))
                (y a c).val.cell) ≤ signal F.k c.n * τ / 2 := by
  let := Arena.Facts.holds
  obtain ⟨menu, tests, logDisks, loops⟩ :=
    q.menus p.G hk hw hJ room hb small supply order code ends off drift fixed add x cap near
  let r : RecoveryOrders p.G F F.Bin := ⟨p.season, fun _ => F.page 0 Unit, F.sheet⟩
  have hot : r.Hot := by
    refine ⟨p.promises, ?_⟩
    intro n X _ t _
    change (F.flask n X 0 t).val = _
    rw [ThermalInput.flask, mul_zero]
    rfl
  refine ⟨menu, tests, logDisks, ?_⟩
  filter_upwards [thawed_strips p hk hd hM hw hJ hL cap hy hρ hζ,
    cast_menu hot (fun a => thaw p.G J (x a)) y hy pc menu loops] with c strips disks
  exact ⟨strips.1, strips.2, disks⟩

end

end SectionConjecture.LogBound.ScalarSteps
