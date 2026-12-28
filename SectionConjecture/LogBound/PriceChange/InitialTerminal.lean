import SectionConjecture.LogBound.InitialMotions.Source
import SectionConjecture.LogBound.PriceChange.PureTerminal

/-!
# Reading both orientations of an initial scalar motion

Proof-OrdinaryRun §§3 and 9.2, trwindow 316–335. The same source
and the same branch at the time slot serve for both orientations.
On a displaced coordinate use the whole marked series, including
the case of a zero displacement.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InitialMotions.Source

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open PadicSchanuel FourierFrames Polylogarithm ArcGates ScalarGates
open TorusActions TorusCovariance FullRows PriceChange.TerminalBudget
open Equiv (Perm)

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [NumberField K]
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {S : Shape} {n : ℕ} [NeZero n]
    (pc : GL S.Wire (ZMod n) →* Perm Λ) (i : S.Q) (e : L → ℕ+)
    (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : Port L K .arch) {y : S.Q → ℂˣ} (P : TorusActions.Endpoint n y)

/-- Root of the coordinate introduced by the initial motion, before
the stationary coordinates enter the shared ramp. -/
def targetRoot (n : ℕ) [NeZero n] : Source L K → (Puiseux L K)ˣ
  | .slot t k => rampRoot t k
  | .shifted _ hx f => (centre n hx f).root

local notation "end₀" u:max => targetRoot n u
local notation "step₀" u:max => unit pc i e D hζ u

/-- An admissible source reads the marked root and gives convergence of
both the root and the relative action, including their inverses. -/
theorem target_of_reaches {h : L → ℝ} (hz : ∀ j, ‖p.z j‖ < rad e h j)
    {u : Source L K} (hu : u.Reaches (v := none) i e p.σ p.z (RingHom.id ℂ) P h) :
    AbsoluteGate p.σ p.z (step₀ u) ∧ Absolute p.σ p.z (↑(end₀ u) : Puiseux L K) ∧
      Absolute p.σ p.z (↑(end₀ u)⁻¹ : Puiseux L K) ∧ eval p.σ p.z (end₀ u) = P.r i := by
  cases u with
  | slot t k =>
    obtain ⟨hk, ht, hr⟩ := hu
    have hramp := arcRootsConverge_rampRoot (N := n) (ζ := ζ) (A := PEmpty)
      (mon := fun j => j.elim) (deg := fun j => j.elim) p.σ p.z k ht
    refine ⟨variable_absolute D p pc (i := i) hζ e 1 (by exact_mod_cast hk) ht,
      hramp.absolute_root, hramp.absolute_root_inv, ?_⟩
    rw [targetRoot, eval_rampRoot_eq, zpow_natCast]
    exact hr
  | shifted x hx f =>
    obtain ⟨hf, H, hr⟩ := hu
    obtain ⟨ha, hb⟩ := centre_absolute hx f hf H hz
    let P₀ := fun _ : PEmpty × ZMod n → ZMod n => (1 : Perm Λ)
    let T := translationAction pc i
    have abs (v : ArcCentre L K) (hv : Absolute p.σ p.z (v.root : Puiseux L K))
        (hv' : Absolute p.σ p.z (↑v.root⁻¹ : Puiseux L K)) :
        ArcRootsConverge p.σ p.z n ζ v.root (fun j : PEmpty => j.elim) (fun j => j.elim) :=
      (arcRootsConverge_iff_absolute p.σ p.z).2 ⟨hv, hv'⟩
    have l := abs oneCentre (by simp [oneCentre]) (by simp [oneCentre])
    have r := abs (centre n hx f) ha hb
    refine ⟨⟨absoluteM_arcGate_of_converge D P₀ T l r,
      absoluteM_arcGate_of_converge D P₀ T r l⟩, ha, hb, ?_⟩
    exact (centre_eval hx f hf H hz).trans hr

variable (s : Finset S.Q) (ν : AbsoluteValue ℂ ℝ)

local notation "route₀" => enter P s i

/-- Read the two additive actions on the very prefix used to construct
the initial point. Both use the same relative unit and the same marked root. -/
theorem additive_reads (hi : i ∉ s) (hv : Radicals.Tame n ν) (hg : p.σ ζ = P.ζ)
    {h : L → ℝ} (hz : ∀ j, ‖p.z j‖ < rad e h j)
    {u : Source L K} (hu : u.Reaches (v := none) i e p.σ p.z (RingHom.id ℂ) P h) :
    let A := route₀
    let f := ofRelative D pc A A.left A.right 1 (end₀ u) (step₀ u)
    let g := ofRelative D pc (back A) A.right A.left (end₀ u) 1 (step₀ u)⁻¹
    (AbsoluteGate p.σ p.z f ∧ p.evalM f.val = (A.port pc ν 0 D A.left A.right).val) ∧
      (AbsoluteGate p.σ p.z g ∧
        p.evalM g.val = ((back A).port pc ν 0 D A.right A.left).val) := by
  obtain ⟨abs, ha, hb, root⟩ := target_of_reaches pc i e D hζ p P hz hu
  obtain ⟨fwd, rev⟩ := reads (v := none) pc i e D hζ p.σ p.z (RingHom.id ℂ) ν P s hi hv hg hz hu
  have left : eval p.σ p.z (↑(1 : (Puiseux L K)ˣ) : Puiseux L K) = (route₀).left.r i := by
    rw [enter_left P s hi]
    simp [eval_one]
  have right := root.trans (congrArg (fun w : ℂˣ => (w : ℂ)) (enter_right P s i).symm)
  exact ⟨ofRelative_eval D p pc 0 (route₀) _ _ _ _ _ ν abs (by simp) (by simp) ha hb
    left right fwd, ofRelative_eval D p pc 0 (back (route₀)) _ _ _ _ (step₀ u)⁻¹ ν
      ⟨abs.2, abs.1⟩ ha hb (by simp) (by simp) right left rev⟩

end
end SectionConjecture.LogBound.InitialMotions.Source
