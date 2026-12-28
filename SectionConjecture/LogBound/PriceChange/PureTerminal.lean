import SectionConjecture.LogBound.PriceChange.TerminalBudget
import SectionConjecture.LogBound.ScalarGates.PureConstEval

/-!
# The pure terminal actions at the marked complex endpoints

Trwindow 316–335 and Proof-OrdinaryRun §§3 and 9. Use the root
and generator of the prescribed route and allow arbitrary endpoint
markings. Pass from the relative matrix to the additive port only
after checking convergence of the two matrices and both changes
of coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open PadicSchanuel FourierFrames Polylogarithm ArcGates ScalarGates
open TorusActions TorusCovariance FullRows
open Equiv (Perm)

section

variable {L K : Type} [Fintype L] [Field K] [NumberField K]
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {S : Shape} {n : ℕ} [NeZero n]
    (D : ℕ) (p : Port L K .arch) (pc : GL S.Wire (ZMod n) →* Perm Λ)
    (ν : AbsoluteValue ℂ ℝ) (c : S.Code) {i : S.Q} {x y : S.Q → ℂˣ}
    (A : Route n i x y) (a : Endpoint n x) (b : Endpoint n y)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n)

/-- The arithmetic constant gate and its inverse are defined at every port.
The resulting additive matrix uses the requested markings of both ends. -/
theorem constant_eval (v w : Kˣ) (hc : S.active c i = ∅) (hv : Radicals.Tame n ν)
    (hg : p.σ ζ = A.left.ζ) (hx : p.σ v = A.left.r i) (hy : p.σ w = A.right.r i) :
    let g := ofRelative D pc A a b (ScalarGates.constUnit L v) (ScalarGates.constUnit L w)
      (pureUnit L D hζ (translationAction_add pc i) v w)
    AbsoluteGate p.σ p.z g ∧ p.evalM g.val = (A.port pc ν c D a b).val := by
  have l := arcRootsConverge_constUnit (N := n) (A := PEmpty) p.σ p.z ζ v
    (fun j => j.elim) (fun j => j.elim)
  have r := arcRootsConverge_constUnit (N := n) (A := PEmpty) p.σ p.z ζ w
    (fun j => j.elim) (fun j => j.elim)
  have h : AbsoluteGate p.σ p.z (pureUnit L D hζ (translationAction_add pc i) v w) :=
    ⟨fun _ _ => absolute_C _, fun _ _ => absolute_C _⟩
  exact ofRelative_eval D p pc c A a b _ _ _ ν h
    l.absolute_root l.absolute_root_inv r.absolute_root r.absolute_root_inv
    ((eval_constUnit v).trans hx) ((eval_constUnit w).trans hy)
    (pureUnit_eq_relPort (RingHom.id ℂ) pc ν hc hv D A hζ v w hg hx hy)

section Variable

variable [DecidableEq L] (e : L → ℕ+) (w : Kˣ) {t : L} {k : ℤ}

local notation "step₀" => pureVarUnit e D hζ (translationAction_add pc i) w t k
local notation "root₀" => ScalarGates.constUnit L w

/-- The two Laurent matrices converge at every nonzero value of the time
coordinate. No bound on the other coordinates is needed. -/
theorem variable_absolute (hk : (n : ℤ) * k = e t) (ht : p.z t ≠ 0) :
    AbsoluteGate p.σ p.z (step₀) := by
  let P := fun _ : PEmpty × ZMod n → ZMod n => (1 : Perm Λ)
  have hP : ∀ d d', P (d + d') = P d * P d' := fun _ _ => (mul_one 1).symm
  let mon : PEmpty → Puiseux L K := fun j => j.elim
  let deg : PEmpty → ℕ := fun j => j.elim
  have x := arcRootsConverge_constUnit (N := n) p.σ p.z ζ w mon deg
  have y := arcRootsConverge_rampRoot (N := n) (ζ := ζ) (mon := mon) (deg := deg) p.σ p.z k ht
  let T := translationAction pc i
  constructor
  · change AbsoluteM p.σ p.z (pureInGate e D ζ T w t k)
    rw [pureInGate_eq_arc hζ hP T e D w hk mon deg]
    exact absoluteM_centreGate p.σ p.z D (arcFrame_mem_yAbsRing y P T)
      (arcFrameInv_mem_yAbsRing x P T) (x.absolute_pow n) (x.absolute_pow_inv n)
      (y.absolute_pow n) (y.absolute_pow_inv n)
  · change AbsoluteM p.σ p.z (pureOutGate e D ζ T w t k)
    rw [pureOutGate_eq_arc hζ hP T e D w hk mon deg]
    exact absoluteM_centreGate p.σ p.z D (arcFrame_mem_yAbsRing x P T)
      (arcFrameInv_mem_yAbsRing y P T) (y.absolute_pow n) (y.absolute_pow_inv n)
      (x.absolute_pow n) (x.absolute_pow_inv n)

variable (hc : S.active c i = ∅) (hv : Radicals.Tame n ν)
    (hk : (n : ℤ) * k = e t) (ht : p.z t ≠ 0) (hg : p.σ ζ = A.left.ζ)
include hc hv hk ht hg

/-- Take the variable root supplied by the port, with the original generator
and arbitrary prescribed endpoint markings. -/
theorem variable_eval (hx : p.σ w = A.left.r i) (hy : p.z t ^ k = A.right.r i) :
    let g := ofRelative D pc A a b (root₀) (rampRoot t k) (step₀)
    AbsoluteGate p.σ p.z g ∧ p.evalM g.val = (A.port pc ν c D a b).val := by
  have l := arcRootsConverge_constUnit (N := n) (A := PEmpty) p.σ p.z ζ w
    (fun j => j.elim) (fun j => j.elim)
  have r := arcRootsConverge_rampRoot (N := n) (ζ := ζ) (A := PEmpty)
    (mon := fun j => j.elim) (deg := fun j => j.elim) p.σ p.z k ht
  exact ofRelative_eval D p pc c A a b _ _ _ ν (variable_absolute D p pc hζ e w hk ht)
    l.absolute_root l.absolute_root_inv r.absolute_root r.absolute_root_inv
    ((eval_constUnit w).trans hx) ((eval_rampRoot_eq t k).trans hy)
    (pureVarUnit_eq_relPort (RingHom.id ℂ) pc ν hc hv D A hζ e w hk ht hg hx hy)

/-- On return, invert the stored relative action and exchange the two
diagonal changes of coordinates. The root is read at the same time slot. -/
theorem variable_eval_back (hx : p.z t ^ k = A.left.r i) (hy : p.σ w = A.right.r i) :
    let g := ofRelative D pc A a b (rampRoot t k) (root₀) (step₀)⁻¹
    AbsoluteGate p.σ p.z g ∧ p.evalM g.val = (A.port pc ν c D a b).val := by
  have l := arcRootsConverge_rampRoot (N := n) (ζ := ζ) (A := PEmpty)
    (mon := fun j => j.elim) (deg := fun j => j.elim) p.σ p.z k ht
  have r := arcRootsConverge_constUnit (N := n) (A := PEmpty) p.σ p.z ζ w
    (fun j => j.elim) (fun j => j.elim)
  have abs := variable_absolute D p pc (i := i) hζ e w hk ht
  exact ofRelative_eval D p pc c A a b _ _ (step₀)⁻¹ ν ⟨abs.2, abs.1⟩
    l.absolute_root l.absolute_root_inv r.absolute_root r.absolute_root_inv
    ((eval_rampRoot_eq t k).trans hx) ((eval_constUnit w).trans hy)
    (pureVarUnit_inv_eq_relPort (RingHom.id ℂ) pc ν hc hv D A hζ e w hk ht hg hx hy)

end Variable

end

section Midpoint

variable {L K Λ : Type} [Fintype L] [Field K] [Fintype Λ] [DecidableEq Λ]
    (D : ℕ) (p : Port L K .arch) {S : Shape} {n : ℕ} [NeZero n]
    (pc : GL S.Wire (ZMod n) →* Perm Λ) {i : S.Q} {x y : S.Q → ℂˣ}
    (c : S.Code) (A : Route n i x y) (a : Endpoint n x) (b : Endpoint n y)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n)

local notation "sheets" => (fun _ : PEmpty × ZMod n → ZMod n => (1 : Perm Λ))
local notation "pureGate" l:max r:max =>
  arcGateUnit D hζ (P := sheets) (fun _ _ => Eq.symm (mul_one 1))
    (translationAction_add pc i) (fun j => PEmpty.elim j) (fun j => PEmpty.elim j) l r

/-- A pure step between two converging centres has the prescribed
additive port. The endpoint roots may be displaced series. -/
theorem pure_centre_eval [CharZero K] (l r : ArcCentre L K) (ν : AbsoluteValue ℂ ℝ)
    (hc : S.active c i = ∅) (hv : Radicals.Tame n ν)
    (hl : ArcRootsConverge p.σ p.z n ζ l.root (fun j : PEmpty => j.elim) (fun j => PEmpty.elim j))
    (hr : ArcRootsConverge p.σ p.z n ζ r.root (fun j : PEmpty => j.elim) (fun j => PEmpty.elim j))
    (hgen : p.σ ζ = A.left.ζ)
    (hleft : eval p.σ p.z l.root = A.left.r i)
    (hright : eval p.σ p.z r.root = A.right.r i) :
    AbsoluteGate p.σ p.z (ofRelative D pc A a b l.root r.root (pureGate l r)) ∧
      p.evalM (ofRelative D pc A a b l.root r.root (pureGate l r)).val =
        (A.port pc ν c D a b).val := by
  have hgate : AbsoluteGate p.σ p.z (pureGate l r) :=
    ⟨absoluteM_arcGate_of_converge D sheets (translationAction pc i) hl hr,
      absoluteM_arcGate_of_converge D sheets (translationAction pc i) hr hl⟩
  refine ofRelative_eval D p pc c A a b l.root r.root (pureGate l r) ν hgate
    hl.absolute_root hl.absolute_root_inv hr.absolute_root hr.absolute_root_inv hleft hright ?_
  exact pureArcGate_eq_relPort (RingHom.id ℂ) pc ν hc hv D A hζ l r
    hl.absolute_root hl.absolute_root_inv hr.absolute_root hr.absolute_root_inv hgen hleft hright

variable [DecidableEq L] [NumberField K] (e : L → ℕ+) (t : L) {θ ρ : K} (hρ : ρ ≠ 0)

local notation "one₀" => (oneCentre (L := L) (K := K))
local notation "mid₀" => midCentre e t n θ ρ hρ

/-- At the given archimedean port the paid pure step into the midpoint
converges in both directions and reads the additive port with its prescribed
markings (trwindow 316–335, pojunction 110–144, Proof-OrdinaryRun §9). -/
theorem midpoint_eval (ν : AbsoluteValue ℂ ℝ) (hc : S.active c i = ∅) (hv : Radicals.Tame n ν)
    (hθ : 1 + θ ≠ 0)
    (hz : ∀ j, ‖p.z j‖ < rad e ((pureMidBudget K e n D t θ ρ).h none p.σ) j)
    (hgen : p.σ ζ = A.left.ζ)
    (hleft : eval p.σ p.z (one₀).root = A.left.r i)
    (hright : eval p.σ p.z (mid₀).root = A.right.r i) :
    AbsoluteGate p.σ p.z (ofRelative D pc A a b (one₀).root (mid₀).root (pureGate one₀ mid₀)) ∧
      p.evalM (ofRelative D pc A a b (one₀).root (mid₀).root (pureGate one₀ mid₀)).val =
        (A.port pc ν c D a b).val := by
  obtain ⟨hl, hr⟩ := arcRootsConverge_pureMid (N := n) e D t hρ hθ (v := none)
    (ζ := ζ) (mon := fun j : PEmpty => j.elim) (deg := fun j => j.elim) p.σ hz
  exact pure_centre_eval D p pc c A a b hζ one₀ mid₀ ν hc hv hl hr hgen hleft hright

/-- The paid reverse midpoint step has the same convergence radius and
uses the additive port for the reverse route with its prescribed markings
(trwindow 316–335, pojunction 110–144, Proof-OrdinaryRun §9). -/
theorem midpoint_eval_back (ν : AbsoluteValue ℂ ℝ) (hc : S.active c i = ∅) (hv : Radicals.Tame n ν)
    (hθ : 1 + θ ≠ 0)
    (hz : ∀ j, ‖p.z j‖ < rad e ((pureMidBudget K e n D t θ ρ).h none p.σ) j)
    (hgen : p.σ ζ = A.left.ζ)
    (hleft : eval p.σ p.z (mid₀).root = A.left.r i)
    (hright : eval p.σ p.z (one₀).root = A.right.r i) :
    AbsoluteGate p.σ p.z (ofRelative D pc A a b (mid₀).root (one₀).root (pureGate mid₀ one₀)) ∧
      p.evalM (ofRelative D pc A a b (mid₀).root (one₀).root (pureGate mid₀ one₀)).val =
        (A.port pc ν c D a b).val := by
  obtain ⟨hr, hl⟩ := arcRootsConverge_pureMid (N := n) e D t hρ hθ (v := none)
    (ζ := ζ) (mon := fun j : PEmpty => j.elim) (deg := fun j => j.elim) p.σ hz
  exact pure_centre_eval D p pc c A a b hζ mid₀ one₀ ν hc hv hl hr hgen hleft hright

end Midpoint

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
