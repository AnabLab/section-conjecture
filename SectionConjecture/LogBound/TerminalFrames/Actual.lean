import SectionConjecture.LogBound.TerminalFrames.Strip

/-!
# The terminal step for any collected gate

Lemma 21.5 (`lem:fixD`), equation (21.5) (`eq:strip5`), with the
gate supplied from outside. `Sweep.collects` expands the additive
unit of `Correction.operator`. The argument only uses that the unit
and its inverse are collected over the returns of the first code
(`LocalTaylor.Collected`). Here the same argument is given for any
eventually collected matrices, for instance the actual relative
terminal gate evaluated at the receiving place.

* `Sweep.Collects`: eventual collection over the returns of the first code.
* `Sweep.decomposes_of_collected`: the tapped expansion for every compatible flag.
* `Sweep.fixed_of_collected`, `Sweep.strip_of_collected`: the gate fixes every
  compatible tapped reference and preserves the distance to it from any point.
* `Sweep.gateOf`: the bounded gate built from collected units.
-/

namespace SectionConjecture.LogBound.TerminalFrames

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames Matrix
open TorusActions TorusCovariance
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open LocalTaylor
open scoped Classical
variable [HasFullValueGroup] {S : Shape} {k : ℕ} {c : S.Code} {i : S.Q}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable {ι : Type} {L : Reg ι} {W : ValuedEnvironment ι}

namespace Sweep

variable (a : Sweep c i k L)

/-- Eventual collected expansions over the returns of the first code,
acting on the labels at each index. -/
def Collects (W : ValuedEnvironment ι) (A : Mats (L.prod a.modes).toFrame (L.prod a.modes)) :
    Prop :=
  ∀ᶠ j in W.U, Collected (IntegralFrames.action (a.action j) c i) (A j)

variable {a}

/-- The argument of `Sweep.collects` for any supplied expansion: collected
matrices decompose over every compatible flag, with the same fixed group. -/
theorem decomposes_of_collected (F : Taps.Family W L) (h : a.Compatible F)
    {A : Mats (L.prod a.modes).toFrame (L.prod a.modes)} (hA : a.Collects W A) :
    F.Decomposes a.modes A (index ι c i k) := by
  refine ⟨W.mild_const (bits ↥(S.returns c i (ZMod (2 ^ k)))), ?_⟩
  filter_upwards [h, hA] with j hj hAj
  obtain ⟨B, hB, hb⟩ := hAj
  exact ⟨IntegralFrames.action (a.action j) c i, B, hB, hj, hb⟩

variable [ValuedLatticeLaws] {r : ValuedOriginComponent W (L.prod a.modes)} {t : ℝ}
  {G : ValuedAction.Gate W (L.prod a.modes)}

/-- A gate that is collected in both directions fixes every compatible
tapped reference, after the volume correction and any further real shift. -/
theorem fixed_of_collected (hG : a.Collects W G.mat) (hG' : a.Collects W G.inverse.mat)
    (F : Taps.Family W L) (h : a.Compatible F)
    (hr : r.val = shift (ValuedCenter.center (F.tapped a.modes).lat) t) : G.act r = r :=
  ValuedCenter.stabilize (decomposes_of_collected F h hG).admits
    (decomposes_of_collected F h hG').admits hr

/-- Equation (21.5) for a gate collected in both directions. The distance
to each compatible tapped reference is unchanged, for every tested point. -/
theorem strip_of_collected (hG : a.Collects W G.mat) (hG' : a.Collects W G.inverse.mat)
    (F : Taps.Family W L) (h : a.Compatible F)
    (hr : r.val = shift (ValuedCenter.center (F.tapped a.modes).lat) t)
    (x : ValuedOriginComponent W (L.prod a.modes)) :
    dist (G.act x) r = dist x r := by
  simpa only [fixed_of_collected hG hG' F h hr] using G.dist_eq x r

variable (a) in
/-- The bounded gate given by units collected in both directions. -/
def gateOf (U : ∀ j, (Matrix (L j × a.modes j) (L j × a.modes j) ℂ)ˣ)
    (hU : a.Collects W fun j => (U j).val) (hU' : a.Collects W fun j => (U j).inv) :
    ValuedAction.Gate W (L.prod a.modes) :=
  Taps.Family.gate (U := U) (decomposes_of_collected _ (a.empty W) hU)
    (decomposes_of_collected _ (a.empty W) hU')

omit [ValuedLatticeLaws] in
/-- The matrices of `gateOf` are the given units. -/
theorem gateOf_mat (U : ∀ j, (Matrix (L j × a.modes j) (L j × a.modes j) ℂ)ˣ)
    (hU : a.Collects W fun j => (U j).val) (hU' : a.Collects W fun j => (U j).inv) :
    (a.gateOf U hU hU').mat = fun j => (U j).val :=
  rfl

omit [ValuedLatticeLaws] in
/-- The inverse matrices of `gateOf` are the inverses of the given units. -/
theorem gateOf_inverse_mat (U : ∀ j, (Matrix (L j × a.modes j) (L j × a.modes j) ℂ)ˣ)
    (hU : a.Collects W fun j => (U j).val) (hU' : a.Collects W fun j => (U j).inv) :
    (a.gateOf U hU hU').inverse.mat = fun j => (U j).inv :=
  rfl

omit [ValuedLatticeLaws] in
/-- The units of `gateOf` are collected in both directions. -/
theorem collects_gateOf (U : ∀ j, (Matrix (L j × a.modes j) (L j × a.modes j) ℂ)ˣ)
    (hU : a.Collects W fun j => (U j).val) (hU' : a.Collects W fun j => (U j).inv) :
    a.Collects W (a.gateOf U hU hU').mat ∧ a.Collects W (a.gateOf U hU hU').inverse.mat :=
  ⟨hU, hU'⟩

end Sweep

end
end SectionConjecture.LogBound.TerminalFrames
