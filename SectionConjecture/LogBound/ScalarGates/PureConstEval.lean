import SectionConjecture.LogBound.ScalarGates.PureVarEval

/-!
# Constant pure steps as marked arc gates

Proof-OrdinaryRun §9, trwindow 316–335 and pojunction 110–144. A pure
logarithmic step at constant centres has no active monomials. Mapping
the entire unit to the arc coordinates retains its inverse as well.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open ArcGates TorusActions TorusCovariance
open Equiv (Perm)

private theorem twoCentre_root_eq_constUnit {L K : Type} [Field K] (a : Kˣ) :
    (twoCentre (L := L) (a : K) a.ne_zero).root = ScalarGates.constUnit L a := by
  apply Units.ext
  rfl

section Algebra

variable (L : Type) [Fintype L] {K : Type} [Field K] [CharZero K] {N : ℕ} [NeZero N]
  {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- The constant pure unit is the arc gate with no marked monomials at the same constant
roots (trwindow 316–335 and Proof-OrdinaryRun §9). -/
theorem pureUnit_eq_arc (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d') (a b : Kˣ) :
    pureUnit L D hζ hT a b =
      arcGateUnit D hζ (P := fun _ : PEmpty × ZMod N → ZMod N => (1 : Perm Λ))
        (fun _ _ => (mul_one 1).symm) hT (fun u => u.elim) (fun u => u.elim)
        (twoCentre (a : K) a.ne_zero) (twoCentre (b : K) b.ne_zero) := by
  apply Units.ext
  change (pureGate D ζ T a b).map (HahnSeries.C : K →+* Puiseux L K) =
    arcGate D ζ (fun _ : PEmpty × ZMod N → ZMod N => (1 : Perm Λ)) T
      (fun u => u.elim) (fun u => u.elim) (twoCentre (a : K) a.ne_zero)
      (twoCentre (b : K) b.ne_zero)
  simp only [pureGate, centreGate_map, arcGate, twoCentre_root_eq_constUnit, map_pow]
  change centreGate D (constFrameAt L ζ T b) (constFrameInvAt L ζ T a)
    (ScalarGates.constUnit L a ^ N) (ScalarGates.constUnit L b ^ N) = _
  rw [constFrameAt_eq_arcPhi hζ (P := fun _ : PEmpty × ZMod N → ZMod N => (1 : Perm Λ))
      (fun _ _ => (mul_one 1).symm) T b (fun u => u.elim) (fun u => u.elim),
    constFrameInvAt_eq_arcPsi hζ (P := fun _ : PEmpty × ZMod N → ZMod N => (1 : Perm Λ))
      (fun _ _ => (mul_one 1).symm) T a (fun u => u.elim) (fun u => u.elim)]

end Algebra

section Eval

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {W : Type}
  [NormedField W] [CompleteSpace W] {σ : K →+* W} {z : L → W} (ι : W →+* ℂ)
  {S : Shape} {n : ℕ} [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : GL S.Wire (ZMod n) →* Perm Λ) (ν : AbsoluteValue ℂ ℝ) {c₀ : S.Code} {i : S.Q}
  {y y' : S.Q → ℂˣ}

/-- At every place the constant pure step gives the relative port for the marked roots
and generator of the route (trwindow 316–335 and pojunction 110–144). -/
theorem pureUnit_eq_relPort (hc₀ : S.active c₀ i = ∅) (hv : Radicals.Tame n ν) (D : ℕ)
    (A : Route n i y y') {ζ : K} (hζn : IsPrimitiveRoot ζ n) (a b : Kˣ) (hζ : ι (σ ζ) = A.left.ζ)
    (hra : ι (σ a) = A.left.r i) (hrb : ι (σ b) = A.right.r i) :
    ((evalM σ z (pureUnit L D hζn (translationAction_add pc i) a b :
        Matrix (Λ × Fin D) (Λ × Fin D) (Puiseux L K))).map ι).reindex
        (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) =
      (A.relPort pc ν c₀ D A.left A.right : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  rw [pureUnit_eq_arc]
  have habs (c : Kˣ) :
      Absolute σ z ((twoCentre (L := L) (c : K) c.ne_zero).root : Puiseux L K) ∧
        Absolute σ z (↑(twoCentre (L := L) (c : K) c.ne_zero).root⁻¹ : Puiseux L K) := by
    change Absolute σ z (HahnSeries.C (c : K)) ∧ Absolute σ z (HahnSeries.C ((c : K)⁻¹))
    exact ⟨absolute_C _, absolute_C _⟩
  refine pureArcGate_eq_relPort ι pc ν hc₀ hv D A hζn _ _
    (habs a).1 (habs a).2 (habs b).1 (habs b).2 hζ ?_ ?_
  · simpa only [twoCentre_root_eq_constUnit, eval_constUnit] using hra
  · simpa only [twoCentre_root_eq_constUnit, eval_constUnit] using hrb

end Eval

end
end SectionConjecture.LogBound.ScalarGates
