import SectionConjecture.LogBound.KummerPanel.RootTransport
import SectionConjecture.LogBound.TorusActions.ReverseRoots
import SectionConjecture.LogBound.PeriodFlags.TorusMatrix

/-!
# Transported scalar roots and the torus path substitution

For #2720, trmark 7–31. Compare endpoints in one target fibre using
uniqueness of transport on each root cover. Reversing that comparison
computes the affine substitution from the integral loop columns.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open PeriodLemmas.Kummer TorusActions
open scoped Matrix

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.etaleAnFacts
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory.holds

/-- Compare two markings in the target fibre. The reference marking `b`
uses the target logarithms. The marking `a` is obtained by carrying the
source generator and selected logarithm roots along the actual route.
The same statement works for any selection of the full list of roots. -/
theorem forward_roots {H : Hall} {s t : H.Mark} (r : H.Route (H.loc s) (H.loc t))
    {I Q : Type} (sel : I → Q) {y : I → H.Aˣ} {z : I → C(H.Mark, ℂ)}
    (hz : ∀ i v, Complex.exp (z i v) = H.eval v (y i))
    {l : ℕ} {w : Q → ℂˣ} (b a : Endpoint (2 ^ l) w)
    (hbζ : (b.ζ : ℂ) = fraction 2 l tau)
    (hb : ∀ i, (b.r (sel i) : ℂ) = fraction 2 l (z i t))
    (haζ : (cover 2 (1 : H.Aˣ) l).Moves r (fraction 2 l tau) (a.ζ : ℂ))
    (ha : ∀ i, (cover 2 (y i) l).Moves r (fraction 2 l (z i s)) (a.r (sel i) : ℂ)) :
    b.ratio a = Units.map (PadicInt.toZModPow (p := 2) l).toMonoidHom (scale 2 r) ∧
      ∀ i, b.offsets a (sel i) =
        PadicInt.toZModPow l (shift 2 (y i) (z i s) (z i t) r) := by
  constructor
  · apply Units.ext
    apply b.faithful
    rw [← b.generator a]
    apply Units.ext
    change (a.ζ : ℂ) = (b.ζ : ℂ) ^ (PadicInt.toZModPow l (scale 2 r).val).val
    rw [hbζ]
    have hg := KummerPanel.moves_generator r l
    rw [twist_one] at hg
    exact haζ.unique hg
  · intro i
    apply b.faithful
    apply mul_left_cancel (a := b.r (sel i))
    rw [← b.root a (sel i)]
    apply Units.ext
    change (a.r (sel i) : ℂ) = (b.r (sel i) : ℂ) * (b.ζ : ℂ) ^
      (PadicInt.toZModPow l (shift 2 (y i) (z i s) (z i t) r)).val
    rw [hb i, hbζ]
    exact (ha i).unique (traces_shift 2 (KummerPanel.log_seat (hz i s))
      (KummerPanel.log_seat (hz i t)) r l)

open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {G H : Hall} {h : ℕ} {B : Panel 2 H (Unit ⊕ Fin h)}
    {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}

set_option maxHeartbeats 400000 in
/-- The actual first-degree transport induces the marked torus substitution.
Take both endpoints in the target fibre, with `a` obtained by transport
and `b` specified by the target logarithms. -/
theorem CommonBoundary.route_coordinates (hb : CommonBoundary hz B) (r : Pass G H)
    (hB : (B.pull r).toArithmeticSystem.Integral)
    (s t : G.Mark) (q : G.Route (G.loc s) (G.loc t))
    (S : Shape) (e : S.Y ≃ Fin h) {l : ℕ} {w : S.Q → ℂˣ}
    (a b : Endpoint (2 ^ l) w)
    (hbζ : (b.ζ : ℂ) = fraction 2 l tau)
    (href : ∀ i, (b.r (S.sel (e.symm i)) : ℂ) = fraction 2 l (z i (r.lift t)))
    (haζ : (cover 2 (1 : H.Aˣ) l).Moves (r.sendLift s t q) (fraction 2 l tau) (a.ζ : ℂ))
    (ha : ∀ i, (cover 2 (y i) l).Moves (r.sendLift s t q)
      (fraction 2 l (z i (r.lift s))) (a.r (S.sel (e.symm i)) : ℂ)) :
    let M := (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow l) (hB.trZ s t q)).val
    ShortTranslations.affine (M.submatrix Sum.inr Sum.inr)ᵀ
        (fun j => -M (.inl ()) (.inr j)) =
      (Endpoint.onPath S e a).coords (Endpoint.onPath S e b) := by
  intro M
  let σ := PadicInt.toZModPow (p := 2) l
  obtain ⟨unit, shift⟩ := forward_roots (s := r.lift s) (t := r.lift t)
    (r.sendLift s t q) (fun i => S.sel (e.symm i)) hz b a hbζ href haζ ha
  have ratio : (a.ratio b).val = σ ((scale 2 (r.sendLift s t q))⁻¹).val := by
    rw [Endpoint.reverse_ratio, unit, ← map_inv]
    rfl
  rw [Endpoint.onPath_coords]
  apply congrArg₂ ShortTranslations.affine
  · ext i j
    rw [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.diagonal_apply, ratio]
    change σ ((hB.trZ s t q).val (.inr j) (.inr i)) = _
    rw [hb.trZ_inr]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  · funext i
    change -σ ((hB.trZ s t q).val (.inl ()) (.inr i)) = -a.offsets b (S.sel (e.symm i))
    rw [hb.trZ_inr, a.reverse_offsets b, ratio, shift i]
    simp [σ]

end SectionConjecture.LogBound.PeriodFlags
