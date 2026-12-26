import SectionConjecture.LogBound.LocalSplitting.ReceiverFace
import SectionConjecture.LogBound.LocalSplitting.ReceiverArc
import SectionConjecture.LogBound.LocalSplitting.ReceiverBounds

/-!
# The nonvanishing tuple for change of centre

Choose the other roots at a single sufficiently small nonzero value.
These bounds concern the auxiliary comparison only. The time and
error roots are unchanged, and an error may be zero.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence Arith
open VolumeComparison Puiseux
open PeriodBounds HodgeBounds MarkedCharts MovingGates Specialize
open scoped Classical
open Radial Ground
open Real (exp exp_pos)

variable {k X I : Type} [CommRing k]
variable {S : Bottom} (W : Coords S) {R : Type} [CommRing R]
    [Algebra (MvPolynomial (X ⊕ I) k) R] [Fintype X] [Fintype I]
    {qa : R →+* qbar} (l : Lift k qa (some : X ⊕ I → Option (X ⊕ I)))
    (π : S.A →+* R)
    (D : Control l.map (π ∘ W.u)) (B : Control (marked W (qa.comp π)) W.u)
    {A J : Type} [Fintype A] [Fintype J] {E : IntermediateField ℚ qbar}
    {d : Axes J} (u : Axes.Inputs (d.right A) E (X ⊕ I))
    (o : Emb qbar) (z : A → completedAt o.base)

def Auxiliary : Prop :=
  ∃ (r : ℝ) (b : J → completedAt o.base), 0 ≤ r ∧
    chartDepth W.Var (B.slope o) 0 ≤ r ∧
    Within o (Sum.elim z b) u (chartDepth (X ⊕ I) (D.slope o) r) ∧
    (∀ j, b j ≠ 0) ∧ ‖b d.cusp‖ ≤ Real.exp (-r) ∧ ‖b d.sigma‖ ≤ Real.exp (-r)

theorem Auxiliary.absolute (h : Auxiliary W l π D B u o z) :
    ∃ b : J → completedAt o.base, (∀ j, b j ≠ 0) ∧
      (∀ i, Absolute o.cHom (Sum.elim z b) (u.val i)) ∧
      (∀ x, Absolute o.cHom (Sum.elim z b) (l.read u x)) ∧
      (∀ x, Absolute o.cHom (Sum.elim z b)
        ((u.plug (l.increments W π)).run (W.baseSeries (qa.comp π) x))) := by
  obtain ⟨r,b,hr,hB,hw,hb,hc,hs⟩ := h
  refine ⟨b, hb, fun i => (hw i).1, ?_⟩
  have he : (inferInstance : DecidableEq (A ⊕ J)) =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  obtain ⟨hf,hg⟩ := D.both_absolute W l π u B o _ hr hB hw hc hs
  refine ⟨hf, fun x => ?_⟩
  let H (dec : DecidableEq (A ⊕ J)) := Absolute o.cHom (Sum.elim z b)
    (@Subst.run _ _ _ _ (u.plug (l.increments W π)) _ _ dec _ (W.baseSeries (qa.comp π) x))
  exact (congrArg H he).mpr (hg x)

variable {F V H : Type} [Field F] {ψ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule ψ v p b)
  [Fintype H] {a : ℕ} {M L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart ψ V H a M L) (y : H → Small ψ v U.t b)

theorem arc_auxiliary (hE : ∀ x, ψ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+)
    (t : A) (err : X → A) (n : ℕ) (index : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    (hL : 0 ≤ L) (ho : o.base = some p) {r : ℝ} (hr : 0 ≤ r)
    (hB : chartDepth W.Var (B.slope o) 0 ≤ r)
    (ht : ‖z t‖ ^ (eA t : ℕ) < 1)
    (hc : exp (-(c * Real.log p.val)) * (1 - ‖z t‖ ^ (eA t : ℕ))⁻¹ ≤
      exp (-chartDepth (X ⊕ I) (D.slope o) r) / 2)
    (he : ∀ i, ‖z (err i)‖ ^ (eA (err i) : ℕ) ≤
      exp (-chartDepth (X ⊕ I) (D.slope o) r) / 2) :
    Auxiliary W l π D B (Axes.arc U w c P y E eA e t err n index δ hE hd) o z := by
  let R := chartDepth (X ⊕ I) (D.slope o) r
  obtain ⟨ρ, hp, hρ⟩ := NormedField.exists_norm_lt (completedAt o.base)
    (lt_min (lt_min (exp_pos (-R)) (exp_pos (-r))) zero_lt_one)
  have ha := (lt_min_iff.mp hρ).1
  have hs := (lt_min_iff.mp ha).2.le
  refine ⟨r, fun _ => ρ, hr, hB, ?_, fun _ => norm_pos_iff.mp hp, hs, hs⟩
  refine arc_within U w c P y hE eA e t err n index δ hd hL ho _ ht hc he (fun i => ?_)
  exact (pow_le_of_le_one (norm_nonneg ρ) (lt_min_iff.mp hρ).2.le
    (e (δ i)).ne_zero).trans (lt_min_iff.mp ha).1.le

/-- The specialization at a corrected tuple, with no extra hypotheses
about convergence of the chart rings. -/
theorem compare_at [Algebra.Etale (MvPolynomial (X ⊕ I) k) R]
    (hπ : π (W.u 0) = 0)
    (hE : ∀ x, ψ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+)
    (t : A) (err : X → A) (n : ℕ) (index : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    (θ : completedAt o.base) (x : X → qbar)
    (ha : ∀ i : X ⊕ I, qa (coord k R i) =
      i.elim (fun j => ψ (P.center (index j))) (fun _ => 0))
    (ht : z t ^ (eA t : ℕ) = θ)
    (hr : ∀ i, z (err i) ^ (eA (err i) : ℕ) =
      o.cHom (x i) - (PowerSeries.trunc (n + 1) (U.arc w c P y (index i))).eval₂
        (o.cHom.comp ψ) θ)
    (E' : IntermediateField ℚ qbar) :
    let u := Axes.arc U w c P y E eA e t err n index δ hE hd
    let v := Axes.common E' e δ hd
    Auxiliary W l π D B u o z →
    ∃ (qb : R →+* qbar) (l' : Lift k qb (freeze : X ⊕ I → Option I)),
      (∀ i : X ⊕ I, qb (coord k R i) = i.elim x (fun _ => 0)) ∧
      (∀ a, spec o.cHom z (l.read u a) = up o.cHom (l'.read v a)) ∧
      (∀ a, spec o.cHom z ((u.plug (l.increments W π)).run (W.baseSeries (qa.comp π) a)) =
        up o.cHom ((v.plug (l'.increments W π)).run (W.baseSeries (qb.comp π) a))) := by
  intro u v h
  obtain ⟨b, hb, hu, hf, hg⟩ := Auxiliary.absolute W l π D B u o z h
  obtain ⟨qb, l', hq, -, h'⟩ := compare_arc U w c P y l hE eA e t err n index δ hd
    o.cHom z θ x ha ht hr hb E' hu hf
  exact ⟨qb, l', hq, h', compare_base W l u π o.cHom z l' v hπ hb hf h' hg⟩

end SectionConjecture.LogBound.LocalSplitting.Receiver
