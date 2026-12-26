/-
Copyright (c) 2026 The OAI contributors (openai/math).
Released under Apache 2.0 license as described in the file LICENSE of the OAI package.
-/
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.PeriodSystem
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.AlgebraicGeometry.ZilberPink.Period.Presentation
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme

/-!
# A second panel on the same affine coordinates and marked cover

Ported from `lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/PeriodGeneration/PeriodSystem.lean`
in openai/math at revision `25d68c071b4859f800ddbe07a3d51f37830104d2`. The three private
estimates `large`, `grow` and `scale` below are unchanged. The new version of `wrap` takes
its coordinates and marked lifts from a given good box. Only the connection form and the
budget have to be chosen for the second panel. This keeps the same plots and markings for
the maps in the diagram of #2721.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.Ported.OAI

open _root_.OAI.AlgebraicGeometry.ZilberPink Jacobi.PeriodGeneration
open _root_.OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open Matrix Set Filter _root_.Topology Period Geo Coefficients FlagInterpolation
open scoped Matrix.Norms.Elementwise

variable {H : Hall} {i n : FI} {r : i → H.A}

private lemma large {X : Type} {g : Growth X} {A : X → Matrix n n ℂ} (h : g.Mat A) :
    ∀ᶠ k : ℕ in atTop, ∀ x, ‖A x‖ ≤ g.base x ^ k := by
  have each (a b) : ∀ᶠ k : ℕ in atTop, ∀ x, ‖A x a b‖ ≤ g.base x ^ k := by
    obtain ⟨k,hk⟩ := h a b
    exact (eventually_ge_atTop k).mono
      (fun _ he x => (hk x).trans (pow_le_pow_right₀ (g.one x) he))
  filter_upwards [eventually_all.mpr (fun a => eventually_all.mpr (each a))] with k hk x
  exact (Matrix.norm_le_iff (pow_nonneg (g.nonneg x) _)).mpr (fun a b => hk a b x)

private lemma grow (h : Algebra.adjoin H.E (range r) = ⊤)
    {P : H.Mark → GL n ℂ} (hp : Moderate P) (c : Cover (box r)) :
    ∀ᶠ k : ℕ in atTop, ∀ j, ∀ x ∈ c.U j,
      max ‖(P (c.lift j x)).val‖ ‖(P (c.lift j x))⁻¹.val‖ ≤ (2 + ‖x‖)^k := by
  have := c.fin
  refine eventually_all.mpr fun j => ?_
  let g : Growth (c.U j) := ⟨fun x => 2 + ‖x.val‖,fun x => by simp⟩
  let f := (c.U j).domRestrict (c.lift j)
  have := SASpace.subtype ((c.sa j).mono (subset_univ _))
  have good (a : H.A) : SA univ (fun x => H.eval (f x) a) ∧ g.Bound (fun x => H.eval (f x) a) := by
    have : a ∈ Algebra.adjoin H.E (range r) := h.symm ▸ trivial
    induction this using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨k,rfl⟩ := ha
      have e (x : c.U j) : H.eval (f x) (r k) = x.val k :=
        congrFun (c.section_lift _ _ x.property) k
      simp_rw [e]
      refine ⟨SA.self.val.app k,1, fun x => ?_⟩
      rw [pow_one]
      exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_left (by norm_num))
    | algebraMap b =>
      have e (x : c.U j) : H.eval (f x) (algebraMap H.E H.A b) =
          algebraMap H.E ℂ b := (H.loc _).commutes b
      simp_rw [e]
      exact ⟨SA.const (SA.algebraic_map _ _),Growth.const _⟩
    | add _ _ _ _ u v => simp_rw [map_add]; exact ⟨u.1.add v.1, u.2.add v.2⟩
    | mul _ _ _ _ u v => simp_rw [map_mul]; exact ⟨u.1.mul v.1, u.2.mul v.2⟩
  obtain ⟨fw,bw⟩ := hp f (continuousOn_iff_continuous_domRestrict.mp (c.continuousOn j))
    (fun a => (good a).1) g (fun a => (good a).2)
  filter_upwards [large fw, large bw] with k u v x hx
  exact max_le (u ⟨x,hx⟩) (v ⟨x,hx⟩)

private lemma scale (d : n → ℤ) : ∀ᶠ k in atTop, InScale k d := by
  obtain ⟨k,hk⟩ := inScale_some d
  filter_upwards [eventually_ge_atTop k] with k' h j
  have := hk j
  omega

/-- Give a second panel a good affine system with precisely the same coordinates,
sectors and local sections as the original one. -/
theorem wrap_shared {m : FI} {Y : Panel 2 H m} (b : Box i Y) (hb : b.X.Good)
    (V : Panel 2 H n) (hv : V.Sound) (hp : Moderate V.P)
    (four : LevelFour V.toArithmeticSystem) (w d : n → ℤ)
    (W : ∀ s p, (V.fiber s).W p = std (-w) (-p))
    (F : ∀ s, (V.fiber s).F = push (V.P s).val (std d)) :
    ∃ (ω : Form i n) (k : ℕ), (Box.mk (V := V) b.coord w d ω b.c k).X.Good := by
  have h : Algebra.adjoin H.E (range b.coord) = ⊤ := hb.adjoin
  obtain ⟨ω, coeff, gives, adapted⟩ := exists_form h hv F
  obtain ⟨k, hw, hd, bound⟩ := ((scale w).and ((scale d).and (grow h hp b.c))).exists
  exact ⟨ω, k, h, four, W, F, hw, hd, hv, coeff, gives, adapted, hb.finite,
    hb.cover, hb.sa, hb.isOpen, hb.preconnected, hb.section_lift, hb.continuousOn, bound⟩

end SectionConjecture.Ported.OAI
