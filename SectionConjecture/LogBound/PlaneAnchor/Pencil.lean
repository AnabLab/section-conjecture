import SectionConjecture.LogBound.PlaneAnchor.MovingBranch
import SectionConjecture.LogBound.PlaneAnchor.Numerator

/-!
# One projection for both the nodal model and its vertical pencil

Use the affine chart at s₀ for the double and triple tests. Inside the
resulting open choose a transverse s₁ and then s₂ for the projection
with coordinates (s₂/s₁, s₀/s₁). Both choices are over the ground field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry Filter OAI.NumberTheory.Transcendence.Groups

namespace RowSelection

variable {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ}
  (J : JoiningSection C P Q n) [Fintype J.ι]

/-- Retain the whole open before the two other choices. -/
theorem affine_open [Smooth C.π] (H : Inputs)
    (hd : ∀ z, C.π.rdim z = 1) (hn : 5 ≤ n) :
    ∃ W : Set (((Fin n → J.ι) → ℂ) × ((Fin n → J.ι) → ℂ)),
      ZOpen W ∧ W.Nonempty ∧ ∀ u ∈ W,
        ∃ v, AffineTests J.chart (J.affineRow u.1) (J.affineRow u.2) v := by
  obtain ⟨v, hv, hc, hdim⟩ := H.family C hd J.chart J.ratios J.regular_ratios
  let F (x : C.ratPt) := JetRead.rows J.ratios x (v x)
  let U := {x : C.ratPt | x.val.support ∈ J.chart}
  obtain ⟨ht, hp, hq⟩ := JetRead.separates J.gen.hasCoords J.multiplier U
    (fun x _ => J.multiplier_unit _) v hv hn
  obtain ⟨W, ho, hw, hW⟩ := H.nodal hc hdim ht hp hq
  refine ⟨W, ho, hw, fun u hcd => ?_⟩
  obtain ⟨hT, hD, hN⟩ := hW u hcd
  have hi : Set.InjOn F U := fun _ hx _ hy e =>
    J.ratios_injective (by omega) hx hy (congrArg Prod.fst e)
  let f := J.affineRow (u.1)
  let g := J.affineRow (u.2)
  have val (x : C.ratPt) : value f g x = pair u (F x).1 :=
    Prod.ext (J.affineRow_eval _ _) (J.affineRow_eval _ _)
  have der (x : C.ratPt) : slope f g (v x) = pair u (F x).2 :=
    Prod.ext (J.affineRow_derivative _ _ _) (J.affineRow_derivative _ _ _)
  have mem (x : C.ratPt) (hx : x ∈ U) : F x ∈ F '' U := ⟨x, hx, rfl⟩
  refine ⟨v, J.affineRow_regular _, J.affineRow_regular _, hv, ?_, ?_, ?_⟩
  · intro x hx
    rw [der]
    exact hT _ (mem x hx)
  · intro x hx y hy h e
    rw [der, der]
    exact hD _ (mem x hx) _ (mem y hy) (fun r => h (hi hx hy r))
      ((val x).symm.trans (e.trans (val y)))
  · intro x hx y hy z hz e₁ e₂
    rcases hN _ (mem x hx) _ (mem y hy) _ (mem z hz)
        ((val x).symm.trans (e₁.trans (val y))) ((val x).symm.trans (e₂.trans (val z))) with
      e | e | e
    · exact Or.inl (hi hx hy e)
    · exact Or.inr (Or.inl (hi hx hz e))
    · exact Or.inr (Or.inr (hi hy hz e))

/-- Extra tests in the new chart, keeping all the same plane data. -/
structure Vertical (c d : (Fin n → J.ι) → ℂ) : Prop where
  denominator : J.Denominator c
  centre : ∀ x : C.ratPt, x.val.eval (J.planeSection c) = 0 →
    x.val.eval (J.planeSection d) ≠ 0
  poles : ∀ x y : C.ratPt,
    x.val.eval (J.planeSection c) = 0 → y.val.eval (J.planeSection c) = 0 → x ≠ y →
    x.val.eval (J.planeSection d) / x.val.eval J.coord ≠
      y.val.eval (J.planeSection d) / y.val.eval J.coord
  morse : (C.openSub (J.movingChart c)).SimpleMorse
    ((C.openImm (J.movingChart c)).hom.rawMap (J.movingRatio c d))
  separated : J.Separated c d

private def LastTests (c d : (Fin n → J.ι) → ℂ) : Prop :=
  Vertical J c d ∧
    ∀ x y : C.ratPt, x.val.eval J.coord = 0 → y.val.eval J.coord = 0 → x ≠ y →
      (c ⬝ᵥ J.values x) * (d ⬝ᵥ J.values y) ≠ (c ⬝ᵥ J.values y) * (d ⬝ᵥ J.values x)

private theorem last_tests [Smooth C.π] [IsProjective C.π] (H : Inputs) (A : BranchInput)
    (hd : ∀ z, C.π.rdim z = 1) (hn : 7 ≤ n) (c) (hc : J.Denominator c) :
    ∃ V : Set ((Fin n → J.ι) → ℂ), ZOpen V ∧ V.Nonempty ∧
      ∀ᶠ d in generalCoefficients (Fin n → J.ι) ℂ, d ∈ V → LastTests J c d := by
  have pos : 0 < n := by omega
  obtain ⟨V, hv, ne, hsep⟩ := JoiningSection.branch_open H A hc hd hn
  refine ⟨V, hv, ne, ?_⟩
  have hm := J.movingRatio_generally_simple_morse c (by omega)
  have hw := JoiningSection.generally_numerator hc hd pos
  have hp := JoiningSection.generally_distinct_poles hc hd pos
  exact ((hm.and hw).and hp).mono fun d h he =>
    ⟨⟨hc, h.1.2.1, h.2, h.1.1, hsep d he⟩, h.1.2.2⟩

private theorem combine {c d : (Fin n → J.ι) → ℂ}
    (away : ∃ v, AffineTests J.chart (J.affineRow c) (J.affineRow d) v)
    (hc : J.Denominator c) (hr : LastTests J c d) :
    Tests J c d ∧ Vertical J c d :=
  ⟨⟨away, fun x hx he => hc.1 x hx ((J.planeSection_eval c x).trans he), hr.2⟩, hr.1⟩

theorem choose_pencil [Smooth C.π] [IsProjective C.π] (H : Inputs) (A : BranchInput)
    {K : Type} [Field K] [Infinite K] (σ : K →+* ℂ)
    (hd : ∀ z, C.π.rdim z = 1) (hn : 7 ≤ n) :
    ∃ c d : (Fin n → J.ι) → K,
      Tests J (σ ∘ c) (σ ∘ d) ∧ Vertical J (σ ∘ c) (σ ∘ d) := by
  have h₅ : 5 ≤ n := le_trans (by decide : 5 ≤ 7) hn
  have pos : 0 < n := lt_of_lt_of_le (by decide : 0 < 7) hn
  refine (affine_open J H hd h₅).elim fun W h => ?_
  have choice := sequential (P := J.Denominator) (Q := LastTests J) H σ h.1 h.2.1
    (J.generally_denominator hd pos) (last_tests J H A hd hn)
  exact choice.elim fun c hc => hc.elim fun d he =>
    ⟨c, d, combine J (h.2.2 (σ ∘ c, σ ∘ d) he.1) he.2.1 he.2.2⟩

end RowSelection

namespace JoiningSection

variable {K : Type} [Field K] [Infinite K] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
  (J : JoiningSection C P Q n) [Fintype J.ι]
  {D : SchFT ℂ} {σ : K →+* ℂ} (a : SFT.Cart (Sp.map σ) D C)

local instance : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

/-- The same pair gives the finite plane morphism and vertical projection. -/
theorem exists_pencil [Smooth C.π] [IsProjective C.π] (H : RowSelection.Inputs)
    (A : RowSelection.BranchInput) (hd : ∀ z, C.π.rdim z = 1) (hn : 7 ≤ n) :
    ∃ (c d : (Fin n → J.ι) → K) (h : (J.L ^ n).Generates (J.planeTriple c d)),
      IsFinite (planeMap h).hom ∧ RowSelection.Tests (J.baseChange a) (σ ∘ c) (σ ∘ d) ∧
        RowSelection.Vertical (J.baseChange a) (σ ∘ c) (σ ∘ d) := by
  have : Smooth D.π := a.smooth_π
  have : IsProjective D.π := IsProjective.of_isPullback a.pb inferInstance
  obtain ⟨c, d, ht, hv⟩ := RowSelection.choose_pencil (J.baseChange a) H A σ
    (fun z => (a.rdim_π z).trans (hd _)) hn
  have h := J.plane_generates_of_baseChange c d a ht.unit
  exact ⟨c, d, h, planeMap_finite h (by omega), ht, hv⟩

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
