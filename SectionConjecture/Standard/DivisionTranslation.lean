import SectionConjecture.Foundations.Jacobian
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Descent
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic

/-!
# Stabilizer of the pointed component of a division cover

In §2 (intnorms.tex l.13–15), translate any family of points on the pointed component by
the difference of two families over the same base point. The result remains on the
component since the translation takes one of the two families to the other.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture.Standard

open AbelianVariety.Hom

section

open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

variable {k : Type} [Field k] {C U V : Over (Spec (.of k))}

/-- If two maps into the parameter space have the same first coordinate, the images under
`f` lie on the same side of any clopen decomposition of the target. -/
theorem exists_lift_of_clopen [GeometricallyConnected U.hom]
    (e : U ⟶ C) [IsOpenImmersion e.left] (he : IsClosed (Set.range e.left))
    (f : V ⨯ U ⟶ C) (a b : V ⟶ U)
    (h : ∃ c : V ⟶ U, c ≫ e = prod.lift (𝟙 V) a ≫ f) :
    ∃ d : V ⟶ U, d ≫ e = prod.lift (𝟙 V) b ≫ f := by
  let p := (prod.fst : V ⨯ U ⟶ V).left
  have hp : GeometricallyConnected p :=
    MorphismProperty.of_isPullback (prod_pb V U).flip inferInstance
  have ht : IsClopen (f.left ⁻¹' Set.range e.left) :=
    ⟨he.preimage f.left.continuous, e.left.isOpenMap.isOpen_range.preimage f.left.continuous⟩
  let i (x : V ⟶ U) := (prod.lift (𝟙 V) x).left
  have hi (x : V ⟶ U) (v : V.left) : i x v ∈ p ⁻¹' {v} := by
    have hh : i x ≫ p = 𝟙 V.left := congrArg Over.Hom.left (prod.lift_fst (𝟙 V) x)
    change p (i x v) = v
    rw [← Scheme.Hom.comp_apply, hh]
    rfl
  obtain ⟨c, hc⟩ := h
  let g := prod.lift (𝟙 V) b ≫ f
  have hr : Set.range g.left ⊆ Set.range e.left := by
    rintro _ ⟨v, rfl⟩
    have h₁ : i a v ∈ f.left ⁻¹' Set.range e.left := by
      exact ⟨c.left v, congrArg (fun u : V ⟶ C ↦ u.left v) hc⟩
    exact (p.isConnected_preimage_singleton v).isPreconnected.subset_isClopen ht
      ⟨_, hi a v, h₁⟩ (hi b v)
  let d := IsOpenImmersion.lift e.left g.left hr
  have hd : d ≫ e.left = g.left := IsOpenImmersion.lift_fac _ _ _
  have hw : d ≫ U.hom = V.hom := by
    rw [← Over.w e, ← Category.assoc, hd, Over.w]
  exact ⟨Over.homMk d hw, Over.OverMorphism.ext hd⟩

end

variable {k : Type} [Field k] {C U V X : Over (Spec (.of k))} {A : AbelianVariety k}
  {a : X ⟶ A.toOver} {N : ℕ}

private theorem toOverHom_pow_mulBy (f : V ⟶ A.toOver) (n : ℕ) :
    f ≫ toOverHom (AbelianVariety.mulBy A n) = f ^ n := by
  have hp (g : A ⟶ A) (m : ℕ) : toOverHom (g ^ m) = toOverHom g ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, toOverHom_mul, ih, pow_succ]
  rw [AbelianVariety.mulBy_eq_zpow, zpow_natCast, hp, toOverHom_id,
    MonObj.comp_pow, Category.comp_id]

/-- On a clopen geometrically connected subcover, differences in a single fiber act by
translations on all fibers. -/
theorem exists_shift_of_geometricallyConnected
    {c : C ⟶ X} {d : C ⟶ A.toOver}
    (hc : IsPullback c d a (toOverHom (AbelianVariety.mulBy A N)))
    (e : U ⟶ C) [IsOpenImmersion e.left] (he : IsClosed (Set.range e.left))
    [GeometricallyConnected U.hom]
    (y z w : V ⟶ U) (hyz : y ≫ (e ≫ c) = z ≫ (e ≫ c)) :
    ∃ r : V ⟶ U, r ≫ (e ≫ c) = w ≫ (e ≫ c) ∧
      r ≫ (e ≫ d) = (w ≫ (e ≫ d)) * ((y ≫ (e ≫ d))⁻¹ * (z ≫ (e ≫ d))) := by
  let p := e ≫ c
  let u := e ≫ d
  let t := (y ≫ u)⁻¹ * (z ≫ u)
  have heq (b : V ⟶ U) : (b ≫ u) ^ N = (b ≫ p) ≫ a := by
    rw [← toOverHom_pow_mulBy]
    simp only [u, p, Category.assoc, hc.w]
  have ht : t ^ N = 1 := by
    change y ≫ p = z ≫ p at hyz
    unfold t
    rw [mul_pow, inv_pow, heq, heq, hyz, inv_mul_cancel]
  let f₁ : V ⨯ U ⟶ X := prod.snd ≫ p
  let f₂ : V ⨯ U ⟶ A.toOver := (prod.snd ≫ u) * (prod.fst ≫ t)
  have hdiv : f₁ ≫ a = f₂ ≫ toOverHom (AbelianVariety.mulBy A N) := by
    rw [toOverHom_pow_mulBy]
    unfold f₂
    rw [mul_pow, ← MonObj.comp_pow t, ht, MonObj.comp_one, mul_one]
    rw [← toOverHom_pow_mulBy]
    simp only [u, f₁, p, Category.assoc, hc.w]
  let f := hc.lift f₁ f₂ hdiv
  have hf₁ (b : V ⟶ U) : prod.lift (𝟙 V) b ≫ f ≫ c = b ≫ p := by
    simp only [f, hc.lift_fst, f₁, prod.lift_snd_assoc]
  have hf₂ (b : V ⟶ U) : prod.lift (𝟙 V) b ≫ f ≫ d = (b ≫ u) * t := by
    simp only [f, hc.lift_snd, f₂, MonObj.comp_mul, prod.lift_snd_assoc,
      prod.lift_fst_assoc, Category.id_comp]
  have hz : z ≫ e = prod.lift (𝟙 V) y ≫ f := by
    apply hc.hom_ext
    · rw [Category.assoc, Category.assoc, hf₁]
      exact hyz.symm
    · rw [Category.assoc, Category.assoc, hf₂]
      simp only [t, u, mul_inv_cancel_left]
  obtain ⟨r, hr⟩ := exists_lift_of_clopen e he f y w ⟨z, hz⟩
  refine ⟨r, ?_, ?_⟩
  · rw [← Category.assoc, hr, Category.assoc, hf₁]
  · rw [← Category.assoc, hr, Category.assoc, hf₂]

open CartesianMonoidalCategory

/-- If all differences between lifts in one fiber act by translations on every fiber,
the pointed fiber is closed under the group operations and contains all such differences. -/
theorem pointedFiber_subgroup_of_shift {k : Type} [Field k]
    {X U : Over (Spec (.of k))} (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (A : AbelianVariety k) (p : U ⟶ X) (u : U ⟶ A.toOver)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ U) (hx : x ≫ p = x₀) (hu : x ≫ u = 1)
    (shift : ∀ {V : Over (Spec (.of k))} (y z w : V ⟶ U), y ≫ p = z ≫ p →
      ∃ r : V ⟶ U, r ≫ p = w ≫ p ∧ r ≫ u = (w ≫ u) * ((y ≫ u)⁻¹ * (z ≫ u))) :
    let H := pullback x₀ p
    let j := pullback.snd x₀ p ≫ u
    (∀ {V : Over (Spec (.of k))}, ∃ e : V ⟶ H, e ≫ j = 1) ∧
      (∀ {V : Over (Spec (.of k))} (a : V ⟶ H), ∃ b : V ⟶ H, b ≫ j = (a ≫ j)⁻¹) ∧
      (∀ {V : Over (Spec (.of k))} (a b : V ⟶ H), ∃ c : V ⟶ H, c ≫ j = (a ≫ j) * (b ≫ j)) ∧
      (∀ {V : Over (Spec (.of k))} (y z : V ⟶ U), y ≫ p = z ≫ p →
        ∃ h : V ⟶ H, h ≫ j = (y ≫ u)⁻¹ * (z ≫ u)) := by
  let H := pullback x₀ p
  let s : H ⟶ U := pullback.snd x₀ p
  let e (V : Over (Spec (.of k))) : V ⟶ U := toUnit V ≫ x
  have he_p (V : Over (Spec (.of k))) : e V ≫ p = toUnit V ≫ x₀ := by
    simp only [e, Category.assoc, hx]
  have he_u (V : Over (Spec (.of k))) : e V ≫ u = 1 := by
    simp only [e, Category.assoc, hu, MonObj.comp_one]
  have hs {V : Over (Spec (.of k))} (a : V ⟶ H) : (a ≫ s) ≫ p = e V ≫ p := by
    rw [he_p, Category.assoc]
    change a ≫ pullback.snd x₀ p ≫ p = toUnit V ≫ x₀
    rw [← pullback.condition, ← Category.assoc, toUnit_unique (a ≫ pullback.fst x₀ p)]
  have lift {V : Over (Spec (.of k))} {r : V ⟶ U} (hr : r ≫ p = e V ≫ p) :
      ∃ h : V ⟶ H, h ≫ (s ≫ u) = r ≫ u := by
    refine ⟨pullback.lift (toUnit V) r ((he_p V).symm.trans hr.symm), ?_⟩
    simp only [s, pullback.lift_snd_assoc]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V
    obtain ⟨h, hh⟩ := lift (r := e V) rfl
    exact ⟨h, hh.trans (he_u V)⟩
  · intro V a
    obtain ⟨r, hr, hru⟩ := shift (a ≫ s) (e V) (e V) (hs a)
    obtain ⟨b, hb⟩ := lift hr
    exact ⟨b, hb.trans (by simpa only [he_u, Category.assoc, one_mul, mul_one] using hru)⟩
  · intro V a b
    obtain ⟨r, hr, hru⟩ := shift (e V) (b ≫ s) (a ≫ s) (hs b).symm
    obtain ⟨c, hc⟩ := lift (hr.trans (hs a))
    exact ⟨c, hc.trans (by simpa only [he_u, Category.assoc, inv_one, one_mul] using hru)⟩
  · intro V y z hyz
    obtain ⟨r, hr, hru⟩ := shift y z (e V) hyz
    obtain ⟨h, hh⟩ := lift hr
    exact ⟨h, hh.trans (by simpa only [he_u, one_mul] using hru)⟩

end SectionConjecture.Standard
