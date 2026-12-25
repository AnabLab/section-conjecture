import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EffectiveEpiFunctionDescent
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProperFunctionsEq
import SectionConjecture.Standard.RelativePicFunctor

/-!
# Constancy of global functions and the Čech kernel

For a faithfully flat quasi-compact cover with a lift of the section, the Čech difference
can be augmented by the value on the section. Its kernel is zero exactly when all functions
come from the base.
-/

namespace SectionConjecture.RelPic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.EffectiveEpiFunctionDescent

/-- Global functions on a proper geometrically reduced and geometrically connected scheme over
a field are the base constants when there is a rational point. This is the fibre calculation
for relative Picard representability (Bosch–Lütkebohmert–Raynaud, *Néron Models*, §8.1). -/
theorem isIso_appTop_field {k : Type} [Field k] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k))
    [IsProper f] [GeometricallyReduced f] [GeometricallyConnected f]
    (s : Spec (.of k) ⟶ Y) (hs : s ≫ f = 𝟙 _) : IsIso f.appTop := by
  let A := Over.mk f
  have : IsProper A.hom := ‹IsProper f›
  have : ConnectedSpace A.left := GeometricallyConnected.connectedSpace_of_subsingleton f
  have : IsReduced A.left :=
    GeometricallyReduced.geometrically_isReduced (f := f) (𝟙 (Spec (.of k))) (𝟙 Y) f
      IsPullback.of_id_fst
  exact ProperFunctionsEq.Construction.ProperFunctions.isIso_appTop_of_section A s hs

section Cech

variable {S X Y W : Scheme.{0}} (f : X ⟶ S) (p : Y ⟶ X) (s : S ⟶ Y)
  (hs : s ≫ p ≫ f = 𝟙 S)
  {a b : W ⟶ Y} (h : IsPullback a b p p)

include hs in
private theorem appTop_eval_pullback (r : Γ(S, ⊤)) :
    s.appTop (p.appTop (f.appTop r)) = r := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, Category.assoc, hs,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

include hs h

/-- If global functions on the family come from the base, a function on its fpqc cover
is zero if its Čech difference plus the pullback of its value on the section vanishes.
This is the degree-zero part of the rigidified descent in the relative Picard criterion
(Bosch–Lütkebohmert–Raynaud, *Néron Models*, §8.1). -/
theorem cech_zero_of_isIso [Flat p] [Surjective p] [QuasiCompact p]
    (hi : IsIso f.appTop) (x : Γ(Y, ⊤))
    (hx : a.appTop x - b.appTop x + (a ≫ p ≫ f ≫ s).appTop x = 0) : x = 0 := by
  let d := h.lift s s rfl
  have hda : d ≫ a = s := h.lift_fst s s rfl
  have hdb : d ≫ b = s := h.lift_snd s s rfl
  have hds : d ≫ a ≫ p ≫ f ≫ s = s := by
    calc
      d ≫ a ≫ p ≫ f ≫ s = (s ≫ p ≫ f) ≫ s := by
        rw [← Category.assoc d a, hda]
        simp only [Category.assoc]
      _ = s := by rw [hs, Category.id_comp]
  have hsx : s.appTop x = 0 := by
    have he := congrArg (fun z : Γ(W, ⊤) => d.appTop z) hx
    simpa only [map_add, map_sub, map_zero, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      hda, hdb, hds, sub_self, zero_add] using he
  have hab : a.appTop x = b.appTop x := by
    apply sub_eq_zero.mp
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsx, map_zero, add_zero] using hx
  have hh : (pullback.fst p p).appTop x = (pullback.snd p p).appTop x := by
    rw [← h.isoPullback_inv_fst, ← h.isoPullback_inv_snd]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hab]
  obtain ⟨y, hy, _⟩ := effectiveEpi_existsUnique_globalFunction p x hh
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso f.appTop).surjective y
  have her : p.appTop (f.appTop r) = x := congrArg p.appTop hr |>.trans hy
  have hzero : r = 0 := by rw [← appTop_eval_pullback f p s hs r, her, hsx]
  rw [← her, hzero, map_zero, map_zero]

/-- Vanishing of the normalized Čech kernel implies constancy of global functions.
Subtract the base pullback of a function's value on the section and apply the kernel
condition (Bosch–Lütkebohmert–Raynaud, *Néron Models*, §8.1). -/
theorem isIso_of_cech_zero [Flat p] [Surjective p] [QuasiCompact p]
    (hi : ∀ x : Γ(Y, ⊤),
      a.appTop x - b.appTop x + (a ≫ p ≫ f ≫ s).appTop x = 0 → x = 0) : IsIso f.appTop := by
  apply (ConcreteCategory.isIso_iff_bijective f.appTop).mpr
  refine ⟨?_, ?_⟩
  · intro r r' he
    simpa only [appTop_eval_pullback f p s hs] using
      congrArg (fun z : Γ(X, ⊤) => s.appTop (p.appTop z)) he
  · intro y
    let r := s.appTop (p.appTop y)
    let x := p.appTop y - p.appTop (f.appTop r)
    have hab (z : Γ(X, ⊤)) : a.appTop (p.appTop z) = b.appTop (p.appTop z) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h.w,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have hx : a.appTop x = b.appTop x := by simp only [x, map_sub, hab]
    have hsx : s.appTop x = 0 := by
      change s.appTop (p.appTop y - p.appTop (f.appTop r)) = 0
      rw [map_sub, appTop_eval_pullback f p s hs]
      exact sub_self r
    have hzero := hi x (by
      simp only [hx, sub_self, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsx, map_zero,
        add_zero])
    exact ⟨r, effectiveEpi_appTop_injective p (sub_eq_zero.mp hzero).symm⟩

end Cech

end SectionConjecture.RelPic
