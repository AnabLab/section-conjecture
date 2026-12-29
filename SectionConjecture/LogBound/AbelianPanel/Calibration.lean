import SectionConjecture.LogBound.AbelianPanel.Frame
import SectionConjecture.LogBound.AbelianPanel.Specified

/-!
# Calibration by a map of two-section cones

Correct each de Rham lift by a boundary class so that its pullback is the
specified relative class. No projectivity of the auxiliary variety is needed.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell Module
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

section

variable {H : Hall} {X Z : SchFT H.A} {s₀ s₁ : SFT.base (Sp H.A) ⟶ X}
    {t₀ t₁ : SFT.base (Sp H.A) ⟶ Z} {p : X ⟶ Z} (h₀ : s₀ ≫ p = t₀) (h₁ : s₁ ≫ p = t₁)

include h₀ h₁ in
lemma difference_square :
    𝟙 _ ≫ difference t₀ t₁ = difference s₀ s₁ ≫ singleMap p := by
  simp only [Category.id_comp, difference, singleZ_sub, singleZ_of, Preadditive.sub_comp,
    ← singleMap_comp, h₀, h₁]

/-- The map preserves both named sections. -/
def onSections : pointsCell s₀ s₁ ⟶ pointsCell t₀ t₁ :=
  coneMap _ _ (𝟙 _) (singleMap p) (difference_square h₀ h₁)

section

variable (P : (SchFT H.A)ᵒᵖ ⥤ Cx.{0})

private lemma pull_δ (x) :
    (pull P (onSections h₀ h₁)).H 1
        (coneδ P (difference t₀ t₁) (show (0 : ℤ) + 1 = 1 from rfl) x) =
      coneδ P (difference s₀ s₁) (show (0 : ℤ) + 1 = 1 from rfl) x := by
  have h := DFunLike.congr_fun ((coneLES_naturality P _ _ _ _
    (difference_square h₀ h₁)).comm_δ (show (0 : ℤ) + 1 = 1 from rfl)) x
  rw [pull_id, Cx.id_H, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at h
  exact h.symm

private lemma pull_cut (x) :
    (pull P (inCone (difference s₀ s₁))).H 1 ((pull P (onSections h₀ h₁)).H 1 x) =
      (pull P (singleMap p)).H 1 ((pull P (inCone (difference t₀ t₁))).H 1 x) := by
  have h := DFunLike.congr_fun ((coneLES_naturality P _ _ _ _
    (difference_square h₀ h₁)).comm_f 1) x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at h
  exact h

end

lemma pull_boundary (x) :
    pullN 1 (onSections h₀ h₁) (boundary t₀ t₁ x) = boundary s₀ s₁ x :=
  pull_δ h₀ h₁ (Geo.N H.A) x

lemma restrict_pull (x) :
    restrictN s₀ s₁ (pullN 1 (onSections h₀ h₁) x) =
      pullN 1 (singleMap p) (restrictN t₀ t₁ x) :=
  pull_cut h₀ h₁ (Geo.N H.A) x

end

variable {H : Hall} {G : AGp (Sp H.E)}
    {Y : G.pt (Sp.pt (algebraMap H.E H.A))} {ι : Type}
    {X : SchFT H.A} {s₀ s₁ : SFT.base (Sp H.A) ⟶ X} {p : X ⟶ overHall G}

private lemma adjusted_basis {R L M N D T ι : Type} [CommRing R] [AddCommGroup L] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup D] [Module R L] [Module R M] [Module R N] [Module R D]
    [AddCommGroup T] [Module R T]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (f' : L →ₗ[R] D) (g' : D →ₗ[R] T)
    (p : M →ₗ[R] D) (q : N →ₗ[R] T)
    (inj : Function.Injective f) (h : Function.Exact f g) (h' : Function.Exact f' g') (hg : Function.Surjective g)
    (hf : ∀ x, p (f x) = f' x) (hc : ∀ x, g' (p x) = q (g x))
    (e : Basis Unit R L) (r : Basis ι R N) {u : L} {v : ι → N}
    (he : e () = u) (hr : ∀ i, r i = v i) (w : ι → D) (hw : ∀ j, g' (w j) = q (v j)) :
    ∃ c : Basis (Unit ⊕ ι) R M, c (.inl ()) = f u ∧
      (∀ j, g (c (.inr j)) = v j) ∧ ∀ j, p (c (.inr j)) = w j := by
  choose x hx hw' using fun j => adjust_lift f g f' g' p q h h' hg hf hc
    (r j) (w j) (by rw [hr]; exact hw j)
  obtain ⟨c, hc₀, hc'⟩ := specified_basis f g inj h e r x hx
  exact ⟨c, by rw [hc₀, he], fun j => by rw [hc', hx, hr], fun j => by rw [hc', hw']⟩

set_option maxHeartbeats 400000 in
private lemma calibrated_basis (h : G.AbVar)
    (d : Basis ι H.E ((single G.alg).HN 1))
    (h₀ : s₀ ≫ p = sectionOf G 0) (h₁ : s₁ ≫ p = sectionOf G Y)
    (w : ι → (pointsCell s₀ s₁).HN 1)
    (hw : ∀ j, restrictN s₀ s₁ (w j) = pullN 1 (singleMap p)
      ((Along.singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1 (d j))) :
    ∃ c : Basis (Unit ⊕ ι) H.A ((pointsCell (sectionOf G 0) (sectionOf G Y)).HN 1),
      c (.inl ()) = boundary (sectionOf G 0) (sectionOf G Y)
        ((Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0 (fieldUnit H ())) ∧
      (∀ j, restrictN (sectionOf G 0) (sectionOf G Y) (c (.inr j)) =
        (Along.singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1 (d j)) ∧
      ∀ j, pullN 1 (onSections h₀ h₁) (c (.inr j)) = w j := by
  have := h.smooth
  have := h.projective
  obtain ⟨e, he⟩ := pointFrame H
  obtain ⟨r, hr⟩ := cartFrame (t := algebraMap H.E H.A)
    (Along.isCart_singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A))))
    (compact_coho (H := H) (B := G.alg) 1) d
  obtain ⟨inj, ex, sur⟩ := abelian_exact Y h
  have ex' : Function.Exact (boundary s₀ s₁) (restrictN s₀ s₁) :=
    (coneLES (Geo.N H.A) (difference s₀ s₁)).left (show (0 : ℤ) + 1 = 1 from rfl)
  exact adjusted_basis (boundary (sectionOf G 0) (sectionOf G Y))
    (restrictN (sectionOf G 0) (sectionOf G Y)) (boundary s₀ s₁) (restrictN s₀ s₁)
    (pullN 1 (onSections h₀ h₁)) (pullN 1 (singleMap p)) inj ex ex' sur
    (pull_boundary h₀ h₁) (restrict_pull h₀ h₁) e r (he ()) hr w hw

variable [Fintype ι] [DecidableEq ι]

/-- On the auxiliary variety choose relative classes whose restrictions are the
pullbacks of the prescribed absolute basis. The frame can be chosen to pull
back to those very classes. -/
theorem calibrated (h : G.AbVar) (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (d : Basis ι H.E ((single G.alg).HN 1))
    (h₀ : s₀ ≫ p = sectionOf G 0) (h₁ : s₁ ≫ p = sectionOf G Y)
    (w : ι → (pointsCell s₀ s₁).HN 1)
    (hw : ∀ j, restrictN s₀ s₁ (w j) = pullN 1 (singleMap p)
      ((Along.singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1 (d j))) :
    ∃ F : Framed Y a d, ∀ j, pullN 1 (onSections h₀ h₁) (F.c (.inr j)) = w j := by
  obtain ⟨c, hc, hc', hw'⟩ := calibrated_basis h d h₀ h₁ w hw
  obtain ⟨b, hb, hb'⟩ := abelian_betti h Y H.zero a
  obtain ⟨m, P, hm, hf, hs⟩ := exists_panel 2 (compatible_eCell G h Y) 1 b c
  let F : Framed Y a d :=
    ⟨m, c, P, hf, hs, by rw [hm, hb], fun j => by rw [hm, hb'], hc, hc'⟩
  refine ⟨F, ?_⟩
  change ∀ j, pullN 1 (onSections h₀ h₁) (c (.inr j)) = w j
  exact hw'

end SectionConjecture.LogBound.AbelianPanel
