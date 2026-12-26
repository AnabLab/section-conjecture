import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Plus

/-!
# The primitive on the contracted joining component

C2.16a of the curve construction (#2721). Pull back the normalization
at the first branch from the point complex. This keeps its differential
in the comparison of the two representatives.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open CategoryTheory
open OAI.NumberTheory.Transcendence

universe u v w

private theorem pull_apply_comp {D : Type u} [Category.{v} D] (M : Dᵒᵖ ⥤ Cx.{w})
    {A B C : Cell D} (a : A ⟶ B) (b : B ⟶ C) (i : ℤ) (x : (C.coh M).E i) :
    (Cell.pull M (a ≫ b)).f i x = (Cell.pull M a).f i ((Cell.pull M b).f i x) := by
  rw [Cell.pull_comp, Cx.comp_f, AddMonoidHom.comp_apply]

private theorem cochain_plus_ext {D : Type u} [Category.{v} D] (M : Dᵒᵖ ⥤ Cx.{w})
    {A B : Cell D} {i : ℤ} {x y : ((A.plus B).coh M).E i}
    (h₁ : (Cell.pull M (Cell.plus.inl A B)).f i x = (Cell.pull M (Cell.plus.inl A B)).f i y)
    (h₂ : (Cell.pull M (Cell.plus.inr A B)).f i x = (Cell.pull M (Cell.plus.inr A B)).f i y) :
    x = y := by
  have split (z : ((A.plus B).coh M).E i) :
      (Cell.pull M (Cell.plus.fst A B)).f i ((Cell.pull M (Cell.plus.inl A B)).f i z) +
        (Cell.pull M (Cell.plus.snd A B)).f i ((Cell.pull M (Cell.plus.inr A B)).f i z) = z := by
    simpa only [Cell.pull_add, Cx.add_f, AddMonoidHom.add_apply, pull_apply_comp,
      Cell.pull_id, Cx.id_f, AddMonoidHom.id_apply] using
        congrArg (fun a : A.plus B ⟶ A.plus B => (Cell.pull M a).f i z) (Cell.plus.total A B)
  rw [← split x, ← split y, h₁, h₂]

private theorem lift_neg_eq {D : Type u} [Category.{v} D] {T C J : Cell D}
    (p : T ⟶ C) (j : T ⟶ J) :
    Cell.plus.lift p (-j) = p ≫ Cell.plus.inl C J - j ≫ Cell.plus.inr C J := by
  apply Cell.plus.hom_ext <;> simp [Preadditive.sub_comp, Category.assoc]

/-- Descend a degree-one cocycle through contraction of the joining line.
For de Rham cochains use M = Geo.N A. Normalizing the primitive at P keeps
 the Q − P entry y_Q − y_P + F(j_Q) − F(j_P), even for a point complex
with nonzero cochains in degree one. -/
theorem contraction_period {D : Type u} [Category.{v} D] (M : Dᵒᵖ ⥤ Cx.{w})
    {K T C J : Cell D}
    (f : K.plus T ⟶ C.plus J) (p : T ⟶ C) (j : T ⟶ J) (t : J ⟶ T)
    (hsec : j ≫ t = 𝟙 T)
    (hrow : Cell.plus.inr K T ≫ f = Cell.plus.lift p (-j))
    (α : ((C.plus J).coh M).E 1) (y : ((K.plus T).coh M).E 0)
    (hx : (Cx.fiber (Cell.pull M f)).Cycle (Cx.fiber.mk (i := 1) α y))
    (F : (J.coh M).E 0)
    (hF : (J.coh M).d (zero_add 1) F = (Cell.pull M (Cell.plus.inr C J)).f 1 α) :
    let b := Cell.plus.desc (𝟙 C) (t ≫ p)
    let g := Cell.plus.inl K T ≫ f ≫ b
    let yP := (Cell.pull M (Cell.plus.inr K T)).f 0 y
    let H := F - (Cell.pull M t).f 0 (yP + (Cell.pull M j).f 0 F)
    let z := (Cell.pull M (Cell.plus.inl K T)).f 0 y -
      (Cell.pull M (Cell.plus.inl K T ≫ f ≫ Cell.plus.snd C J)).f 0 H
    let x := (Cell.eCone M f 1).symm (Cx.fiber.mk α y)
    let r := (Cell.eCone M g 1).symm
      (Cx.fiber.mk ((Cell.pull M (Cell.plus.inl C J)).f 1 α) z)
    ∃ sq : Cell.plus.fst K T ≫ g = f ≫ b,
      ((Cell.cone g).coh M).Cycle r ∧
      (Cell.pull M (Cell.coneMap f g (Cell.plus.fst K T) b sq)).H 1
        (((Cell.cone g).coh M).cl r) = ((Cell.cone f).coh M).cl x ∧
      ∀ (a : T ⟶ K) (q : T ⟶ C) (k : T ⟶ J), k ≫ t = 𝟙 T →
        a ≫ Cell.plus.inl K T ≫ f = Cell.plus.lift q (-k) →
        (Cell.pull M a).f 0 z =
          (Cell.pull M (a ≫ Cell.plus.inl K T)).f 0 y - yP +
            (Cell.pull M k).f 0 F - (Cell.pull M j).f 0 F := by
  intro b g yP H z x r
  let αC := (Cell.pull M (Cell.plus.inl C J)).f 1 α
  let αJ := (Cell.pull M (Cell.plus.inr C J)).f 1 α
  let β := (Cell.pull M (Cell.plus.snd C J)).f 0 H
  have hbC : Cell.plus.inl C J ≫ b = 𝟙 C := Cell.plus.inl_desc _ _
  have hbJ : Cell.plus.inr C J ≫ b = t ≫ p := Cell.plus.inr_desc _ _
  have ht : j ≫ t ≫ p = p := by rw [← Category.assoc, hsec, Category.id_comp]
  have sq : Cell.plus.fst K T ≫ g = f ≫ b := by
    apply Cell.plus.hom_ext'
    · simp [g]
    · rw [Cell.plus.inr_fst_assoc, Limits.zero_comp, ← Category.assoc, hrow, lift_neg_eq,
        Preadditive.sub_comp]
      simp [Category.assoc, hbC, hbJ, ht]
  have hTf : Cell.plus.inr K T ≫ f ≫ Cell.plus.snd C J = -j := by
    rw [← Category.assoc, hrow, Cell.plus.lift_snd]
  have hcycle := (Cx.fiber.cycle_mk (f := Cell.pull M f) (i := 1) α y).mp hx
  have hy : ((K.plus T).coh M).d (zero_add 1) y = (Cell.pull M f).f 1 α := hcycle.2.symm
  have hdv : (T.coh M).d (zero_add 1) (yP + (Cell.pull M j).f 0 F) =
      (Cell.pull M p).f 1 αC := by
    change (T.coh M).d (zero_add 1)
      ((Cell.pull M (Cell.plus.inr K T)).f 0 y + (Cell.pull M j).f 0 F) = _
    rw [map_add, Cx.Hom.comm, hy, Cx.Hom.comm, hF, ← pull_apply_comp, hrow, lift_neg_eq]
    simp only [Cell.pull_sub, Cx.sub_f, AddMonoidHom.sub_apply, pull_apply_comp, αC]
    abel
  have hdH : (J.coh M).d (zero_add 1) H = αJ - (Cell.pull M (t ≫ p)).f 1 αC := by
    change (J.coh M).d (zero_add 1)
      (F - (Cell.pull M t).f 0 (yP + (Cell.pull M j).f 0 F)) = _
    rw [map_sub, hF, Cx.Hom.comm, hdv, pull_apply_comp]
  have hjH : (Cell.pull M j).f 0 H = -yP := by
    change (Cell.pull M j).f 0
      (F - (Cell.pull M t).f 0 (yP + (Cell.pull M j).f 0 F)) = _
    rw [map_sub, ← pull_apply_comp, hsec, Cell.pull_id, Cx.id_f, AddMonoidHom.id_apply]
    abel
  have hαDiff : α - ((C.plus J).coh M).d (zero_add 1) β = (Cell.pull M b).f 1 αC := by
    apply cochain_plus_ext M
    · simp only [β, map_sub, ← Cx.Hom.comm, ← pull_apply_comp, Cell.plus.inl_snd,
        Cell.pull_zero, Cx.zero_f, AddMonoidHom.zero_apply, map_zero, sub_zero,
        hbC, Cell.pull_id, Cx.id_f, AddMonoidHom.id_apply]
      rfl
    · simp only [β, map_sub, ← Cx.Hom.comm, ← pull_apply_comp, Cell.plus.inr_snd,
        hbJ, Cell.pull_id, Cx.id_f, AddMonoidHom.id_apply]
      rw [hdH]
      change αJ - (αJ - (Cell.pull M (t ≫ p)).f 1 αC) = _
      abel
  have hyDiff : y - (Cell.pull M f).f 0 β = (Cell.pull M (Cell.plus.fst K T)).f 0 z := by
    apply cochain_plus_ext M
    · simp only [β, map_sub, ← pull_apply_comp, Cell.plus.inl_fst,
        Cell.pull_id, Cx.id_f, AddMonoidHom.id_apply]
      rfl
    · simp only [β, map_sub, ← pull_apply_comp, hTf, Cell.plus.inr_fst,
        Cell.pull_zero, Cx.zero_f, AddMonoidHom.zero_apply, Cell.pull_neg, Cx.neg_f,
        AddMonoidHom.neg_apply, hjH]
      change yP - -(-yP) = 0
      abel
  have hdz : (K.coh M).d (zero_add 1) z = (Cell.pull M g).f 1 αC := by
    change (K.coh M).d (zero_add 1) ((Cell.pull M (Cell.plus.inl K T)).f 0 y -
      (Cell.pull M (Cell.plus.inl K T ≫ f ≫ Cell.plus.snd C J)).f 0 H) = _
    rw [map_sub, Cx.Hom.comm, hy, Cx.Hom.comm]
    simp only [g, pull_apply_comp, ← hαDiff, map_sub, Cx.Hom.comm, β]
  have hrFiber : (Cx.fiber (Cell.pull M g)).Cycle (Cx.fiber.mk (i := 1) αC z) :=
    (Cx.fiber.cycle_mk _ _).mpr ⟨hcycle.1.map _, hdz.symm⟩
  have hrCone : ((Cell.cone g).coh M).Cycle r := hrFiber.map (Cell.cohConeIso M g).inv
  have hxCone : ((Cell.cone f).coh M).Cycle x := hx.map (Cell.cohConeIso M f).inv
  let pullCone := Cell.pull M (Cell.coneMap f g (Cell.plus.fst K T) b sq)
  let pullFiber := Cx.fiber.map (Cell.pull M b) (Cell.pull M (Cell.plus.fst K T))
    (Cell.pull_square M f g (Cell.plus.fst K T) b sq)
  have hnat : Cell.eCone M f 1 (pullCone.f 1 r) = pullFiber.f 1 (Cx.fiber.mk αC z) := by
    have he := congrArg (fun a => a.f 1 r)
      (Cell.cohConeIso_naturality M f g (Cell.plus.fst K T) b sq)
    change Cell.eCone M f 1 (pullCone.f 1 r) = pullFiber.f 1 (Cell.eCone M g 1 r) at he
    simpa only [r, AddEquiv.apply_symm_apply] using he
  refine ⟨sq, hrCone, ?_, ?_⟩
  · change pullCone.H 1 (((Cell.cone g).coh M).cl r) = _
    rw [Cx.Hom.H_cl _ hrCone]
    symm
    apply (Cx.cl_eq_cl hxCone (hrCone.map pullCone)).mpr
    apply (Cx.bdry_iff (zero_add (1 : ℤ)) _).mpr
    let η := Cx.fiber.mk (f := Cell.pull M f) (i := 0) β 0
    refine ⟨(Cell.eCone M f 0).symm η, ?_⟩
    apply (Cell.eCone M f 1).injective
    have hη : Cell.eCone M f 1
        (((Cell.cone f).coh M).d (zero_add 1) ((Cell.eCone M f 0).symm η)) =
        (Cx.fiber (Cell.pull M f)).d (zero_add 1) η := by
      change (Cell.cohConeIso M f).hom.f 1
        (((Cell.cone f).coh M).d (zero_add 1) ((Cell.eCone M f 0).symm η)) = _
      rw [← Cx.Hom.comm]
      change (Cx.fiber (Cell.pull M f)).d (zero_add 1)
        (Cell.eCone M f 0 ((Cell.eCone M f 0).symm η)) = _
      rw [AddEquiv.apply_symm_apply]
    rw [hη, map_sub, hnat]
    change (Cx.fiber (Cell.pull M f)).d (zero_add 1) η =
      Cx.fiber.mk α y - pullFiber.f 1 (Cx.fiber.mk αC z)
    apply Cx.fiber.ext
    · simp only [η, pullFiber, Cx.fiber.fst_d, Cx.fiber.fst_mk, Cx.fiber.fst_map, map_sub]
      rw [← hαDiff]
      abel
    · simp only [η, pullFiber, Cx.fiber.snd_d, Cx.fiber.snd_mk, Cx.fiber.fst_mk,
        Cx.fiber.snd_map, Cx.reindex_refl, map_zero, sub_zero, map_sub]
      change (Cell.pull M f).f 0 β = y - (Cell.pull M (Cell.plus.fst K T)).f 0 z
      rw [← hyDiff]
      abel
  · intro a q k hk hattach
    have hksnd : a ≫ (Cell.plus.inl K T ≫ f ≫ Cell.plus.snd C J) = -k := calc
      _ = (a ≫ Cell.plus.inl K T ≫ f) ≫ Cell.plus.snd C J := by simp only [Category.assoc]
      _ = _ := by rw [hattach, Cell.plus.lift_snd]
    have hkH : (Cell.pull M k).f 0 H = (Cell.pull M k).f 0 F -
        (yP + (Cell.pull M j).f 0 F) := by
      change (Cell.pull M k).f 0
        (F - (Cell.pull M t).f 0 (yP + (Cell.pull M j).f 0 F)) = _
      rw [map_sub, ← pull_apply_comp, hk, Cell.pull_id, Cx.id_f, AddMonoidHom.id_apply]
    change (Cell.pull M a).f 0 ((Cell.pull M (Cell.plus.inl K T)).f 0 y -
      (Cell.pull M (Cell.plus.inl K T ≫ f ≫ Cell.plus.snd C J)).f 0 H) = _
    rw [map_sub, ← pull_apply_comp, ← pull_apply_comp, hksnd, Cell.pull_neg, Cx.neg_f,
      AddMonoidHom.neg_apply, hkH]
    abel

end SectionConjecture.LogBound.PlaneAnchor.Relative
