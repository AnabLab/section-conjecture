import SectionConjecture.Phase2.AllHigh.EndomorphismRank
import SectionConjecture.Phase2.AllHigh.CountableOpens

/-! # Dimension and functoriality of tangent spaces -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory SAV
open scoped MonObj

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection

/-- The tangent space at a complex point of an irreducible closed subset has at least
its Krull dimension, as used in §3, `lem:ax-product`, of *The Abelian Zilber–Pink
Conjecture* (24 September 2026). Compare its dimension with that at a smooth point
in a relative open neighbourhood. -/
theorem dimN_le_finrank_tangentSpaceAt {A : AbVar ℂ} {V : Set A.sch.left}
    (hV : IsClosed V) (hVi : IsIrreducible V) {z : A.Point ℂ} (hz : image z ∈ V) :
    dimN V ≤ Module.finrank ℂ (tangentSpaceAt V z) := by
  obtain ⟨U, hU, hzU, hdim⟩ :=
    exists_open_tangent_intersection hz (⊤ : Submodule ℂ (LieC A))
  obtain ⟨W, hW, hWne, hsm⟩ := exists_open_endomorphism_rank hV hVi 1
  let F : Bool → Set V := fun b => if b then W else U
  have hFo : ∀ b, IsOpen (F b) := by
    intro b
    cases b
    · exact hU
    · exact hW
  have hFn : ∀ b, (F b).Nonempty := by
    intro b
    cases b
    · exact ⟨⟨image z, hz⟩, hzU⟩
    · exact hWne
  obtain ⟨x, hx, hxF⟩ := exists_point_mem_countable_opens hV hVi F hFo hFn
  have hs : IsSmoothPoint V x := (hsm x hx (hxF true)).1
  have he : dimN V = Module.finrank ℂ (tangentSpaceAt V x) := by
    exact_mod_cast (dimN_eq hVi).trans hs.2.symm
  rw [he]
  have hb := hdim x hx (hxF false)
  rw [inf_top_eq, inf_top_eq] at hb
  exact hb

private theorem shift_zero_image (A : AbVar ℂ) (V : Set A.sch.left) :
    (shift (0 : A.Point ℂ)).left '' V = V := by
  have h : shift (0 : A.Point ℂ) = 𝟙 A.sch := by
    change (𝟙 A.sch) / (base A ≫ 1) = _
    rw [MonObj.comp_one, div_one]
  rw [h, Over.id_left]
  exact Set.image_id V

/-- Moving the subset by translation identifies its tangent space at the origin with
the translated tangent space of the original subset. -/
theorem tangentSpaceAt_shift_zero {A : AbVar ℂ} (Z : Set A.sch.left) (w : A.Point ℂ) :
    tangentSpaceAt ((shift w).left '' Z) 0 = tangentSpaceAt Z w := by
  ext v
  change (∀ s : A.sch.left.Raw, LocalEquation A.sch.left
    ((shift (0 : A.Point ℂ)).left '' ((shift w).left '' Z)) (image (0 : A.Point ℂ)) s →
    v.raw s = 0) ↔ (∀ s : A.sch.left.Raw,
      LocalEquation A.sch.left ((shift w).left '' Z) (image (0 : A.Point ℂ)) s → v.raw s = 0)
  rw [shift_zero_image]

/-- A represented homomorphism mapping one subset into another maps their tangent
spaces at the origin by its Lie map. -/
theorem lieMap_mem_tangentSpaceAt_zero {B A : AbVar ℂ} {f : B.Point ℂ →+ A.Point ℂ}
    (hf : Represented f) {V : Set B.sch.left} {Z : Set A.sch.left}
    (h : Set.MapsTo hf.choose.left V Z) :
    ∀ v ∈ tangentSpaceAt V 0, lieMap hf v ∈ tangentSpaceAt Z 0 := by
  have hzero : hf.choose.left (image (0 : B.Point ℂ)) = image (0 : A.Point ℂ) := by
    have he := hf.choose_spec 0
    rw [map_zero] at he
    unfold image
    rw [he]
    rfl
  intro v hv s hs
  have he : LocalEquation A.sch.left ((shift (0 : A.Point ℂ)).left '' Z)
      (image (0 : A.Point ℂ)) s := hs
  rw [shift_zero_image] at he
  have hp := he.pull hf.choose.left hzero h
  rw [lieMap_raw hf hf.choose_spec]
  apply hv (hf.choose.left.rawMap s)
  change LocalEquation B.sch.left ((shift (0 : B.Point ℂ)).left '' V)
    (image (0 : B.Point ℂ)) (hf.choose.left.rawMap s)
  simpa only [shift_zero_image] using hp

end SectionConjecture.Phase2.AllHigh
