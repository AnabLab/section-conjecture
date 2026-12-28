import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global

/-!
# The two affine charts on the plane model

Coordinates of the homogeneous equation are in order Y,Z,X. The integration
chart is number 1, with x and y the ratios numbered 2 and 0. The other chart
is number 2, with t and r the ratios numbered 1 and 0.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory MvPolynomial

variable {R : Type} [CommRing R] {d : ℕ} (c : Terms d → R)

/-- Standard projective open, restricted to the plane equation. -/
abbrev chartOpen (i : Fin 3) : (model c).X.Opens := (model c).j ⁻¹ᵁ PSpace.chart i

variable [IsNoetherianRing R]

/-- The open chart with the indicated homogeneous coordinate invertible. -/
abbrev patch (i : Fin 3) : SchFT R := (model c).sft.openSub (chartOpen c i)

/-- Inclusion of the specified chart into the original plane model. -/
abbrev incl (i : Fin 3) : patch c i ⟶ (model c).sft :=
  (model c).sft.openImm (chartOpen c i)

private lemma liesOver (i : Fin 3) :
    ⊤ ≤ ((incl c i).hom ≫ (model c).j) ⁻¹ᵁ PSpace.chart i :=
  fun x _ => x.property

/-- The j-th coordinate divided by the i-th coordinate. -/
def ratio (i j : Fin 3) : Γ((patch c i).X, ⊤) :=
  (((incl c i).hom ≫ (model c).j).appLE _ ⊤ (liesOver c i)) (PSpace.ratio i j)

variable {i : Fin 3}

/-- The homogeneous point lies in the chosen chart, over any test ring. -/
theorem inChart_patch {A : Type} [CommRing A] (x : (patch c i).X.pt A) :
    PSpace.InChart ((model c).j.pt ((incl c i).hom.pt x)) i :=
  fun p _ => liesOver c i (show x.hom p ∈ (⊤ : (patch c i).X.Opens) from trivial)

/-- Evaluation gives the normalized vector over any test ring. -/
theorem eval_ratio_norm {A : Type} [CommRing A] (x : (patch c i).X.pt A) (j : Fin 3) :
    x.evalΓ (ratio c i j) =
      PSpace.normVec i ((model c).j.pt ((incl c i).hom.pt x)) j := by
  have hi := inChart_patch c x
  rw [← Scheme.pt.pt_comp] at hi ⊢
  rw [hi.normVec_def, Scheme.pt.evalΓ_def]
  apply congrArg Sp.global.symm
  let f := (incl c i).hom ≫ (model c).j
  change x.hom.app ⊤ (f.appLE _ ⊤ (liesOver c i) (PSpace.ratio i j)) = _
  rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
  rfl

/-- Read the two ratios on the actual fibre without a chosen normalization. -/
theorem eval_ratio {K : Type} [Field K] (x : (patch c i).X.pt K)
    {v : Fin 3 → K} (h : PSpace.Rep ((model c).j.pt ((incl c i).hom.pt x)) v)
    (j : Fin 3) : x.evalΓ (ratio c i j) = v j / v i := by
  rw [eval_ratio_norm]
  have hi := inChart_patch c x
  exact (eq_div_iff (h.inChart_iff.mp hi).ne_zero).mpr
    ((mul_comm _ _).trans (h.mul_normVec hi j))

theorem ratio_self (i : Fin 3) : ratio c i i = 1 := by
  apply Scheme.ext_evalΓ_local
  intro A _ _ x
  rw [eval_ratio_norm, (inChart_patch c x).normVec_self, map_one]

/-- The equation holds in the section ring, including on nonreduced fibres. -/
theorem patch_equation (i : Fin 3) :
    eval₂ (Sp.adj (patch c i).π) (ratio c i) (form c) = 0 := by
  apply Scheme.ext_evalΓ_local
  intro A _ _ x
  let y := (incl c i).hom.pt x
  have eq : x.evalΓ.comp (Sp.adj (patch c i).π) = ((model c).π.pt y).toRingHom := by
    ext a
    rw [RingHom.comp_apply, Scheme.pt.evalΓ_adj]
    change (((incl c i).hom ≫ (model c).π).pt x).toRingHom a = _
    rw [Scheme.pt.pt_comp]
  rw [hom_eval₂, map_zero, eq, funext (eval_ratio_norm c x)]
  exact (point_iff c _ (inChart_patch c x).rep).mp ⟨⟨y, rfl⟩, rfl⟩

/-- Intersection of the two affine opens. -/
abbrev overlap : SchFT R :=
  (model c).sft.openSub (chartOpen c 1 ⊓ chartOpen c 2)

/-- Restriction from the integration chart. -/
abbrev toZ : overlap c ⟶ patch c 1 := (model c).sft.openIncl inf_le_left

/-- Restriction from the chart at infinity. -/
abbrev toX : overlap c ⟶ patch c 2 := (model c).sft.openIncl inf_le_right

theorem overlap_pullback :
    IsPullback (toZ c).hom (toX c).hom (incl c 1).hom (incl c 2).hom :=
  isPullback_opens_inf (chartOpen c 1) (chartOpen c 2)

/-- A unit leading coefficient excludes the only point outside both charts. -/
theorem patch_excision (h : IsUnit (eval ![1, 0, 0] (form c))) :
    IsOpenExcision (incl c 1).hom (incl c 2).hom := by
  apply IsOpenExcision.of_or
  intro x
  let q := (model c).X.ptRes x
  let v := (model c).j.pt q
  have mem (a : Fin 3) : PSpace.InChart v a ↔ x ∈ Set.range (incl c a).hom := by
    rw [PSpace.inChart_iff]
    have eq : v.support = (model c).j x := by
      unfold v
      rw [Scheme.pt.support_pt]
      simp [q]
    rw [eq]
    exact ⟨fun hm => ⟨⟨x, hm⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  rw [← mem, ← mem]
  by_contra! bad
  have h₀ : PSpace.InChart v 0 := by
    obtain ⟨i, hi⟩ := PSpace.exists_inChart v
    fin_cases i
    · exact hi
    · exact (bad.1 hi).elim
    · exact (bad.2 hi).elim
  have h₁ := mt (h₀.isUnit_normVec_iff 1).mp bad.1
  have h₂ := mt (h₀.isUnit_normVec_iff 2).mp bad.2
  rw [isUnit_iff_ne_zero, not_not] at h₁ h₂
  have hv : PSpace.normVec 0 v = ![1, 0, 0] := by
    funext i
    fin_cases i
    · exact h₀.normVec_self
    · exact h₁
    · exact h₂
  let f := ((model c).π.pt q).toRingHom
  have he : eval₂ f (PSpace.normVec 0 v) (form c) = 0 :=
    (point_iff c _ h₀.rep).mp ⟨⟨q, rfl⟩, rfl⟩
  apply (h.map f).ne_zero
  rw [hv] at he
  change f (eval₂ (RingHom.id R) ![1, 0, 0] (form c)) = 0
  rw [hom_eval₂, RingHom.comp_id]
  have hv' : (fun i => f (![1, 0, 0] i)) = ![1, 0, 0] := by
    funext i
    fin_cases i <;> simp
  rw [hv', he]

/-- Ratio transition on the scheme-theoretic overlap. -/
theorem ratio_overlap (j : Fin 3) :
    (toX c).hom.appTop.hom (ratio c 2 1) * (toZ c).hom.appTop.hom (ratio c 1 j) =
      (toX c).hom.appTop.hom (ratio c 2 j) := by
  apply Scheme.ext_evalΓ_local
  intro A _ _ q
  let f := (incl c 2).hom.pt ((toX c).hom.pt q)
  let g := (incl c 1).hom.pt ((toZ c).hom.pt q)
  have h : g = f := by
    change (incl c 1).hom.pt ((toZ c).hom.pt q) = (incl c 2).hom.pt ((toX c).hom.pt q)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, (overlap_pullback c).w]
  have h₁ : PSpace.InChart ((model c).j.pt g) 1 := inChart_patch c _
  rw [h] at h₁
  rw [map_mul]
  change (((toX c).hom.pt q).evalΓ (ratio c 2 1)) *
    (((toZ c).hom.pt q).evalΓ (ratio c 1 j)) =
    (((toX c).hom.pt q).evalΓ (ratio c 2 j))
  rw [eval_ratio_norm, eval_ratio_norm, eval_ratio_norm]
  change PSpace.normVec 2 ((model c).j.pt f) 1 * PSpace.normVec 1 ((model c).j.pt g) j =
    PSpace.normVec 2 ((model c).j.pt f) j
  rw [h]
  exact (inChart_patch c ((toX c).hom.pt q)).normVec_mul h₁ j

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
