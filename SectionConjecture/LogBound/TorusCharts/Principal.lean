import SectionConjecture.LogBound.TorusCharts.Translated

/-!
# Scalar functions on the translated section

Trperiod 387–412, trmark 95–119 and Proof-Displacement §6. For a
principal neighbourhood of the centre in the extension chart, choose
one principal neighbourhood on the original chart. Retain the actual
map of localized rings for the pullback of the marked cover.
-/

set_option autoImplicit false

open SAV

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open AV Vertical Vertical.Family Division MvPolynomial

variable {k : Type} [Field k] {G : AbVar k} {C : Chart G}
  {O : OriginChart G} {n : ℕ} {V : Family G n}
  {R A B : Type} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] {τ : Type}

/-- Invert one more regular function while staying on a principal
open of the original ring. -/
theorem shrink {d : R} (u : R →ₐ[k] k) (hd : u d ≠ 0)
    (a : Localization.Away d)
    (ha : Fractions.lift d u (isUnit_iff_ne_zero.mpr hd) a ≠ 0) :
    ∃ b : R, u b ≠ 0 ∧ ∃ h : IsUnit (algebraMap R (Localization.Away b) d),
      IsUnit (Fractions.lift d (IsScalarTower.toAlgHom k R (Localization.Away b)) h a) := by
  obtain ⟨m, c, hc⟩ := IsLocalization.Away.surj d a
  have hu := congrArg (Fractions.lift d u (isUnit_iff_ne_zero.mpr hd)) hc
  rw [map_mul, map_pow, Fractions.lift_apply, Fractions.lift_apply] at hu
  have hdc : IsUnit (algebraMap R (Localization.Away (d * c)) d *
      algebraMap R (Localization.Away (d * c)) c) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  have h := isUnit_of_mul_isUnit_left hdc
  refine ⟨d * c, by rw [map_mul, ← hu]; exact mul_ne_zero hd (mul_ne_zero ha (pow_ne_zero _ hd)),
    h, ?_⟩
  have he := congrArg
    (Fractions.lift d (IsScalarTower.toAlgHom k R (Localization.Away (d * c))) h) hc
  rw [map_mul, map_pow] at he
  let i := IsScalarTower.toAlgHom k R (Localization.Away (d * c))
  have hu : IsUnit (Fractions.lift d i h (algebraMap R (Localization.Away d) c)) :=
    (Fractions.lift_apply d i h c).symm ▸ (show IsUnit (i c) from isUnit_of_mul_isUnit_right hdc)
  exact isUnit_of_mul_isUnit_left (he.symm ▸ hu)

/-- Map the affine coordinates and the vector variables together. -/
def evaluate (b : R →ₐ[k] A) (z : Fin n → A) : MvPolynomial (Fin n) R →ₐ[k] A where
  toRingHom := eval₂Hom b.toRingHom z
  commutes' x := by
    change eval₂Hom b.toRingHom z (algebraMap k (MvPolynomial (Fin n) R) x) = _
    rw [IsScalarTower.algebraMap_apply k R (MvPolynomial (Fin n) R), algebraMap_eq,
      eval₂Hom_C]
    exact b.commutes x

theorem evaluate_comp (b : R →ₐ[k] A) (z : Fin n → A) (f : A →ₐ[k] B) :
    f.comp (evaluate b z) = evaluate (f.comp b) (f ∘ z) := by
  ext x <;> simp [evaluate]

theorem lift_comp {d : R} (q : R →ₐ[k] A) (h : IsUnit (q d)) (f : A →ₐ[k] B) :
    f.comp (Fractions.lift d q h) =
      Fractions.lift d (f.comp q) (h.map f) := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  ext r
  exact (congrArg f (Fractions.lift_apply d q h r)).trans
    (Fractions.lift_apply d (f.comp q) (h.map f) r).symm

/-- The given chart, its regularity condition and the actual scalar units. -/
structure ScalarChart (T : V.B k) (τ : Type) where
  C : Chart G
  t : V.Section C
  χ : C.R →ₐ[k] k
  point : C.point χ = V.π k T
  h : MvPolynomial (Fin n) C.R
  regular : evaluate χ (t.values T) h ≠ 0
  y : τ → (Localization.Away h)ˣ

namespace ScalarChart

variable {T : V.B k} (U : ScalarChart (V := V) T τ) (s : V.Normalized O)

/-- One map on the entire localized chart, not just the chosen units. -/
structure Pullback (U : ScalarChart (V := V) T τ) (s : V.Normalized O) where
  d : O.R
  regular : O.origin d ≠ 0
  b : U.C.R →ₐ[k] Localization.Away d
  z : Fin n → Localization.Away d
  equation : V.map b U.t.val + V.ι _ z =
    V.map (IsScalarTower.toAlgHom k O.R (Localization.Away d)) (translate s T)
  unit : IsUnit (evaluate b z U.h)

/-- The kernel coordinates agree at the centre. Invert precisely the
extra numerator of the regularity condition. -/
theorem pullback : Nonempty (U.Pullback s) := by
  obtain ⟨d, hd, b, z, hb⟩ := coordinates s T U.t U.χ U.point
  let f := Fractions.lift d O.origin (isUnit_iff_ne_zero.mpr hd)
  have eq : V.map (f.comp b) U.t.val + V.ι _ (f ∘ z) = T := by
    have h := congrArg (V.map f) hb
    rwa [map_add, V.comp, V.vector, V.comp, show f.comp _ = _ from
      Fractions.lift_comp d O.origin (isUnit_iff_ne_zero.mpr hd), translate_zero] at h
  obtain ⟨hx, hz⟩ := unique_coordinates U.t
    (eq.trans (U.t.decompose T U.χ U.point).symm)
  have hu : f (evaluate b z U.h) ≠ 0 := by
    change (f.comp (evaluate b z)) U.h ≠ 0
    rw [evaluate_comp, hx, hz]
    exact U.regular
  obtain ⟨D, hD, h, he⟩ := shrink O.origin hd (evaluate b z U.h) hu
  let i := IsScalarTower.toAlgHom k O.R (Localization.Away D)
  let g := Fractions.lift d i h
  refine ⟨⟨D, hD, g.comp b, g ∘ z, ?_, ?_⟩⟩
  · have hh := congrArg (V.map g) hb
    rwa [map_add, V.comp, V.vector, V.comp, show g.comp _ = _ from
      Fractions.lift_comp d i h] at hh
  · rw [← evaluate_comp]
    exact he

namespace Pullback

variable {U s} (P : U.Pullback s)

/-- The map retained for the base change of the cover. -/
def ψ : Localization.Away U.h →ₐ[k] Localization.Away P.d :=
  Fractions.lift U.h (evaluate P.b P.z) P.unit

/-- Pull back the actual units on the chosen chart. -/
def values : Values O τ where
  den := P.d
  regular := P.regular
  coord i := Units.map P.ψ.toMonoidHom (U.y i)

/-- Specialization to the chosen section. The chart and vector
coordinates can be supplied by a separate geometric construction.
Their equation identifies the whole map on the localized ring. -/
theorem on_section (x : O.R →ₐ[k] A) (hx : IsUnit (x P.d))
    (b : U.C.R →ₐ[k] A) (z : Fin n → A)
    (he : V.map b U.t.val + V.ι A z = V.map (Algebra.ofId k A) T + V.map x s.val) :
    ∃ hu : IsUnit (evaluate b z U.h),
      (Fractions.lift P.d x hx).comp P.ψ = Fractions.lift U.h (evaluate b z) hu ∧
      ∀ j, P.values.atPoint x hx j = Fractions.lift U.h (evaluate b z) hu (U.y j) := by
  let f := Fractions.lift P.d x hx
  have hh := specialize s T U.t P.equation x hx
  obtain ⟨hb, hz⟩ := unique_coordinates U.t (he.trans hh.symm)
  subst b z
  have hu : IsUnit (evaluate (f.comp P.b) (f ∘ P.z) U.h) := by
    rw [← evaluate_comp]
    exact P.unit.map f
  have heq : f.comp P.ψ = Fractions.lift U.h (evaluate (f.comp P.b) (f ∘ P.z)) hu := by
    unfold ψ
    rw [lift_comp]
    congr 1
    exact evaluate_comp _ _ _
  exact ⟨hu, heq, fun j => DFunLike.congr_fun heq (U.y j).val⟩

/-- The scalar coordinates retain their original values at the centre. -/
theorem atOrigin (j : τ) : P.values.atOrigin j =
    Fractions.lift U.h (evaluate U.χ (U.t.values T)) (isUnit_iff_ne_zero.mpr U.regular)
      (U.y j) := by
  obtain ⟨_, _, h⟩ := P.on_section O.origin (isUnit_iff_ne_zero.mpr P.regular)
    U.χ (U.t.values T) (by rw [← translate_at, translate_zero, U.t.decompose T U.χ U.point])
  exact h j

end Pullback

/-- Fix all the scalar functions and their formulas in the original
generators prior to choosing any measurement times. -/
theorem presented {σ : Type} [Finite τ] (u : σ → O.R)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ P : U.Pullback s, Nonempty (P.values.Presentation u) := by
  obtain ⟨P⟩ := U.pullback s
  exact ⟨P, P.values.presentation hu⟩

end ScalarChart
end
end SectionConjecture.LogBound.TorusCharts
