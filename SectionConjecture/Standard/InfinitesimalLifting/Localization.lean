import SectionConjecture.Standard.InfinitesimalLifting.Scaling
import SectionConjecture.Standard.InfinitesimalLifting.SquareZero

/-!
# Comparing lifts on the overlap of two principal opens

The kernel remains square-zero on localizing, and the difference of two lifts
on the overlap admits a common denominator in either principal open.
-/

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.Standard.Infinitesimal

variable {D D' : Type} [CommRing D] [CommRing D']

/-- The restriction map from the localization away from `r` to the intersection of the principal
opens defined by `r` and `s`. -/
noncomputable def toOverlap {D : Type} [CommRing D] (r s t : D) (ht : t = r * s) :
    Localization.Away r →+* Localization.Away t :=
  IsLocalization.Away.lift r (g := algebraMap D (Localization.Away t))
    (IsLocalization.Away.isUnit_of_dvd t ⟨s, ht⟩)

/-- The overlap restriction commutes with the localization maps. -/
theorem toOverlap_comp (r s t : D) (ht : t = r * s) :
    (toOverlap r s t ht).comp (algebraMap D (Localization.Away r)) =
      algebraMap D (Localization.Away t) :=
  IsLocalization.Away.lift_comp _ _

/-- The restriction to the overlap commutes with the maps induced by a ring homomorphism. -/
theorem toOverlap_naturality (g : D →+* D') (r s t : D) (ht : t = r * s) :
    (Localization.awayMap g t).comp (toOverlap r s t ht) =
      (toOverlap (g r) (g s) (g t) (by rw [ht, map_mul])).comp (Localization.awayMap g r) := by
  apply IsLocalization.ringHom_ext (.powers r)
  have haway (x : D) :
      (Localization.awayMap g x).comp (algebraMap D (Localization.Away x)) =
        (algebraMap D' (Localization.Away (g x))).comp g :=
    IsLocalization.map_comp _
  rw [RingHom.comp_assoc, toOverlap_comp, RingHom.comp_assoc, haway, haway,
    ← RingHom.comp_assoc, toOverlap_comp]

/-- Agreement on the intersection suffices for agreement on all common restrictions of two
principal opens. -/
theorem compatible_of_overlap {X : Scheme} (r s : D)
    (l₁ : Spec (.of (Localization.Away r)) ⟶ X) (l₂ : Spec (.of (Localization.Away s)) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom (toOverlap r s (r * s) rfl)) ≫ l₁ =
      Spec.map (CommRingCat.ofHom (toOverlap s r (r * s) (mul_comm r s))) ≫ l₂) :
    ∀ (T : Type) [CommRing T] (α : Localization.Away r →+* T) (β : Localization.Away s →+* T),
      α.comp (algebraMap D _) = β.comp (algebraMap D _) →
        Spec.map (CommRingCat.ofHom α) ≫ l₁ = Spec.map (CommRingCat.ofHom β) ≫ l₂ := by
  intro T _ α β hαβ
  let k := α.comp (algebraMap D (Localization.Away r))
  have hr : IsUnit (k r) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r).map α
  have hs : IsUnit (k s) := by
    change IsUnit ((α.comp (algebraMap D (Localization.Away r))) s)
    rw [hαβ]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).map β
  have hrs : IsUnit (k (r * s)) := by rw [map_mul]; exact hr.mul hs
  let γ : Localization.Away (r * s) →+* T := IsLocalization.Away.lift (r * s) hrs
  have hγ : γ.comp (algebraMap D (Localization.Away (r * s))) = k :=
    IsLocalization.Away.lift_comp _ _
  have hα : γ.comp (toOverlap r s (r * s) rfl) = α := by
    apply IsLocalization.ringHom_ext (.powers r)
    rw [RingHom.comp_assoc, toOverlap_comp, hγ]
  have hβ : γ.comp (toOverlap s r (r * s) (mul_comm r s)) = β := by
    apply IsLocalization.ringHom_ext (.powers s)
    rw [RingHom.comp_assoc, toOverlap_comp, hγ]
    exact hαβ
  rw [← hα, ← hβ, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp_assoc,
    Spec.map_comp_assoc, h]

private theorem away_pow_mul_algebraMap_eq_zero (r s z : D) (n : ℕ)
    (h : (r * s) ^ n * z = 0) :
    (algebraMap D (Localization.Away r) s) ^ n * algebraMap D (Localization.Away r) z = 0 := by
  let m := algebraMap D (Localization.Away r)
  change m s ^ n * m z = 0
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away r) r n).mul_right_injective
  change m r ^ n * (m s ^ n * m z) = m r ^ n * 0
  rw [mul_zero, ← mul_assoc, ← mul_pow, ← m.map_mul, ← m.map_pow, ← m.map_mul, h, m.map_zero]

/-- An element annihilated in the product localization is killed by a power of the
other factor in the first localization. -/
theorem awayToAway_exists_pow_mul_eq_zero {r s t : D} (ht : t = r * s)
    (α : Localization.Away r →+* Localization.Away t)
    (hα : α.comp (algebraMap D _) = algebraMap D _)
    (a : Localization.Away r) (ha : α a = 0) :
    ∃ n : ℕ, (algebraMap D (Localization.Away r) s) ^ n * a = 0 := by
  have hα_apply (z : D) : α (algebraMap D (Localization.Away r) z) =
      algebraMap D (Localization.Away t) z := RingHom.congr_fun hα z
  obtain ⟨j, z, hz⟩ := IsLocalization.Away.surj r a
  have hz' : algebraMap D (Localization.Away t) z = algebraMap D (Localization.Away t) 0 := by
    rw [← hα_apply, ← hz, map_mul, ha, zero_mul, map_zero]
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq t hz'
  have hn' : (r * s) ^ n * z = 0 := by simpa only [ht, mul_zero] using hn
  refine ⟨n, (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away r) r j).mul_left_injective ?_⟩
  change (algebraMap D (Localization.Away r) s ^ n * a) *
      algebraMap D (Localization.Away r) r ^ j = 0 * algebraMap D (Localization.Away r) r ^ j
  rw [zero_mul, mul_assoc, hz]
  exact away_pow_mul_algebraMap_eq_zero r s z n hn'

/-- After multiplying by a power of the other factor, each element of the kernel on the
product localization comes from the kernel on the first localization. -/
theorem awayToAway_exists_pow_mul_eq_of_awayMap_eq_zero {r s t : D} (ht : t = r * s)
    (g : D →+* D') (α : Localization.Away r →+* Localization.Away t)
    (hα : α.comp (algebraMap D _) = algebraMap D _)
    (w : Localization.Away t) (hw : Localization.awayMap g t w = 0) :
    ∃ (n : ℕ) (a : Localization.Away r), Localization.awayMap g r a = 0 ∧
      w * α (algebraMap D (Localization.Away r) s) ^ n = α a := by
  let m := algebraMap D (Localization.Away r)
  let m' := algebraMap D (Localization.Away t)
  have hα_apply (z : D) : α (m z) = m' z := RingHom.congr_fun hα z
  obtain ⟨j, z, hz⟩ := IsLocalization.Away.surj t w
  have hz_map : Localization.awayMap g t (m' z) =
      algebraMap D' (Localization.Away (g t)) (g z) := IsLocalization.map_eq _ _
  have hz' : algebraMap D' (Localization.Away (g t)) (g z) =
      algebraMap D' (Localization.Away (g t)) 0 := by
    rw [← hz_map, ← hz, map_mul, hw, zero_mul, map_zero]
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (g t) hz'
  have hk' : (g r * g s) ^ k * g z = 0 := by simpa only [ht, map_mul, mul_zero] using hk
  obtain ⟨c, hc⟩ := (IsLocalization.Away.algebraMap_pow_isUnit
    (S := Localization.Away r) r j).exists_left_inv
  change c * m r ^ j = 1 at hc
  let a := c * (m s ^ k * m z)
  have ha : a * m r ^ j = m s ^ k * m z := by
    dsimp [a]
    rw [mul_right_comm, hc, one_mul]
  refine ⟨j + k, a, ?_, ?_⟩
  · change Localization.awayMap g r (c * (m s ^ k * m z)) = 0
    rw [map_mul, map_mul, map_pow]
    have hmap (y : D) : Localization.awayMap g r (m y) =
        algebraMap D' (Localization.Away (g r)) (g y) := IsLocalization.map_eq _ _
    rw [hmap, hmap, away_pow_mul_algebraMap_eq_zero (g r) (g s) (g z) k hk', mul_zero]
  · change w * α (m s) ^ (j + k) = α a
    have hr_unit : IsUnit (m' r) :=
      IsLocalization.Away.isUnit_of_dvd t (show r ∣ t from ⟨s, ht⟩)
    apply (hr_unit.pow j).mul_left_injective
    calc
      (w * α (m s) ^ (j + k)) * m' r ^ j =
          (w * m' t ^ j) * m' s ^ k := by
        have htr : m' t = m' r * m' s := (congrArg m' ht).trans (m'.map_mul r s)
        rw [hα_apply, htr, mul_pow, pow_add]
        ac_rfl
      _ = m' z * m' s ^ k := by rw [hz]
      _ = α a * m' r ^ j := by
        simpa only [map_mul, map_pow, hα_apply, mul_comm (m' s ^ k) (m' z)] using
          (congrArg α ha).symm

/-- The maps on two principal opens and their overlap satisfy the denominator-clearing
conditions for square-zero extensions. -/
theorem clearing_away (g : D →+* D')
    (h₂ : ∀ a b, g a = 0 → g b = 0 → a * b = 0)
    {r s t : D} (ht : t = r * s)
    (α : Localization.Away r →+* Localization.Away t)
    (hα : α.comp (algebraMap D _) = algebraMap D _) :
    Clearing (Localization.awayMap g r) (Localization.awayMap g t) α (algebraMap D _ s) := by
  refine ⟨awayMap_mul_eq_zero g h₂ r, awayMap_mul_eq_zero g h₂ t, ?_, ?_,
    awayToAway_exists_pow_mul_eq_zero ht α hα,
    awayToAway_exists_pow_mul_eq_of_awayMap_eq_zero ht g α hα⟩
  · have hrt : g r ∣ g t := map_dvd g (show r ∣ t from ⟨s, ht⟩)
    let β : Localization.Away (g r) →+* Localization.Away (g t) :=
      IsLocalization.Away.lift (g r) (IsLocalization.Away.isUnit_of_dvd (g t) hrt)
    have hβ : β.comp (algebraMap D' _) = algebraMap D' _ := IsLocalization.Away.lift_comp _ _
    have hcomm : β.comp (Localization.awayMap g r) = (Localization.awayMap g t).comp α := by
      apply IsLocalization.ringHom_ext (.powers r)
      have hr_map : (Localization.awayMap g r).comp (algebraMap D _) =
          (algebraMap D' _).comp g := IsLocalization.map_comp _
      have ht_map : (Localization.awayMap g t).comp (algebraMap D _) =
          (algebraMap D' _).comp g := IsLocalization.map_comp _
      rw [RingHom.comp_assoc, RingHom.comp_assoc, hα, hr_map, ht_map,
        ← RingHom.comp_assoc, hβ]
    have hcomm_apply (a : Localization.Away r) :
        β (Localization.awayMap g r a) = Localization.awayMap g t (α a) :=
      RingHom.congr_fun hcomm a
    intro a b hab
    rw [← hcomm_apply a, ← hcomm_apply b, hab]
  · have hαs : α (algebraMap D (Localization.Away r) s) =
        algebraMap D (Localization.Away t) s := RingHom.congr_fun hα s
    rw [hαs]
    exact IsLocalization.Away.isUnit_of_dvd t ⟨r, ht.trans (mul_comm r s)⟩

end SectionConjecture.Standard.Infinitesimal
