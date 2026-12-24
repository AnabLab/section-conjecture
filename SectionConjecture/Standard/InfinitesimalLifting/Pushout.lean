import SectionConjecture.Standard.InfinitesimalLifting.SquareZero

/-!
# Pushouts along a first-order thickening

A pullback of rings along a surjection with square-zero kernel represents a pushout
of schemes. Localization preserves this ring pullback. This lets us verify the universal
property on basic opens whose maps land in a common affine chart of the target.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV.Infinitesimal

namespace SectionConjecture.Standard

noncomputable section

private abbrev specHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom f)

private abbrev awayι {R : Type} [CommRing R] (r : R) :
    Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec (CommRingCat.of R) :=
  specHom (algebraMap R (Localization.Away r))

private theorem awayι_range {R : Type} [CommRing R] (r : R) :
    Set.range (awayι r) = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.localization_away_comap_range _ r

private theorem specHom_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    specHom (g.comp f) = specHom g ≫ specHom f := by
  simp only [specHom, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem awayι_naturality {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    specHom (Localization.awayMap f r) ≫ awayι r = awayι (f r) ≫ specHom f := by
  rw [← specHom_comp, ← specHom_comp]
  exact congrArg specHom (IsLocalization.map_comp _)

private theorem exists_epi_away_overlap {R : Type} [CommRing R] (a b : R) :
    ∃ f : Spec (.of (Localization.Away (a * b))) ⟶ pullback (awayι a) (awayι b),
      Epi f ∧ (f ≫ pullback.fst _ _) ≫ awayι a = awayι (a * b) ∧
        (f ≫ pullback.snd _ _) ≫ awayι b = awayι (a * b) := by
  have hrange : Set.range (awayι (a * b)) =
      Set.range (pullback.fst (awayι a) (awayι b) ≫ awayι a) := by
    rw [IsOpenImmersion.range_pullback_to_base_of_left, awayι_range, awayι_range,
      awayι_range, PrimeSpectrum.basicOpen_mul]
    rfl
  let e := IsOpenImmersion.isoOfRangeEq (awayι (a * b))
    (pullback.fst (awayι a) (awayι b) ≫ awayι a) hrange
  have hfac : e.hom ≫ (pullback.fst (awayι a) (awayι b) ≫ awayι a) = awayι (a * b) :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨e.hom, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, hfac]
  · rw [Category.assoc, ← pullback.condition, hfac]
private theorem ringPullback_joint_injective
    {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    {p : R →+* A} {q : R →+* B} {u : A →+* C} {v : B →+* C}
    (h : u.comp p = v.comp q) (hpb : ∀ a b, u a = v b → ∃! x, p x = a ∧ q x = b)
    {x y : R} (ha : p x = p y) (hb : q x = q y) : x = y := by
  obtain ⟨z, _, hz⟩ := hpb (p y) (q y) (DFunLike.congr_fun h y)
  exact (hz _ ⟨ha, hb⟩).trans (hz _ ⟨rfl, rfl⟩).symm

private def awayMapEq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : R) (s : S) (h : f r = s) : Localization.Away r →+* Localization.Away s :=
  IsLocalization.map (M := .powers r) (T := .powers s) (Localization.Away s) f (by
    intro x hx
    change x ∈ Submonoid.powers r at hx
    change f x ∈ Submonoid.powers s
    obtain ⟨n, rfl⟩ := hx
    exact ⟨n, by rw [map_pow, h]⟩)

private theorem awayMapEq_comp {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : R) (s : S) (h : f r = s) :
    (awayMapEq f r s h).comp (algebraMap R (Localization.Away r)) =
      (algebraMap S (Localization.Away s)).comp f :=
  IsLocalization.map_comp (M := .powers r) (T := .powers s) _

private theorem awayMapEq_naturality {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : R) (s : S) (h : f r = s) :
    specHom (awayMapEq f r s h) ≫ awayι r = awayι s ≫ specHom f := by
  rw [← specHom_comp, ← specHom_comp, awayMapEq_comp]

private theorem awayMap_square
    {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    {p : R →+* A} {q : R →+* B} {u : A →+* C} {v : B →+* C} (h : u.comp p = v.comp q)
    (r : R) :
    (Localization.awayMap u (p r)).comp (Localization.awayMap p r) =
    (awayMapEq v (q r) (u (p r)) (DFunLike.congr_fun h r).symm).comp
      (Localization.awayMap q r) := by
  apply IsLocalization.ringHom_ext (.powers r)
  rw [RingHom.comp_assoc, RingHom.comp_assoc]
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_comp]
  rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.map_comp, awayMapEq_comp]
  exact congrArg ((algebraMap C (Localization.Away (u (p r)))).comp) h

private abbrev awayFrac {R : Type} [CommRing R] (r a : R) (n : ℕ) : Localization.Away r :=
  IsLocalization.mk' _ a (⟨r ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers r)

private theorem awayFrac_exists {R : Type} [CommRing R] (r : R) (x : Localization.Away r) :
    ∃ a n, awayFrac r a n = x := by
  obtain ⟨a, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (.powers r) x
  exact ⟨a, n, rfl⟩

private theorem map_awayFrac {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r a : R) (n : ℕ) :
    Localization.awayMap f r (awayFrac r a n) = awayFrac (f r) (f a) n := by
  rw [show Localization.awayMap f r = awayMapEq f r (f r) rfl from rfl]
  simp only [awayMapEq, awayFrac, IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  exact map_pow f r n

private theorem mapEq_awayFrac {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r s : R) (t : S) (h : f r = t) (n : ℕ) :
    awayMapEq f r t h (awayFrac r s n) = awayFrac t (f s) n := by
  simp only [awayMapEq, awayFrac, IsLocalization.map_mk']
  congr 1
  apply Subtype.ext
  exact (map_pow f r n).trans (congrArg (· ^ n) h)

private theorem awayFrac_eq_iff {R : Type} [CommRing R] (r a b : R) (n m : ℕ) :
    awayFrac r a n = awayFrac r b m ↔
      ∃ k : ℕ, r ^ k * (r ^ m * a) = r ^ k * (r ^ n * b) := by
  simp only [awayFrac, IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (.powers r)]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨r ^ k, ⟨k, rfl⟩⟩, hk⟩

private theorem awayFrac_eq_zero_iff {R : Type} [CommRing R] (r a : R) (n : ℕ) :
    awayFrac r a n = 0 ↔ ∃ k : ℕ, r ^ k * a = 0 := by
  rw [awayFrac, IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨r ^ k, ⟨k, rfl⟩⟩, hk⟩

private theorem awayFrac_scale {R : Type} [CommRing R] (r a : R) (n k : ℕ) :
    awayFrac r (r ^ k * a) (n + k) = awayFrac r a n := by
  refine (awayFrac_eq_iff ..).2 ⟨0, ?_⟩
  simp [pow_add, mul_assoc]

private theorem away_ringPullback
    {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    {p : R →+* A} {q : R →+* B} {u : A →+* C} {v : B →+* C}
    (h : u.comp p = v.comp q) (hpb : ∀ a b, u a = v b → ∃! x, p x = a ∧ q x = b)
    (r : R) (a : Localization.Away (p r)) (b : Localization.Away (q r))
    (hab : Localization.awayMap u (p r) a =
      awayMapEq v (q r) (u (p r)) (DFunLike.congr_fun h r).symm b) :
    ∃! x, Localization.awayMap p r x = a ∧ Localization.awayMap q r x = b := by
  have hzero (x : Localization.Away r) (hp : Localization.awayMap p r x = 0)
      (hq : Localization.awayMap q r x = 0) : x = 0 := by
    obtain ⟨t, n, rfl⟩ := awayFrac_exists r x
    rw [map_awayFrac, awayFrac_eq_zero_iff] at hp hq
    obtain ⟨k, hk⟩ := hp
    obtain ⟨l, hl⟩ := hq
    refine (awayFrac_eq_zero_iff ..).2 ⟨k + l, ringPullback_joint_injective h hpb ?_ ?_⟩
    · rw [pow_add, mul_comm (r ^ k), mul_assoc]
      simp [hk]
    · simp [pow_add, map_mul, map_pow, mul_assoc, hl]
  obtain ⟨a', n, rfl⟩ := awayFrac_exists (p r) a
  obtain ⟨b', m, rfl⟩ := awayFrac_exists (q r) b
  rw [map_awayFrac, mapEq_awayFrac, awayFrac_eq_iff] at hab
  obtain ⟨k, hk⟩ := hab
  have hscaled : u (p r ^ (m + k) * a') = v (q r ^ (n + k) * b') := by
    simpa [map_mul, map_pow, pow_add, mul_left_comm, mul_assoc,
      ← show u (p r) = v (q r) from DFunLike.congr_fun h r] using hk
  obtain ⟨t, ⟨hta, htb⟩, _⟩ := hpb _ _ hscaled
  let x := awayFrac r t (n + (m + k))
  have hpa : Localization.awayMap p r x = awayFrac (p r) a' n := by
    rw [show x = awayFrac r t (n + (m + k)) from rfl, map_awayFrac, hta, awayFrac_scale]
  have hqb : Localization.awayMap q r x = awayFrac (q r) b' m := by
    have hn : n + (m + k) = m + (n + k) := by omega
    rw [show x = awayFrac r t (n + (m + k)) from rfl, hn, map_awayFrac, htb, awayFrac_scale]
  refine ⟨x, ⟨hpa, hqb⟩, fun y hy ↦ sub_eq_zero.mp (hzero (y - x) ?_ ?_)⟩
  · rw [map_sub, hy.1, hpa, sub_self]
  · rw [map_sub, hy.2, hqb, sub_self]

private theorem existsUnique_affine_desc
    {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    {p : R →+* A} {q : R →+* B} {u : A →+* C} {v : B →+* C}
    (h : u.comp p = v.comp q) (hpb : ∀ a b, u a = v b → ∃! x, p x = a ∧ q x = b)
    {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U)
    (a : Spec (.of A) ⟶ Y) (b : Spec (.of B) ⟶ Y)
    (hab : specHom u ≫ a = specHom v ≫ b)
    (ha : ∀ x, a x ∈ U) (hb : ∀ x, b x ∈ U) :
    ∃! l : Spec (.of R) ⟶ Y, (specHom p ≫ l = a ∧ specHom q ≫ l = b) ∧ ∀ x, l x ∈ U := by
  classical
  obtain ⟨a', rfl⟩ := affine_exists hU a ha
  obtain ⟨b', rfl⟩ := affine_exists hU b hb
  have heq : a' ≫ CommRingCat.ofHom u = b' ≫ CommRingCat.ofHom v :=
    affine_injective hU (by simpa only [specHom, pre_affine] using hab)
  let t (s : Γ(Y, U)) := hpb (a' s) (b' s) (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom heq) s)
  let φ : Γ(Y, U) → R := fun s ↦ (t s).exists.choose
  have hφ (s : Γ(Y, U)) : p (φ s) = a' s ∧ q (φ s) = b' s := (t s).exists.choose_spec
  have hinj : ∀ {x y : R}, p x = p y → q x = q y → x = y :=
    ringPullback_joint_injective h hpb
  let ψ : Γ(Y, U) ⟶ CommRingCat.of R := CommRingCat.ofHom
    { toFun := φ
      map_one' := hinj (by simp [hφ]) (by simp [hφ])
      map_zero' := hinj (by simp [hφ]) (by simp [hφ])
      map_mul' := fun x y ↦ hinj (by simp [hφ]) (by simp [hφ])
      map_add' := fun x y ↦ hinj (by simp [hφ]) (by simp [hφ]) }
  have hp : ψ ≫ CommRingCat.ofHom p = a' := by
    ext x
    exact (hφ x).1
  have hq : ψ ≫ CommRingCat.ofHom q = b' := by
    ext x
    exact (hφ x).2
  refine ⟨affine hU ψ, ⟨⟨by rw [specHom, pre_affine, hp],
    by rw [specHom, pre_affine, hq]⟩, affine_mem hU ψ⟩, ?_⟩
  rintro l ⟨⟨hl, hr⟩, hmem⟩
  obtain ⟨l', rfl⟩ := affine_exists hU l hmem
  simp only [specHom, pre_affine] at hl hr
  have hp' := affine_injective hU hl
  have hq' := affine_injective hU hr
  congr 1
  ext s
  exact hinj ((DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hp') s).trans (hφ s).1.symm)
    ((DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hq') s).trans (hφ s).2.symm)

private theorem eq_of_awayι_comp_eq_at_every_point
    {R : Type} [CommRing R] {Y : Scheme.{0}} (f g : Spec (.of R) ⟶ Y)
    (H : ∀ x : PrimeSpectrum R, ∃ r : R, x ∈ PrimeSpectrum.basicOpen r ∧
      awayι r ≫ f = awayι r ≫ g) :
    f = g := by
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨r, hr, hfg⟩ := H x
  refine ⟨PrimeSpectrum.basicOpen r, hr, ?_⟩
  rw [← basicOpenIsoSpecAway_hom_SpecMap_assoc (R := CommRingCat.of R) r,
    ← basicOpenIsoSpecAway_hom_SpecMap_assoc (R := CommRingCat.of R) r]
  exact congrArg ((basicOpenIsoSpecAway (R := CommRingCat.of R) r).hom ≫ ·) hfg

private theorem specHom_joint_ext
    {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    {p : R →+* A} {q : R →+* B} {u : A →+* C} {v : B →+* C}
    (h : u.comp p = v.comp q) (hpb : ∀ a b, u a = v b → ∃! x, p x = a ∧ q x = b)
    (hp : Function.Surjective (specHom p))
    {Y : Scheme.{0}} (f g : Spec (.of R) ⟶ Y)
    (ha : specHom p ≫ f = specHom p ≫ g) (hb : specHom q ≫ f = specHom q ≫ g) :
    f = g := by
  apply eq_of_awayι_comp_eq_at_every_point
  intro x
  have hfx : f x = g x := by
    obtain ⟨x, rfl⟩ := hp x
    exact congrArg (fun l : Spec (.of A) ⟶ Y ↦ l x) ha
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  let W := (f ⁻¹ᵁ U) ⊓ (g ⁻¹ᵁ U)
  have hxW : x ∈ W := ⟨hxU, show g x ∈ U from hfx ▸ hxU⟩
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxW W.2
  refine ⟨r, hr, ?_⟩
  have hmem (y : Spec (.of (Localization.Away r))) : awayι r y ∈ W :=
    hsub ((awayι_range r).le ⟨y, rfl⟩)
  have hfa : specHom (Localization.awayMap p r) ≫ awayι r ≫ f =
      specHom (Localization.awayMap p r) ≫ awayι r ≫ g := by
    simp only [reassoc_of% (awayι_naturality p r), ha]
  have hfb : specHom (Localization.awayMap q r) ≫ awayι r ≫ f =
      specHom (Localization.awayMap q r) ≫ awayι r ≫ g := by
    simp only [reassoc_of% (awayι_naturality q r), hb]
  have hcomm : specHom (Localization.awayMap u (p r)) ≫ specHom (Localization.awayMap p r) =
      specHom (awayMapEq v (q r) (u (p r)) (DFunLike.congr_fun h r).symm) ≫
        specHom (Localization.awayMap q r) := by
    rw [← specHom_comp, ← specHom_comp, awayMap_square h r]
  obtain ⟨l, _, hl⟩ := existsUnique_affine_desc (awayMap_square h r) (away_ringPullback h hpb r)
    hU (specHom (Localization.awayMap p r) ≫ awayι r ≫ f)
      (specHom (Localization.awayMap q r) ≫ awayι r ≫ f)
      (by simp only [← Category.assoc, hcomm])
      (fun y ↦ (hmem (specHom (Localization.awayMap p r) y)).1)
      (fun y ↦ (hmem (specHom (Localization.awayMap q r) y)).1)
  exact (hl _ ⟨⟨rfl, rfl⟩, fun y ↦ (hmem y).1⟩).trans
    (hl _ ⟨⟨hfa.symm, hfb.symm⟩, fun y ↦ (hmem y).2⟩).symm

private theorem specHom_awayMap_surjective
    {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R)
    (hf : Function.Surjective f) (hf₂ : ∀ s t, f s = 0 → f t = 0 → s * t = 0) :
    Function.Surjective (specHom (Localization.awayMap f r)) := by
  apply specMap_surjective_of_sq_eq_zero _ _ (awayMap_mul_eq_zero f hf₂ r)
  apply Localization.awayMap_surjective_iff.mpr
  intro y
  obtain ⟨z, rfl⟩ := hf y
  exact ⟨z, 0, by simp⟩

private theorem specHom_awayMapEq_surjective
    {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R) (s : S) (h : f r = s)
    (hf : Function.Surjective f) (hf₂ : ∀ x y, f x = 0 → f y = 0 → x * y = 0) :
    Function.Surjective (specHom (awayMapEq f r s h)) := by
  subst s
  exact specHom_awayMap_surjective f r hf hf₂

private theorem specHom_exists_local_desc
    {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    {p : R →+* A} {q : R →+* B} {u : A →+* C} {v : B →+* C}
    (h : u.comp p = v.comp q) (hpb : ∀ a b, u a = v b → ∃! x, p x = a ∧ q x = b)
    (hp : Function.Surjective p) (hp₂ : ∀ s t, p s = 0 → p t = 0 → s * t = 0)
    (hv : Function.Surjective v) (hv₂ : ∀ s t, v s = 0 → v t = 0 → s * t = 0)
    {Y : Scheme.{0}} (a : Spec (.of A) ⟶ Y) (b : Spec (.of B) ⟶ Y)
    (hab : specHom u ≫ a = specHom v ≫ b) (x : PrimeSpectrum R) :
    ∃ r : R, x ∈ PrimeSpectrum.basicOpen r ∧
      ∃ l : Spec (.of (Localization.Away r)) ⟶ Y,
        specHom (Localization.awayMap p r) ≫ l = awayι (p r) ≫ a ∧
        specHom (Localization.awayMap q r) ≫ l = awayι (q r) ≫ b := by
  obtain ⟨x', rfl⟩ := specMap_surjective_of_sq_eq_zero p hp hp₂ x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (a x')) isOpen_univ
  obtain ⟨_, ⟨r', rfl⟩, hxr, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show x' ∈ a ⁻¹ᵁ U from hxU) (a ⁻¹ᵁ U).2
  obtain ⟨r, rfl⟩ := hp r'
  refine ⟨r, hxr, ?_⟩
  let vr := awayMapEq v (q r) (u (p r)) (DFunLike.congr_fun h r).symm
  have hc : specHom (Localization.awayMap u (p r)) ≫ awayι (p r) ≫ a =
      specHom vr ≫ awayι (q r) ≫ b := by
    rw [reassoc_of% (awayι_naturality u (p r)),
      reassoc_of% (awayMapEq_naturality v (q r) (u (p r)) _), hab]
  have hA (y : Spec (.of (Localization.Away (p r)))) : (awayι (p r) ≫ a) y ∈ U :=
    hsub ((awayι_range (p r)).le ⟨y, rfl⟩)
  have hB (y : Spec (.of (Localization.Away (q r)))) : (awayι (q r) ≫ b) y ∈ U := by
    have hvSpec : Function.Surjective (specHom vr) :=
      specHom_awayMapEq_surjective v (q r) (u (p r)) _ hv hv₂
    obtain ⟨z, hz⟩ := hvSpec y
    rw [← hz, ← Scheme.Hom.comp_apply, ← hc, Scheme.Hom.comp_apply]
    exact hA _
  obtain ⟨l, ⟨hl, _⟩, _⟩ := existsUnique_affine_desc (awayMap_square h r)
    (away_ringPullback h hpb r) hU _ _ hc hA hB
  exact ⟨l, hl⟩

private theorem awayι_restrict_desc {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (r s : R)
    (d : Spec (.of (Localization.Away r)) ⟶ Spec (.of (Localization.Away s)))
    (hd : d ≫ awayι s = awayι r)
    {Y : Scheme.{0}} (a : Spec (.of S) ⟶ Y) (l : Spec (.of (Localization.Away s)) ⟶ Y)
    (hl : specHom (Localization.awayMap f s) ≫ l = awayι (f s) ≫ a) :
    specHom (Localization.awayMap f r) ≫ d ≫ l = awayι (f r) ≫ a := by
  have hsub : Set.range (awayι (f r)) ⊆ Set.range (awayι (f s)) := by
    rw [awayι_range, awayι_range]
    intro y hy
    change PrimeSpectrum.comap f y ∈ PrimeSpectrum.basicOpen s
    obtain ⟨z, hz⟩ := (awayι_range r).ge (show PrimeSpectrum.comap f y ∈ PrimeSpectrum.basicOpen r from hy)
    exact (awayι_range s).le ⟨d z, by rw [← Scheme.Hom.comp_apply, hd, hz]⟩
  let c := IsOpenImmersion.lift (awayι (f s)) (awayι (f r)) hsub
  have hc : c ≫ awayι (f s) = awayι (f r) := IsOpenImmersion.lift_fac _ _ _
  have hfc : specHom (Localization.awayMap f r) ≫ d =
      c ≫ specHom (Localization.awayMap f s) := by
    rw [← cancel_mono (awayι s)]
    simp only [Category.assoc, hd, awayι_naturality, reassoc_of% hc]
  rw [reassoc_of% hfc, hl, reassoc_of% hc]

private def awayOpenCover {R I : Type} [CommRing R] (r : I → R)
    (hr : ∀ x : PrimeSpectrum R, ∃ i, x ∈ PrimeSpectrum.basicOpen (r i)) :
    (Spec (.of R)).OpenCover where
  I₀ := I
  X i := Spec (.of (Localization.Away (r i)))
  f i := awayι (r i)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun _ ↦ inferInstance⟩
    intro x
    obtain ⟨i, hi⟩ := hr x
    exact ⟨i, (awayι_range _).ge hi⟩

private theorem specHom_exists_desc
    {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    {p : R →+* A} {q : R →+* B} {u : A →+* C} {v : B →+* C}
    (h : u.comp p = v.comp q) (hpb : ∀ a b, u a = v b → ∃! x, p x = a ∧ q x = b)
    (hp : Function.Surjective p) (hp₂ : ∀ s t, p s = 0 → p t = 0 → s * t = 0)
    (hv : Function.Surjective v) (hv₂ : ∀ s t, v s = 0 → v t = 0 → s * t = 0)
    {Y : Scheme.{0}} (a : Spec (.of A) ⟶ Y) (b : Spec (.of B) ⟶ Y)
    (hab : specHom u ≫ a = specHom v ≫ b) :
    ∃ l : Spec (.of R) ⟶ Y, specHom p ≫ l = a ∧ specHom q ≫ l = b := by
  choose r hr l hla hlb using specHom_exists_local_desc h hpb hp hp₂ hv hv₂ a b hab
  let 𝒰 := awayOpenCover r fun x ↦ ⟨x, hr x⟩
  have hglue (i j : PrimeSpectrum R) :
      pullback.fst (awayι (r i)) (awayι (r j)) ≫ l i =
        pullback.snd (awayι (r i)) (awayι (r j)) ≫ l j := by
    let s := r i * r j
    obtain ⟨d, hd, hdi, hdj⟩ := exists_epi_away_overlap (r i) (r j)
    let _ := hd
    rw [← cancel_epi d, ← Category.assoc, ← Category.assoc]
    exact specHom_joint_ext (awayMap_square h s) (away_ringPullback h hpb s)
      (specHom_awayMap_surjective p s hp hp₂) _ _
      ((awayι_restrict_desc p s (r i) _ hdi a (l i) (hla i)).trans
        (awayι_restrict_desc p s (r j) _ hdj a (l j) (hla j)).symm)
      ((awayι_restrict_desc q s (r i) _ hdi b (l i) (hlb i)).trans
        (awayι_restrict_desc q s (r j) _ hdj b (l j) (hlb j)).symm)
  let L : Spec (.of R) ⟶ Y := 𝒰.glueMorphisms l hglue
  have hL (i : PrimeSpectrum R) : awayι (r i) ≫ L = l i := 𝒰.ι_glueMorphisms l hglue i
  have hglobal {S : Type} [CommRing S] (f : R →+* S) (c : Spec (.of S) ⟶ Y)
      (hc : ∀ i, specHom (Localization.awayMap f (r i)) ≫ l i = awayι (f (r i)) ≫ c) :
      specHom f ≫ L = c := by
    let 𝒱 := awayOpenCover (fun i ↦ f (r i)) fun x ↦
      ⟨PrimeSpectrum.comap f x, show PrimeSpectrum.comap f x ∈ _ from hr _⟩
    refine 𝒱.hom_ext _ _ fun i ↦ ?_
    change PrimeSpectrum R at i
    change awayι (f (r i)) ≫ specHom f ≫ L = awayι (f (r i)) ≫ c
    rw [← reassoc_of% (awayι_naturality f (r i)), hL, hc]
  exact ⟨L, hglobal p a hla, hglobal q b hlb⟩

/-- A pullback of rings along a square-zero surjection gives a pushout of affine spectra
in the category of schemes. -/
theorem isPushout_specMap_of_ringPullback
    {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    (p : R →+* A) (q : R →+* B) (u : A →+* C) (v : B →+* C)
    (h : u.comp p = v.comp q) (hpb : ∀ a b, u a = v b → ∃! x, p x = a ∧ q x = b)
    (hv : Function.Surjective v) (hv₂ : ∀ s t, v s = 0 → v t = 0 → s * t = 0) :
    IsPushout (Spec.map (CommRingCat.ofHom u)) (Spec.map (CommRingCat.ofHom v))
      (Spec.map (CommRingCat.ofHom p)) (Spec.map (CommRingCat.ofHom q)) := by
  classical
  have hp : Function.Surjective p := by
    intro a
    obtain ⟨b, hb⟩ := hv (u a)
    obtain ⟨r, ⟨hr, _⟩, _⟩ := hpb a b hb.symm
    exact ⟨r, hr⟩
  have hp₂ : ∀ s t, p s = 0 → p t = 0 → s * t = 0 := by
    intro s t hs ht
    apply ringPullback_joint_injective h hpb
    · simp [hs]
    · have hq (x : R) : v (q x) = u (p x) := (DFunLike.congr_fun h x).symm
      simpa using hv₂ (q s) (q t) (by simp [hq, hs]) (by simp [hq, ht])
  have hw : specHom u ≫ specHom p = specHom v ≫ specHom q := by
    rw [← specHom_comp, ← specHom_comp, h]
  let desc (s : PushoutCocone (specHom u) (specHom v)) :=
    specHom_exists_desc h hpb hp hp₂ hv hv₂ s.inl s.inr s.condition
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw (fun s ↦ (desc s).choose)
    (fun s ↦ (desc s).choose_spec.1) (fun s ↦ (desc s).choose_spec.2) ?_)
  intro s m hm₁ hm₂
  exact specHom_joint_ext h hpb (specMap_surjective_of_sq_eq_zero p hp hp₂) _ _
    (hm₁.trans (desc s).choose_spec.1.symm) (hm₂.trans (desc s).choose_spec.2.symm)

end

end SectionConjecture.Standard
