import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic

/-!
# Milnor patching for line bundles

Let `j' : Y' → Y` and `j'' : Y'' → Y` be closed immersions whose ideal sheaves meet in zero, and
`Y₀ = Y' ×_Y Y''` with projections `q' : Y₀ → Y'` and `q'' : Y₀ → Y''`. Then `𝒪_Y` is the fibre
product `𝒪_{Y'} ×_{𝒪_{Y₀}} 𝒪_{Y''}`, a Milnor square, and line bundles on `Y` are glued from line
bundles on `Y'` and `Y''` that agree on `Y₀` (Milnor patching).

* `MilnorPatching.exists_lineMap_eq`: two line bundles on `Y'` and `Y''` with the same pullback
  to `Y₀` are the pullbacks of one line bundle on `Y`.
* `MilnorPatching.exists_picMap_eq`: the same for classes in `Pic`.
* `MilnorPatching.picMap_eq_of_retraction`: if `q''` has a retraction, a class in `Pic Y` is
  determined by its pullbacks to `Y'` and `Y''`.

In openai/math a line bundle is a family of frames in the stalks (`Scheme.Line`), so the gluing is
done stalk by stalk. `MilnorPatching.exists_mapOs'_eq` and `MilnorPatching.eq_zero_of_mapOs'`
say that `𝒪_{Y,y} → 𝒪_{Y',y'} ×_{𝒪_{Y₀,t}} 𝒪_{Y'',y''}` is onto and one-to-one, and
`MilnorPatching.regAt_of_rawMap` that a function on `Y` is regular where its restrictions to
`Y'` and `Y''` are.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence Topology Filter

namespace SectionConjecture.Standard.MilnorPatching

/-! ### Stalks of a pullback of closed immersions -/

/-- The stalk maps of a morphism that is surjective on stalks are surjective. -/
theorem mapOs'_surjective {X Z : Scheme.{0}} (f : X ⟶ Z) [SurjectiveOnStalks f] (x : X) (z : Z)
    (h : f x = z) : Function.Surjective (f.mapOs' x z h) := by
  subst h
  exact f.stalkMap_surjective x

/-- `Scheme.Hom.mapOs'` depends only on the morphism, not on the proof. -/
theorem mapOs'_congr {X Z : Scheme.{0}} {f g : X ⟶ Z} (e : f = g) (x : X) (z : Z)
    (h₁ : f x = z) (h₂ : g x = z) : f.mapOs' x z h₁ = g.mapOs' x z h₂ := by
  subst e
  rfl

/-- The base change of a closed immersion `g` along `f` has ideal sheaf `g.ker.comap f`. -/
theorem ker_fst_of_isPullback {P A B C : Scheme.{0}} {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ C}
    {g : B ⟶ C} (sq : IsPullback fst snd f g) [IsClosedImmersion g] :
    fst.ker = g.ker.comap f := by
  rw [← sq.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

variable {Y Y' Y'' Y₀ : Scheme.{0}} {j' : Y' ⟶ Y} {j'' : Y'' ⟶ Y} {q' : Y₀ ⟶ Y'}
  {q'' : Y₀ ⟶ Y''}

/-- Two points of `Y'` and `Y''` with the same image in `Y` come from a point of the pullback. -/
theorem exists_of_isPullback (sq : IsPullback q' q'' j' j'') {y' : Y'} {y'' : Y''}
    (h : j' y' = j'' y'') : ∃ t, q' t = y' ∧ q'' t = y'' := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback y' y'' h
  refine ⟨sq.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst, hz₁]
  · rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_snd, hz₂]

/-- A germ at `y` whose restriction to every point of `Y'` over `y` vanishes lies in the stalk of
the ideal sheaf of `Y'`. -/
theorem mem_stalk_ker {Z : Scheme.{0}} (k : Z ⟶ Y) [IsClosedImmersion k] {y : Y} {a : Y.Os y}
    (h : ∀ z (e : k z = y), k.mapOs' z y e a = 0) : a ∈ k.ker.stalk y := by
  by_cases hy : ∃ z, k z = y
  · obtain ⟨z, e⟩ := hy
    rw [k.stalk_ker' z y e]
    exact h z e
  · have hs : y ∉ k.ker.support := by
      intro hy'
      rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
        k.isClosedEmbedding.isClosed_range.closure_eq] at hy'
      obtain ⟨z, e⟩ := hy'
      exact hy ⟨z, e⟩
    rw [Scheme.IdealSheafData.mem_support_iff_stalk_ne_top, not_not] at hs
    rw [hs]
    exact Submodule.mem_top

/-- **Injectivity.** If the ideal sheaves of `Y'` and `Y''` meet in zero, a germ on `Y` that
vanishes on `Y'` and on `Y''` is zero. -/
theorem eq_zero_of_mapOs' [IsClosedImmersion j'] [IsClosedImmersion j'']
    (hu : j'.ker ⊓ j''.ker = ⊥) {y : Y} {a : Y.Os y}
    (h' : ∀ y' (e : j' y' = y), j'.mapOs' y' y e a = 0)
    (h'' : ∀ y'' (e : j'' y'' = y), j''.mapOs' y'' y e a = 0) : a = 0 := by
  have := Ideal.mem_inf.mpr ⟨mem_stalk_ker j' h', mem_stalk_ker j'' h''⟩
  rwa [← Scheme.IdealSheafData.stalk_inf, hu, Scheme.IdealSheafData.stalk_bot,
    Ideal.mem_bot] at this

/-- If the ideal sheaves of `Y'` and `Y''` meet in zero, then `Y'` and `Y''` cover `Y`. -/
theorem mem_range_or_mem_range [IsClosedImmersion j'] [IsClosedImmersion j'']
    (hu : j'.ker ⊓ j''.ker = ⊥) (y : Y) : y ∈ Set.range j' ∨ y ∈ Set.range j'' := by
  by_contra hy
  rw [not_or] at hy
  exact one_ne_zero (eq_zero_of_mapOs' hu (a := (1 : Y.Os y))
    (fun y' e => (hy.1 ⟨y', e⟩).elim) (fun y'' e => (hy.2 ⟨y'', e⟩).elim))

/-- A germ on `Y` whose restrictions to `Y'` and `Y''` are units is a unit. -/
theorem isUnit_of_mapOs' [IsClosedImmersion j'] [IsClosedImmersion j'']
    (hu : j'.ker ⊓ j''.ker = ⊥) {y : Y} {a : Y.Os y}
    (h' : ∀ y' (e : j' y' = y), IsUnit (j'.mapOs' y' y e a))
    (h'' : ∀ y'' (e : j'' y'' = y), IsUnit (j''.mapOs' y'' y e a)) : IsUnit a := by
  rcases mem_range_or_mem_range hu y with ⟨y', e⟩ | ⟨y'', e⟩
  · exact (isUnit_map_iff (j'.mapOs' y' y e) a).mp (h' y' e)
  · exact (isUnit_map_iff (j''.mapOs' y'' y e) a).mp (h'' y'' e)

/-- **Surjectivity.** Germs on `Y'` and `Y''` that agree on `Y₀` come from one germ on `Y`. -/
theorem exists_mapOs'_eq [IsClosedImmersion j'] [IsClosedImmersion j'']
    (sq : IsPullback q' q'' j' j'') (y : Y) (s' : Y'.Raw) (s'' : Y''.Raw)
    (h : ∀ t, j' (q' t) = y → q'.rawMap s' t = q''.rawMap s'' t) :
    ∃ a : Y.Os y, (∀ y' (e : j' y' = y), j'.mapOs' y' y e a = s' y') ∧
      ∀ y'' (e : j'' y'' = y), j''.mapOs' y'' y e a = s'' y'' := by
  have : IsClosedImmersion q'' :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq inferInstance
  by_cases h₁ : ∃ y', j' y' = y
  · obtain ⟨y', rfl⟩ := h₁
    obtain ⟨a₀, ha₀⟩ := mapOs'_surjective j' y' (j' y') rfl (s' y')
    by_cases h₂ : ∃ y'', j'' y'' = j' y'
    · obtain ⟨y'', e''⟩ := h₂
      obtain ⟨t, rfl, rfl⟩ := exists_of_isPullback sq e''.symm
      set δ := s'' (q'' t) - j''.mapOs' (q'' t) (j' (q' t)) e'' a₀ with hδ
      have hδ0 : q''.mapOs t δ = 0 := by
        rw [hδ, map_sub, sub_eq_zero]
        have e1 : q''.mapOs t (s'' (q'' t)) = q'.mapOs t (s' (q' t)) := (h t rfl).symm
        rw [e1, ← ha₀]
        have c1 := congrArg (· a₀) (q'.comp_mapOs' j' t (q' t) (j' (q' t)) rfl rfl)
        have c2 := congrArg (· a₀) (q''.comp_mapOs' j'' t (q'' t) (j' (q' t)) rfl e'')
        simp only [RingHom.comp_apply] at c1 c2
        exact c1.symm.trans ((congrArg (· a₀) (mapOs'_congr sq.w t _ _ _)).trans c2)
      have hmem : δ ∈ (RingHom.ker (j'.mapOs' (q' t) (j' (q' t)) rfl)).map
          (j''.mapOs' (q'' t) (j' (q' t)) e'') := by
        rw [← Scheme.Hom.stalk_ker' j' (q' t) (j' (q' t)) rfl,
          ← Scheme.IdealSheafData.stalk_comap' _ _ _ _ e'',
          ← ker_fst_of_isPullback sq.flip, Scheme.Hom.stalk_ker]
        exact hδ0
      obtain ⟨c, hc, hcδ⟩ :=
        (Ideal.mem_map_iff_of_surjective _ (mapOs'_surjective j'' _ _ e'')).mp hmem
      refine ⟨a₀ + c, fun y'₁ e => ?_, fun y''₁ e => ?_⟩
      · obtain rfl := j'.isClosedEmbedding.injective e
        rw [map_add, ha₀, RingHom.mem_ker.mp hc, add_zero]
      · obtain rfl := j''.isClosedEmbedding.injective (e.trans e''.symm)
        rw [map_add, hcδ, hδ, add_sub_cancel]
    · refine ⟨a₀, fun y'₁ e => ?_, fun y'' e => (h₂ ⟨y'', e⟩).elim⟩
      obtain rfl := j'.isClosedEmbedding.injective e
      exact ha₀
  · by_cases h₂ : ∃ y'', j'' y'' = y
    · obtain ⟨y'', rfl⟩ := h₂
      obtain ⟨a₀, ha₀⟩ := mapOs'_surjective j'' y'' (j'' y'') rfl (s'' y'')
      refine ⟨a₀, fun y' e => (h₁ ⟨y', e⟩).elim, fun y''₁ e => ?_⟩
      obtain rfl := j''.isClosedEmbedding.injective e
      exact ha₀
    · exact ⟨0, fun y' e => (h₁ ⟨y', e⟩).elim, fun y'' e => (h₂ ⟨y'', e⟩).elim⟩

/-- **Gluing.** Functions on `Y'` and `Y''` glue to a function on `Y`, at every point of `Y` over
which they agree on `Y₀`. -/
theorem exists_rawMap_eq [IsClosedImmersion j'] [IsClosedImmersion j'']
    (sq : IsPullback q' q'' j' j'') (s' : Y'.Raw) (s'' : Y''.Raw) :
    ∃ s : Y.Raw, ∀ y, (∀ t, j' (q' t) = y → q'.rawMap s' t = q''.rawMap s'' t) →
      (∀ y', j' y' = y → j'.rawMap s y' = s' y') ∧
        ∀ y'', j'' y'' = y → j''.rawMap s y'' = s'' y'' := by
  have key (y : Y) : ∃ a : Y.Os y,
      (∀ t, j' (q' t) = y → q'.rawMap s' t = q''.rawMap s'' t) →
        (∀ y' (e : j' y' = y), j'.mapOs' y' y e a = s' y') ∧
          ∀ y'' (e : j'' y'' = y), j''.mapOs' y'' y e a = s'' y'' := by
    by_cases h : ∀ t, j' (q' t) = y → q'.rawMap s' t = q''.rawMap s'' t
    · obtain ⟨a, ha⟩ := exists_mapOs'_eq sq y s' s'' h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose s hs using key
  refine ⟨s, fun y hy => ⟨fun y' e => ?_, fun y'' e => ?_⟩⟩
  · rw [Scheme.Hom.rawMap_apply' j' s y' y e]
    exact (hs y hy).1 y' e
  · rw [Scheme.Hom.rawMap_apply' j'' s y'' y e]
    exact (hs y hy).2 y'' e

/-! ### Regularity -/

/-- If `P` holds near every point of `Z` over `y`, then near `y` it holds at every point of `Z`
over it. -/
theorem eventually_forall_preimage {Z : Scheme.{0}} (k : Z ⟶ Y) [IsClosedImmersion k]
    {P : Z → Prop} {y : Y} (h : ∀ z, k z = y → ∀ᶠ z' in 𝓝 z, P z') :
    ∀ᶠ w in 𝓝 y, ∀ z, k z = w → P z := by
  by_cases hy : y ∈ Set.range k
  · obtain ⟨z, rfl⟩ := hy
    have := h z rfl
    rwa [k.isClosedEmbedding.isInducing.nhds_eq_comap, Filter.eventually_comap] at this
  · filter_upwards [k.isClosedEmbedding.isClosed_range.isOpen_compl.mem_nhds hy] with w hw z e
    exact (hw ⟨z, e⟩).elim

/-- A function on `Y` is regular at `y` if its restrictions to `Y'` and `Y''` are regular at
every point over `y`. -/
theorem regAt_of_rawMap [IsClosedImmersion j'] [IsClosedImmersion j'']
    (hu : j'.ker ⊓ j''.ker = ⊥) {f : Y.Raw} {y : Y}
    (h' : ∀ y', j' y' = y → Y'.RegAt y' (j'.rawMap f))
    (h'' : ∀ y'', j'' y'' = y → Y''.RegAt y'' (j''.rawMap f)) : Y.RegAt y f := by
  obtain ⟨g, hg, hgy⟩ := Y.exists_regAt (f y)
  have key : ∀ {Z : Scheme.{0}} (k : Z ⟶ Y) [IsClosedImmersion k],
      (∀ z, k z = y → Z.RegAt z (k.rawMap f)) →
      ∀ᶠ w in 𝓝 y, ∀ z (e : k z = w), k.mapOs' z w e (f w - g w) = 0 := by
    intro Z k _ hk
    have := eventually_forall_preimage k (y := y) (P := fun z => k.rawMap f z = k.rawMap g z)
      fun z hz => by
        subst hz
        exact (hk z rfl).eventuallyEq (hg.map k z)
          (by rw [Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, hgy])
    filter_upwards [this] with w hw z e
    rw [map_sub, ← Scheme.Hom.rawMap_apply' k f z w e, ← Scheme.Hom.rawMap_apply' k g z w e,
      hw z e, sub_self]
  refine hg.congr ?_
  filter_upwards [key j' h', key j'' h''] with w hw' hw''
  exact (sub_eq_zero.mp (eq_zero_of_mapOs' hu hw' hw'')).symm

/-! ### Gluing line bundles -/

/-- Along a closed immersion `k`, a line bundle has a frame at every point over `y` (there is at
most one such point). -/
theorem exists_frame_of_isClosedImmersion {Z : Scheme.{0}} (k : Z ⟶ Y) [IsClosedImmersion k]
    (ℓ : Z.Line) (y : Y) : ∃ v : Z.Rawˣ, ∀ z, k z = y → ℓ.RegAt z v.val := by
  by_cases h : ∃ z, k z = y
  · obtain ⟨z, rfl⟩ := h
    obtain ⟨v, hv⟩ := ℓ.exists_frame' z
    exact ⟨v, fun z₁ e => by obtain rfl := k.isClosedEmbedding.injective e; exact hv⟩
  · exact ⟨1, fun z e => (h ⟨z, e⟩).elim⟩

/-- Two frames of a line bundle, pulled back from `Y`, differ by a regular function. -/
theorem regAt_rawMap_inv_mul {Z : Scheme.{0}} (k : Z ⟶ Y) {ℓ : Z.Line} {z : Z} {u v : Y.Rawˣ}
    (hu : ℓ.RegAt z (k.rawMap u)) (hv : ℓ.RegAt z (k.rawMap v)) :
    Z.RegAt z (k.rawMap (↑u⁻¹ * ↑v)) := by
  have := (LineBundle.RegAt.frame_iff' (u := Units.map k.rawMap.toMonoidHom u) hu).mp hv
  rw [map_mul]
  exact this

/-- Frames of `ℓ'` and `ℓ''` over `y` that agree on `Y₀` near `y` glue to a unit on `Y` whose
restrictions are frames of `ℓ'` and `ℓ''`. -/
theorem exists_frame_of_eventually [IsClosedImmersion j'] [IsClosedImmersion j'']
    (sq : IsPullback q' q'' j' j'') {ℓ' : Y'.Line} {ℓ'' : Y''.Line} {y : Y} {v' : Y'.Rawˣ}
    {v'' : Y''.Rawˣ} (h' : ∀ y', j' y' = y → ℓ'.RegAt y' v'.val)
    (h'' : ∀ y'', j'' y'' = y → ℓ''.RegAt y'' v''.val)
    (h : ∀ᶠ w in 𝓝 y, ∀ t, j' (q' t) = w → q'.rawMap v' t = q''.rawMap v'' t) :
    ∃ u : Y.Rawˣ, (∀ y', j' y' = y → ℓ'.RegAt y' (j'.rawMap u)) ∧
      ∀ y'', j'' y'' = y → ℓ''.RegAt y'' (j''.rawMap u) := by
  obtain ⟨s, hs⟩ := exists_rawMap_eq sq v' v''
  refine ⟨LineBundle.unitize s, fun y' e => (h' y' e).congr ?_, fun y'' e => (h'' y'' e).congr ?_⟩
  · subst e
    filter_upwards [(j'.continuous.tendsto y').eventually h] with z' hz'
    have e1 := (hs (j' z') hz').1 z' rfl
    have hunit : IsUnit (s (j' z')) :=
      (j'.isUnit_rawMap s z').mp (e1 ▸ Pi.isUnit_iff.mp v'.isUnit z')
    rw [Scheme.Hom.rawMap_apply, LineBundle.unitize_apply hunit, ← Scheme.Hom.rawMap_apply, e1]
  · subst e
    have h₂ : ∀ᶠ w in 𝓝 (j'' y''), ∀ t, j' (q' t) = w → q'.rawMap v' t = q''.rawMap v'' t := h
    filter_upwards [(j''.continuous.tendsto y'').eventually h₂] with z'' hz''
    have e1 := (hs (j'' z'') hz'').2 z'' rfl
    have hunit : IsUnit (s (j'' z'')) :=
      (j''.isUnit_rawMap s z'').mp (e1 ▸ Pi.isUnit_iff.mp v''.isUnit z'')
    rw [Scheme.Hom.rawMap_apply, LineBundle.unitize_apply hunit, ← Scheme.Hom.rawMap_apply, e1]

/-- Frames at `q' t` and `q'' t` of two line bundles with the same pullback to `Y₀` differ on `Y₀`
by a regular unit at `t`. It lifts to a regular unit at `q'' t`, so the frame of `ℓ''` can be
changed to agree with the one of `ℓ'` on `Y₀` near `t`. -/
theorem exists_frame_eq [IsClosedImmersion q''] {ℓ' : Y'.Line} {ℓ'' : Y''.Line}
    (h : q'.lineMap ℓ' = q''.lineMap ℓ'') (t : Y₀) {v' : Y'.Rawˣ} {v'' : Y''.Rawˣ}
    (hv' : ℓ'.RegAt (q' t) v'.val) (hv'' : ℓ''.RegAt (q'' t) v''.val) :
    ∃ w : Y''.Rawˣ, ℓ''.RegAt (q'' t) w.val ∧
      ∀ᶠ t₁ in 𝓝 t, q'.rawMap v' t₁ = q''.rawMap w t₁ := by
  set ρ : Y₀.Rawˣ := (Units.map q''.rawMap.toMonoidHom v'')⁻¹ *
    Units.map q'.rawMap.toMonoidHom v' with hρ
  have hρreg : Y₀.RegAt t ρ := by
    have a1 : (q'.lineMap ℓ').RegAt t (q'.rawMap v') := LineBundle.RegAt.pull q' t hv'
    have a2 : (q'.lineMap ℓ').RegAt t (Units.map q''.rawMap.toMonoidHom v'').val := by
      rw [h]
      exact LineBundle.RegAt.pull q'' t hv''
    exact a2.frame_iff'.mp a1
  obtain ⟨c, hc⟩ := mapOs'_surjective q'' t (q'' t) rfl (ρ.val t)
  obtain ⟨g, hg, hgc⟩ := Y''.exists_regAt c
  have hgt : ∀ᶠ t₁ in 𝓝 t, q''.rawMap g t₁ = ρ.val t₁ :=
    (hg.map q'' t).eventuallyEq hρreg (by rw [Scheme.Hom.rawMap_apply, hgc]; exact hc)
  have hgu : IsUnit (g (q'' t)) :=
    (q''.isUnit_rawMap g t).mp (hgt.self_of_nhds ▸ Pi.isUnit_iff.mp ρ.isUnit t)
  have hw : Y''.RegAt (q'' t) (LineBundle.unitize g).val :=
    hg.congr ((hg.eventually_isUnit hgu).mono fun _ hy => (LineBundle.unitize_apply hy).symm)
  refine ⟨LineBundle.unitize g * v'', ?_, ?_⟩
  · rw [Units.val_mul]
    exact hv''.left_mul' hw
  · have e : (ρ.val * q''.rawMap v''.val) = q'.rawMap v'.val := by
      change ((Units.map q''.rawMap.toMonoidHom v'')⁻¹).val *
        (Units.map q'.rawMap.toMonoidHom v').val * (Units.map q''.rawMap.toMonoidHom v'').val =
          (Units.map q'.rawMap.toMonoidHom v').val
      rw [mul_right_comm, Units.inv_mul, one_mul]
    filter_upwards [hgt] with t₁ ht₁
    have hu1 : IsUnit (g (q'' t₁)) :=
      (q''.isUnit_rawMap g t₁).mp (ht₁ ▸ Pi.isUnit_iff.mp ρ.isUnit t₁)
    rw [Units.val_mul, map_mul, Pi.mul_apply, Scheme.Hom.rawMap_apply q'' _ t₁,
      LineBundle.unitize_apply hu1, ← Scheme.Hom.rawMap_apply, ht₁, ← Pi.mul_apply, e]

/-- **Local frames.** Two line bundles on `Y'` and `Y''` with the same pullback to `Y₀` have
frames over every point of `Y` that are restrictions of one unit on `Y`. -/
theorem exists_frame [IsClosedImmersion j'] [IsClosedImmersion j'']
    (sq : IsPullback q' q'' j' j'') {ℓ' : Y'.Line} {ℓ'' : Y''.Line}
    (h : q'.lineMap ℓ' = q''.lineMap ℓ'') (y : Y) :
    ∃ u : Y.Rawˣ, (∀ y', j' y' = y → ℓ'.RegAt y' (j'.rawMap u)) ∧
      ∀ y'', j'' y'' = y → ℓ''.RegAt y'' (j''.rawMap u) := by
  have : IsClosedImmersion q'' :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq inferInstance
  have : IsClosedImmersion q' :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
  have hw (t : Y₀) : j'' (q'' t) = j' (q' t) := by
    rw [← Scheme.Hom.comp_apply, ← sq.w, Scheme.Hom.comp_apply]
  obtain ⟨v', hv'⟩ := exists_frame_of_isClosedImmersion j' ℓ' y
  obtain ⟨v'', hv''⟩ := exists_frame_of_isClosedImmersion j'' ℓ'' y
  by_cases ht : ∃ t, j' (q' t) = y
  · obtain ⟨t, rfl⟩ := ht
    obtain ⟨w, hw', hwt⟩ := exists_frame_eq h t (hv' (q' t) rfl) (hv'' (q'' t) (hw t))
    refine exists_frame_of_eventually sq (v'' := w) hv' (fun y'' e => ?_) ?_
    · obtain rfl := j''.isClosedEmbedding.injective (e.trans (hw t).symm)
      exact hw'
    · have := eventually_forall_preimage (q' ≫ j') (y := j' (q' t))
        (P := fun t₁ => q'.rawMap v' t₁ = q''.rawMap w t₁) fun t₁ e => by
          obtain rfl := (q' ≫ j').isClosedEmbedding.injective
            (e.trans (Scheme.Hom.comp_apply q' j' t).symm)
          exact hwt
      filter_upwards [this] with w₁ hw₁ t₁ e
      exact hw₁ t₁ (by rw [Scheme.Hom.comp_apply]; exact e)
  · refine exists_frame_of_eventually sq hv' hv'' ?_
    have := eventually_forall_preimage (q' ≫ j') (y := y)
      (P := fun t₁ => q'.rawMap v' t₁ = q''.rawMap v'' t₁)
      fun t₁ e => (ht ⟨t₁, by rwa [Scheme.Hom.comp_apply] at e⟩).elim
    filter_upwards [this] with w₁ hw₁ t₁ e
    exact hw₁ t₁ (by rw [Scheme.Hom.comp_apply]; exact e)

/-- **Standard result.** Milnor patching for line bundles: let `j' : Y' → Y` and
`j'' : Y'' → Y` be closed immersions whose ideal sheaves meet in zero, and `Y₀ = Y' ×_Y Y''`.
Two line bundles on `Y'` and `Y''` with the same pullback to `Y₀` are the pullbacks of one line
bundle on `Y`.

J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
University Press, 1971, §2; C. Weibel, *The K-book*, Graduate Studies in Mathematics 145, AMS,
2013, Chapter I, Theorem 2.7 (Milnor patching) for the Milnor squares of I.2.6; Stacks Project,
Tag 0D2J. Here `𝒪_Y = 𝒪_{Y'} ×_{𝒪_{Y₀}} 𝒪_{Y''}` stalk by stalk (`exists_mapOs'_eq`,
`eq_zero_of_mapOs'`), a Milnor square as `𝒪_Y → 𝒪_{Y'}` is onto.

Searched Mathlib, TauCeti and openai/math for gluing of line bundles or modules along closed
subschemes (Milnor squares, pinching): nothing found. In openai/math's model a line bundle is a
family of frames in the stalks, so here the line bundle is built from local frames
(`LineBundle.Atlas`) that restrict to frames of `ℓ'` and `ℓ''` (`exists_frame`). -/
theorem exists_lineMap_eq [IsClosedImmersion j'] [IsClosedImmersion j'']
    (sq : IsPullback q' q'' j' j'') (hu : j'.ker ⊓ j''.ker = ⊥) {ℓ' : Y'.Line} {ℓ'' : Y''.Line}
    (h : q'.lineMap ℓ' = q''.lineMap ℓ'') :
    ∃ M : Y.Line, j'.lineMap M = ℓ' ∧ j''.lineMap M = ℓ'' := by
  let a : LineBundle.Atlas Y.𝒪 :=
    { Frame := fun y u => (∀ y', j' y' = y → ℓ'.RegAt y' (j'.rawMap u.val)) ∧
        ∀ y'', j'' y'' = y → ℓ''.RegAt y'' (j''.rawMap u.val)
      eventually := fun {y u} hy =>
        (eventually_forall_preimage j' fun y' e => (hy.1 y' e).eventually).and
          (eventually_forall_preimage j'' fun y'' e => (hy.2 y'' e).eventually)
      cover := exists_frame sq h
      compat := fun {y u v} hu' hv' => Y.regAt_𝒪.mpr <| regAt_of_rawMap hu
        (fun y' e => regAt_rawMap_inv_mul j' (hu'.1 y' e) (hv'.1 y' e))
        (fun y'' e => regAt_rawMap_inv_mul j'' (hu'.2 y'' e) (hv'.2 y'' e)) }
  refine ⟨a.line, LineBundle.ext_frame fun y' => ?_, LineBundle.ext_frame fun y'' => ?_⟩
  · obtain ⟨u, hu'⟩ := a.cover (j' y')
    exact ⟨Units.map j'.rawMap.toMonoidHom u,
      LineBundle.RegAt.pull j' y' (a.regAt_line hu'), hu'.1 y' rfl⟩
  · obtain ⟨u, hu'⟩ := a.cover (j'' y'')
    exact ⟨Units.map j''.rawMap.toMonoidHom u,
      LineBundle.RegAt.pull j'' y'' (a.regAt_line hu'), hu'.2 y'' rfl⟩

/-- **Gluing trivializations.** Let `N` be a line bundle on `Y` whose pullbacks to `Y'` and `Y''`
have global frames `w'` and `w''` that agree on `Y₀`. Then `N` has a global frame. -/
theorem exists_reg_of_rawMap_eq [IsClosedImmersion j'] [IsClosedImmersion j'']
    (sq : IsPullback q' q'' j' j'') (hu : j'.ker ⊓ j''.ker = ⊥) {N : Y.Line} {w' : Y'.Rawˣ}
    {w'' : Y''.Rawˣ} (h' : (j'.lineMap N).Reg w'.val) (h'' : (j''.lineMap N).Reg w''.val)
    (h : q'.rawMap w' = q''.rawMap w'') : ∃ u : Y.Rawˣ, N.Reg u.val := by
  obtain ⟨s, hs⟩ := exists_rawMap_eq sq w' w''
  have hs' (y : Y) := hs y fun t _ => congrFun h t
  have e' : j'.rawMap s = w' := funext fun y' => (hs' (j' y')).1 y' rfl
  have e'' : j''.rawMap s = w'' := funext fun y'' => (hs' (j'' y'')).2 y'' rfl
  have hunit : IsUnit s := Pi.isUnit_iff.mpr fun y => isUnit_of_mapOs' hu
    (fun y' e => by
      rw [← Scheme.Hom.rawMap_apply' j' s y' y e, e']
      exact Pi.isUnit_iff.mp w'.isUnit y')
    (fun y'' e => by
      rw [← Scheme.Hom.rawMap_apply' j'' s y'' y e, e'']
      exact Pi.isUnit_iff.mp w''.isUnit y'')
  refine ⟨hunit.unit, fun y => ?_⟩
  obtain ⟨v, hv⟩ := N.exists_frame' y
  rw [hv.frame_iff', IsUnit.unit_spec]
  refine regAt_of_rawMap hu (fun y' e => ?_) (fun y'' e => ?_)
  · subst e
    have := (LineBundle.RegAt.frame_iff' (u := Units.map j'.rawMap.toMonoidHom v)
      (LineBundle.RegAt.pull j' y' hv)).mp (h' y')
    rw [map_mul, e']
    exact this
  · subst e
    have := (LineBundle.RegAt.frame_iff' (u := Units.map j''.rawMap.toMonoidHom v)
      (LineBundle.RegAt.pull j'' y'' hv)).mp (h'' y'')
    rw [map_mul, e'']
    exact this

/-- Along a closed immersion `k : Z → W`, every raw unit on `Z` (a unit in every stalk) is the
pullback of a raw unit on `W`: the stalk maps of `k` are onto and local. -/
theorem exists_units_map_eq {Z W : Scheme.{0}} (k : Z ⟶ W) [IsClosedImmersion k] (ρ : Z.Rawˣ) :
    ∃ ρ' : W.Rawˣ, Units.map k.rawMap.toMonoidHom ρ' = ρ := by
  obtain ⟨r, hr⟩ := k.rawMap_surjective_of_injective k.isClosedEmbedding.injective
    (fun z => mapOs'_surjective k z (k z) rfl) ρ.val
  refine ⟨LineBundle.unitize r, Units.ext (funext fun z => ?_)⟩
  have hz : IsUnit (r (k z)) :=
    (k.isUnit_rawMap r z).mp (by rw [hr]; exact Pi.isUnit_iff.mp ρ.isUnit z)
  change k.rawMap (LineBundle.unitize r).val z = ρ.val z
  rw [Scheme.Hom.rawMap_apply, LineBundle.unitize_apply hz, ← Scheme.Hom.rawMap_apply, hr]

/-- **Standard result.** Milnor patching for classes of line bundles: let `j' : Y' → Y` and
`j'' : Y'' → Y` be closed immersions whose ideal sheaves meet in zero, and `Y₀ = Y' ×_Y Y''`.
Two classes in `Pic Y'` and `Pic Y''` with the same pullback to `Y₀` are the pullbacks of one
class in `Pic Y`.

J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
University Press, 1971, §2; C. Weibel, *The K-book*, Graduate Studies in Mathematics 145, AMS,
2013, Chapter I, Theorem 2.7 (Milnor patching) and Theorem 3.10 (the Units–Pic sequence of a
Milnor square). Searched Mathlib, TauCeti and openai/math: nothing found. Proof: from
`exists_lineMap_eq`, after changing the representative of the class in `Pic Y''` by a unit lifted
from `Y₀` (`exists_units_map_eq`). -/
theorem exists_picMap_eq [IsClosedImmersion j'] [IsClosedImmersion j'']
    (sq : IsPullback q' q'' j' j'') (hu : j'.ker ⊓ j''.ker = ⊥) (L' : Y'.Pic) (L'' : Y''.Pic)
    (h : q'.picMap L' = q''.picMap L'') :
    ∃ M : Y.Pic, j'.picMap M = L' ∧ j''.picMap M = L'' := by
  have : IsClosedImmersion q'' :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq inferInstance
  obtain ⟨ℓ', rfl⟩ := Y'.pic_surjective L'
  obtain ⟨ℓ'', rfl⟩ := Y''.pic_surjective L''
  rw [Scheme.Hom.picMap_pic, Scheme.Hom.picMap_pic, Scheme.pic_eq] at h
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨ρ', hρ'⟩ := exists_units_map_eq q'' ρ⁻¹
  obtain ⟨M, hM', hM''⟩ := exists_lineMap_eq sq hu (ℓ' := ℓ')
    (ℓ'' := Y''.principalLine ρ' * ℓ'') (by
      rw [map_mul, Scheme.Hom.lineMap_principalLine, hρ', ← hρ, ← mul_assoc, ← map_mul,
        inv_mul_cancel, map_one, one_mul])
  refine ⟨Y.pic M, by rw [Scheme.Hom.picMap_pic, hM'], ?_⟩
  rw [Scheme.Hom.picMap_pic, hM'', Scheme.pic_mul, Scheme.pic_principalLine, zero_add]

/-- **Standard result.** Uniqueness in Milnor patching: let `j' : Y' → Y` and `j'' : Y'' → Y` be
closed immersions whose ideal sheaves meet in zero, and `Y₀ = Y' ×_Y Y''`. If the projection
`q'' : Y₀ → Y''` has a retraction, then a class in `Pic Y` is determined by its pullbacks to
`Y'` and `Y''`.

C. Weibel, *The K-book*, Graduate Studies in Mathematics 145, AMS, 2013, Chapter I,
Theorem 3.10 (the Units–Pic sequence): the kernel of `Pic Y → Pic Y' × Pic Y''` is the cokernel
of `Γ(Y', 𝒪)ˣ × Γ(Y'', 𝒪)ˣ → Γ(Y₀, 𝒪)ˣ`, which vanishes when `q''` has a retraction. Searched
Mathlib, TauCeti and openai/math: nothing found. Proof: from `exists_reg_of_rawMap_eq`. -/
theorem picMap_eq_of_retraction [IsClosedImmersion j'] [IsClosedImmersion j'']
    (sq : IsPullback q' q'' j' j'') (hu : j'.ker ⊓ j''.ker = ⊥) (r : Y'' ⟶ Y₀)
    (hr : q'' ≫ r = 𝟙 Y₀) {M₁ M₂ : Y.Pic} (h' : j'.picMap M₁ = j'.picMap M₂)
    (h'' : j''.picMap M₁ = j''.picMap M₂) : M₁ = M₂ := by
  rw [← sub_eq_zero] at h' h'' ⊢
  rw [← map_sub] at h' h''
  obtain ⟨n, hn⟩ := Y.pic_surjective (M₁ - M₂)
  rw [← hn] at h' h'' ⊢
  rw [Scheme.Hom.picMap_pic, Scheme.pic_eq_zero] at h' h''
  obtain ⟨u', hu'⟩ := h'
  obtain ⟨u'', hu''⟩ := h''
  have r' : (j'.lineMap n).Reg (u'⁻¹).val := by
    rw [eq_inv_of_mul_eq_one_right hu', ← map_inv]
    exact Y'.reg_principalLine u'⁻¹
  have r'' : (j''.lineMap n).Reg (u''⁻¹).val := by
    rw [eq_inv_of_mul_eq_one_right hu'', ← map_inv]
    exact Y''.reg_principalLine u''⁻¹
  set ρ : Y₀.Rawˣ := (Units.map q''.rawMap.toMonoidHom u''⁻¹)⁻¹ *
    Units.map q'.rawMap.toMonoidHom u'⁻¹ with hρ
  have hreg (t : Y₀) : Y₀.RegAt t ρ := by
    have a1 : ((q' ≫ j').lineMap n).RegAt t (q'.rawMap (u'⁻¹).val) := by
      rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
      exact LineBundle.RegAt.pull q' t (r' (q' t))
    have a2 : ((q' ≫ j').lineMap n).RegAt t (Units.map q''.rawMap.toMonoidHom u''⁻¹).val := by
      rw [sq.w, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
      exact LineBundle.RegAt.pull q'' t (r'' (q'' t))
    exact a2.frame_iff'.mp a1
  set ρ' : Y''.Rawˣ := Units.map r.rawMap.toMonoidHom ρ with hρ'
  have hρ'q : q''.rawMap ρ'.val = ρ.val := by
    change q''.rawMap (r.rawMap ρ.val) = ρ.val
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, hr, Scheme.Hom.id_rawMap,
      RingHom.id_apply]
  obtain ⟨u, hu⟩ := exists_reg_of_rawMap_eq sq hu (N := n) (w' := u'⁻¹)
    (w'' := ρ' * (u''⁻¹ : Y''.Rawˣ)) r'
    (by
      rw [Units.val_mul]
      exact r''.left_mul' fun y'' => (hreg (r y'')).map r y'')
    (by
      rw [Units.val_mul, map_mul, hρ'q]
      change (Units.map q'.rawMap.toMonoidHom u'⁻¹).val =
        ((Units.map q''.rawMap.toMonoidHom u''⁻¹)⁻¹).val *
          (Units.map q'.rawMap.toMonoidHom u'⁻¹).val *
            (Units.map q''.rawMap.toMonoidHom u''⁻¹).val
      rw [mul_right_comm, Units.inv_mul, one_mul])
  rw [hu.eq_principalLine, Scheme.pic_principalLine]

end SectionConjecture.Standard.MilnorPatching
