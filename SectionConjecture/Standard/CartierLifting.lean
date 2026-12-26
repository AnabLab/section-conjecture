import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.SpCut
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.FlatThick
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import SectionConjecture.Standard.ArtinianBaseChange
import SectionConjecture.Standard.CartierLifting.Algebra

/-!
# Relative effective Cartier divisors: lifting and base change

A relative effective Cartier divisor on `X → T` is given here by its data: a regular section `σ` of
a line bundle on `X`, a non-zero-divisor in every local ring, whose zero scheme `Z` is flat over
`T` (The Stacks Project, Tag 062T).

* `exists_lift`: a divisor that consists of finitely many closed points lifts along a nilpotent
  thickening of an affine base. The local equations are lifted one point at a time, and the line
  bundle `𝒪(Z)` is built from them (`exists_lift_raw`, `exists_line_reg`), so that no cohomological
  obstruction appears;
* `isRegular_rawMap`: `σ` stays a non-zero-divisor after any base change (Tag 056Q);
* `h_fiber_eq`: the fibres of a base change have the same cohomology of the structure sheaf.
-/

open CategoryTheory Limits AlgebraicGeometry Topology Filter OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.CartierLifting

/-- A raw function `σ` that is locally a unit times a regular function, and a non-zero-divisor in
every local ring, is a regular section of a line bundle, `𝒪(D)` for the divisor `D = (σ)`. -/
theorem exists_line_reg {X : Scheme.{0}} (σ : X.Raw) (hσ : ∀ x, IsRegular (σ x))
    (h : ∀ x, ∃ u : X.Rawˣ, X.RegAt x (↑(u⁻¹) * σ)) : ∃ L : X.Line, L.Reg σ := by
  let a : LineBundle.Atlas X.𝒪 :=
    { Frame := fun x (u : X.Rawˣ) ↦ X.RegAt x ((u⁻¹).val * σ)
      cover := h
      eventually := fun hx ↦ hx.eventually
      compat := @fun x (u v : X.Rawˣ) hu hv ↦ by
        change (1 : X.Line).RegAt x _
        refine hv.line.div (Eventually.of_forall fun y ↦ mul_mem
          (LineBundle.isUnit_apply (R := X.𝒪) _ _).mem_nonZeroDivisors
          (isRegular_iff_mem_nonZeroDivisors.mp (hσ y))) ?_
        rw [one_mul]
        have eq : ↑(v⁻¹) * σ * (↑(u⁻¹) * v.val) = ↑(u⁻¹) * σ := by
          calc
            _ = ↑(u⁻¹) * (v.val * (↑(v⁻¹) * σ)) := by ac_rfl
            _ = _ := by rw [Units.mul_inv_cancel_left]
        exact eq.symm ▸ hu.line }
  refine ⟨a.line, fun x ↦ ?_⟩
  obtain ⟨u, hu⟩ := a.cover x
  exact (a.regAt_line hu).frame_iff'.mpr hu

/-- **Lifting the equation of a finite divisor along a closed immersion with the same points.**
Let `σ₀` be a section of a line bundle on `X₀`, vanishing only at finitely many closed points. Then
there is a `σ` on `X`, locally a unit times a regular function, whose restriction to `X₀` generates
the same ideals as `σ₀`. -/
theorem exists_lift_raw {X₀ X : Scheme.{0}} (i : X₀ ⟶ X) [IsClosedImmersion i] [Surjective i]
    {L₀ : X₀.Line} {σ₀ : X₀.Raw} (hL₀ : L₀.Reg σ₀)
    (hfin : {y | ¬ IsUnit (σ₀ y)}.Finite) (hcl : ∀ y, ¬ IsUnit (σ₀ y) → IsClosed {y}) :
    ∃ σ : X.Raw, (∀ x, ∃ u : X.Rawˣ, X.RegAt x (↑(u⁻¹) * σ)) ∧
      ∃ w, (∀ y, IsUnit (w y)) ∧ i.rawMap σ = σ₀ * w := by
  classical
  -- A regular function `f y` near `i y` that lifts the equation of the divisor near `y`.
  have ex (y : X₀) : ∃ (f : X.Raw) (w : X₀.Raw), X.RegAt (i y) f ∧ (∀ z, IsUnit (w z)) ∧
      ∀ᶠ z in 𝓝 y, i.mapOs z (f (i z)) = σ₀ z * w z := by
    obtain ⟨u, hu⟩ := L₀.exists_frame' y
    have h₁ := hu.frame_iff'.mp (hL₀ y)
    obtain ⟨a, ha⟩ := SurjectiveOnStalks.stalkMap_surjective i y ((↑(u⁻¹) * σ₀ : X₀.Raw) y)
    obtain ⟨f, hf, rfl⟩ := X.exists_regAt (x := i y) a
    refine ⟨f, ↑(u⁻¹), hf, fun z ↦ LineBundle.isUnit_apply (R := X₀.𝒪) _ z, ?_⟩
    exact ((hf.map i y).eventuallyEq h₁ ha).mono fun z hz ↦ hz.trans (mul_comm _ _)
  choose f w hf hw hfw using ex
  let s (x : X) : X₀ := (i.surjective x).choose
  have hs (x : X) : i (s x) = x := (i.surjective x).choose_spec
  have hsi (y : X₀) : s (i y) = y := i.isClosedEmbedding.injective (hs _)
  let σ : X.Raw := fun x ↦ if IsUnit (σ₀ (s x)) then 1 else f (s x) x
  refine ⟨σ, fun x ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := i.surjective x
    -- Near `y` the divisor is contained in `{y}`.
    have hev : ∀ᶠ z in 𝓝 y, z ≠ y → IsUnit (σ₀ z) := by
      have : IsClosed ({y | ¬ IsUnit (σ₀ y)} \ {y}) := by
        have hd : ({y | ¬ IsUnit (σ₀ y)} \ {y} : Set X₀) =
            ⋃ z ∈ ({y | ¬ IsUnit (σ₀ y)} \ {y} : Set X₀), {z} := (Set.biUnion_of_singleton _).symm
        rw [hd]
        exact (hfin.subset Set.sdiff_subset).isClosed_biUnion fun z hz ↦ hcl z hz.1
      filter_upwards [this.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)] with z hz hne
      by_contra hu
      exact hz ⟨hu, hne⟩
    by_cases hy : IsUnit (σ₀ y)
    · refine ⟨1, ?_⟩
      rw [inv_one, Units.val_one, one_mul]
      refine (X.regAt_one _).congr ?_
      rw [i.isClosedEmbedding.isInducing.nhds_eq_comap] at hev
      have hev' := (eventually_comap.mp hev)
      filter_upwards [hev'] with x hx
      have : IsUnit (σ₀ (s x)) := by
        by_cases h : s x = y
        · rwa [h]
        · exact hx _ (hs x) h
      exact (ite_eq_left this).symm
    · -- the frame: `1` at `y`, and the inverse of the equation elsewhere
      let v : X.Raw := fun x ↦ if h : x ≠ i y ∧ IsUnit (f y x) then f y x else 1
      have hv : IsUnit v := Pi.isUnit_iff.mpr fun x ↦ by
        by_cases h : x ≠ i y ∧ IsUnit (f y x)
        · simpa only [v, dite_eq_left h] using h.2
        · simpa only [v, dite_eq_right h] using isUnit_one
      refine ⟨hv.unit⁻¹, ?_⟩
      rw [inv_inv, IsUnit.unit_spec]
      refine (hf y).congr ?_
      have hev2 := hev.and (hfw y)
      rw [i.isClosedEmbedding.isInducing.nhds_eq_comap] at hev2
      filter_upwards [eventually_comap.mp hev2] with x hx
      obtain ⟨hx₁, hx₂⟩ := hx (s x) (hs x)
      by_cases h : x = i y
      · subst h
        have h₁ : v (i y) = 1 := dite_eq_right (fun h ↦ h.1 rfl)
        have h₂ : σ (i y) = f y (i y) := by
          change (if _ then _ else _) = _
          rw [hsi, ite_eq_right hy]
        rw [Pi.mul_apply, h₁, h₂, one_mul]
      · have hne : s x ≠ y := fun e ↦ h (by rw [← hs x, e])
        have hu := hx₁ hne
        have h₃ : IsUnit (f y x) := by
          have := hu.mul (hw y (s x))
          rw [← hx₂, isUnit_map_iff] at this
          rwa [hs] at this
        have h₁ : v x = f y x := dite_eq_left ⟨h, h₃⟩
        have h₂ : σ x = 1 := ite_eq_left hu
        rw [Pi.mul_apply, h₁, h₂, mul_one]
  · have key (y : X₀) : ∃ c, IsUnit c ∧ i.rawMap σ y = σ₀ y * c := by
      by_cases hy : IsUnit (σ₀ y)
      · refine ⟨↑hy.unit⁻¹, Units.isUnit _, ?_⟩
        rw [IsUnit.mul_val_inv, Scheme.Hom.rawMap_apply]
        have : σ (i y) = 1 := ite_eq_left (by rwa [hsi])
        rw [this, map_one]
      · refine ⟨w y y, hw y y, ?_⟩
        rw [Scheme.Hom.rawMap_apply]
        have : σ (i y) = f y (i y) := by
          change (if _ then _ else _) = _
          rw [hsi, ite_eq_right hy]
        rw [this, (hfw y).self_of_nhds]
    choose c hc e using key
    exact ⟨c, hc, funext e⟩

/-- A morphism to `Spec B` is flat if all local rings are flat over `B`. -/
theorem flat_of_flat_aloc {B : Type} [CommRing B] {Z : Scheme.{0}} (q : Z ⟶ Sp B)
    (h : ∀ z, (Lift.aloc q z).Flat) : Flat q := by
  refine Flat.of_stalkMap _ fun z ↦ ?_
  let e : B →+* (Sp B).Os (q z) := Lift.aloc (𝟙 (Sp B)) (q z)
  have he : (q.mapOs z).comp e = Lift.aloc q z := RingHom.ext fun b ↦ by
    have := q.comp_spStalk (𝟙 (Sp B)) z b
    rw [Category.comp_id] at this
    exact this.symm
  let := e.toAlgebra
  let := (q.mapOs z).toAlgebra
  let := (Lift.aloc q z).toAlgebra
  have : IsScalarTower B ((Sp B).Os (q z)) (Z.Os z) := .of_algebraMap_eq' he.symm
  have : (q z).asIdeal.IsPrime := PrimeSpectrum.isPrime (R := B) (q z)
  let ε : Localization.AtPrime (q z).asIdeal ≃ₐ[B] (Sp B).Os (q z) :=
    { (Sp.osEquiv (q z)).symm with
      commutes' := fun b ↦ by
        change (Sp.osEquiv (q z)).symm (algebraMap B _ b) = Lift.aloc (𝟙 (Sp B)) (q z) b
        rw [RingEquiv.symm_apply_eq, ← Sp.osEquiv_raw]
        congr 1
        change _ = (𝟙 (Sp B) : Sp B ⟶ Sp B).spCoord b (q z)
        rw [Scheme.Hom.spCoord_def, Scheme.Hom.id_rawMap]
        rfl }
  have : IsLocalization (q z).asIdeal.primeCompl ((Sp B).Os (q z)) :=
    IsLocalization.isLocalization_of_algEquiv _ ε
  exact (Module.flat_iff_of_isLocalization ((Sp B).Os (q z)) (q z).asIdeal.primeCompl
    (Z.Os z)).mpr (h z)

/-- **Relative effective Cartier divisors lift along nilpotent thickenings.** Let `B → B₀` be a
surjection with nilpotent kernel, `X` flat over `B` and `X₀ = X ⊗ B₀`. Let `Z₀ ⊆ X₀` be the zero
scheme of a regular section `σ₀` of a line bundle, flat over `B₀` and consisting of finitely many
closed points. Then `Z₀` is the restriction of the zero scheme `Z` of a regular section of a line
bundle on `X` with `Z` flat over `B`.

There is no obstruction: at each point of `Z₀` one lifts the local equation, and the line bundle
`𝒪(Z)` is trivial away from these points. -/
theorem exists_lift {B B₀ : Type} [CommRing B] [CommRing B₀] (g : B →+* B₀)
    (hg : Function.Surjective g) (hnil : IsNilpotent (RingHom.ker g)) {X₀ X Z₀ : Scheme.{0}}
    {i : X₀ ⟶ X} {p₀ : X₀ ⟶ Sp B₀} {p : X ⟶ Sp B} (sq : IsPullback i p₀ p (Sp.map g)) [Flat p]
    [Surjective i] {j₀ : Z₀ ⟶ X₀} {L₀ : X₀.Line} {σ₀ : X₀.Raw} (hL₀ : L₀.Reg σ₀)
    (hσ₀ : ∀ x, IsRegular (σ₀ x)) (hj₀ : j₀.IsHypersurface σ₀) [Flat (j₀ ≫ p₀)] [Finite Z₀]
    (hcl : ∀ z, IsClosed {j₀ z}) :
    ∃ (L : X.Line) (σ : X.Raw) (Z : Scheme.{0}) (j : Z ⟶ X) (b : Z₀ ⟶ Z), L.Reg σ ∧
      (∀ x, IsRegular (σ x)) ∧ j.IsHypersurface σ ∧ Flat (j ≫ p) ∧ IsPullback b j₀ j i := by
  have : IsClosedImmersion (Sp.map g) := IsClosedImmersion.spec_of_surjective _ hg
  have : IsClosedImmersion i := MorphismProperty.of_isPullback sq.flip this
  have := hj₀.closed
  have hset : {y | ¬ IsUnit (σ₀ y)} = Set.range j₀ := Set.ext fun y ↦ (hj₀.mem_range_iff y).symm
  obtain ⟨σ, hu, w, hw, e⟩ := exists_lift_raw i hL₀ (hset ▸ Set.finite_range j₀) (by
    intro y hy
    obtain ⟨z, rfl⟩ := (hj₀.mem_range_iff y).mpr hy
    exact hcl z)
  have hσi (y : X₀) : i.mapOs y (σ (i y)) = σ₀ y * w y := congrFun e y
  have key (z : Z₀) : IsRegular (σ (i (j₀ z))) ∧
      ((Ideal.Quotient.mk (Ideal.span {σ (i (j₀ z))})).comp (Lift.aloc p (i (j₀ z)))).Flat := by
    refine isRegular_and_flat_of_lift g hg hnil (Lift.aloc p (i (j₀ z))) (p.flat_spStalk _)
      (i.mapOs (j₀ z)) (SurjectiveOnStalks.stalkMap_surjective i _) ?_ (Lift.aloc p₀ (j₀ z))
      (Lift.map_aloc sq.w _) (j₀.mapOs z) (SurjectiveOnStalks.stalkMap_surjective j₀ _) _ ?_ ?_ ?_
    · rw [← i.stalk_ker, Lift.stalk_pullback_ker sq]
    · rw [hσi]
      exact (hσ₀ _).mul (hw _).isRegular
    · rw [← j₀.stalk_ker, hj₀.stalk, hσi, Ideal.span_singleton_mul_right_unit (hw _)]
    · have : (j₀.mapOs z).comp (Lift.aloc p₀ (j₀ z)) = Lift.aloc (j₀ ≫ p₀) z :=
        RingHom.ext fun b ↦ (j₀.comp_spStalk p₀ z b).symm
      rw [this]
      exact (j₀ ≫ p₀).flat_spStalk z
  have hreg (x : X) : IsRegular (σ x) := by
    obtain ⟨y, rfl⟩ := i.surjective x
    by_cases hy : IsUnit (σ₀ y)
    · have := hy.mul (hw y)
      rw [← hσi, isUnit_map_iff] at this
      exact this.isRegular
    · obtain ⟨z, rfl⟩ := (hj₀.mem_range_iff y).mpr hy
      exact (key z).1
  obtain ⟨L, hL⟩ := exists_line_reg σ hreg hu
  obtain ⟨Z, j, hj⟩ := hL.exists_isHypersurface
  have := hj.closed
  have hj₀' : j₀.IsHypersurface (i.rawMap σ) := ⟨hj₀.closed, fun y ↦ by
    rw [hj₀.stalk, e, Pi.mul_apply, Ideal.span_singleton_mul_right_unit (hw _)]⟩
  obtain ⟨b, hb⟩ := hj.exists_pullback hj₀'
  refine ⟨L, σ, Z, j, b, hL, hreg, hj, flat_of_flat_aloc _ fun z ↦ ?_, hb⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, i (j₀ z₀) = j z := by
    obtain ⟨y, hy⟩ := i.surjective (j z)
    obtain ⟨z₀, rfl⟩ := (hj₀'.mem_range_iff y).mpr (by
      rw [i.isUnit_rawMap, hy]
      exact hj.nonunit z)
    exact ⟨z₀, hy⟩
  have h₁ := (key z₀).2
  rw [hz₀] at h₁
  have h₂ : Lift.aloc (j ≫ p) z = (j.mapOs z).comp (Lift.aloc p (j z)) :=
    RingHom.ext fun b ↦ j.comp_spStalk p z b
  have hk : RingHom.ker (j.mapOs z) = Ideal.span {σ (j z)} := by rw [← j.stalk_ker, hj.stalk]
  rw [h₂]
  exact (flat_quotient_iff _ (j.mapOs z) (SurjectiveOnStalks.stalkMap_surjective j _) hk).mp h₁

/-- The equation of a relative effective Cartier divisor `Z ⊆ X` over `T`, with `Z` flat over `T`,
stays a non-zero-divisor after every base change `T' → T` (The Stacks Project, Tag 056Q). -/
theorem isRegular_rawMap {X X' T T' Z : Scheme.{0}} {p : X ⟶ T} {f : T' ⟶ T} {a : X' ⟶ X}
    {p' : X' ⟶ T'} (sq : IsPullback a p' p f) {j : Z ⟶ X} {σ : X.Raw} (hσ : ∀ x, IsRegular (σ x))
    (hj : j.IsHypersurface σ) [Flat (j ≫ p)] (x' : X') : IsRegular (a.rawMap σ x') := by
  have := hj.closed
  by_cases hu : IsUnit (σ (a x'))
  · exact (hu.map (a.mapOs x')).isRegular
  obtain ⟨z, hz⟩ := (hj.mem_range_iff _).mpr hu
  have hpt : f (p' x') = p (a x') := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq.w]
  -- Affine neighbourhoods `V`, `V'`, `U`, `W` of the images of `x'` in `T`, `T'`, `X`, and of `x'`.
  obtain ⟨V, hV, htV, -⟩ := exists_isAffineOpen_mem_and_subset (x := p (a x')) (U := ⊤) trivial
  obtain ⟨V', hV', htV', hVV'⟩ := exists_isAffineOpen_mem_and_subset (x := p' x') (U := f ⁻¹ᵁ V)
    (by change f (p' x') ∈ V; rwa [hpt])
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (x := a x') (U := p ⁻¹ᵁ V) htV
  let W := a ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V'
  have hxW : x' ∈ W := ⟨hxU, htV'⟩
  have hW : IsAffineOpen W := by
    have : IsAffine _ := hV
    have : IsAffine _ := hV'
    have : IsAffine _ := hU
    exact .of_isIso (Scheme.Hom.isPullback_resLE sq hVV' hUV rfl).isoPullback.hom
  have hpo := (isIso_pushoutSection_iff sq hVV' hUV (rfl : W = _)).mp
    (isIso_pushoutSection_of_isAffineOpen sq hVV' hUV rfl hV hV' hU)
  let := (p.appLE V U hUV).hom.toAlgebra
  let := (f.appLE V V' hVV').hom.toAlgebra
  let := (a.appLE U W inf_le_left).hom.toAlgebra
  let := (p'.appLE V' W inf_le_right).hom.toAlgebra
  let := ((a.appLE U W inf_le_left).hom.comp (p.appLE V U hUV).hom).toAlgebra
  have : IsScalarTower Γ(T, V) Γ(X, U) Γ(X', W) := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(T, V) Γ(T', V') Γ(X', W) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hpo.w)
  have : Algebra.IsPushout Γ(T, V) Γ(T', V') Γ(X, U) Γ(X', W) :=
    CommRingCat.isPushout_iff_isPushout.mp hpo.flip
  let := (X.germOs U (a x') hxU).toAlgebra
  let := (X'.germOs W x' hxW).toAlgebra
  let := (a.mapOs x').toAlgebra
  let := ((a.mapOs x').comp (X.germOs U (a x') hxU)).toAlgebra
  have : IsScalarTower Γ(X, U) (X.Os (a x')) (X'.Os x') := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(X, U) Γ(X', W) (X'.Os x') := .of_algebraMap_eq fun s ↦ by
    change a.mapOs x' (X.germOs U _ hxU s) = X'.germOs W x' hxW (a.appLE U W inf_le_left s)
    erw [a.mapOs_germOs]
    exact (X'.germOs_res (homOfLE (inf_le_left : W ≤ a ⁻¹ᵁ U)) x' hxW _).symm
  have h₁ := hU.isLocalization_stalk ⟨a x', hxU⟩
  have : IsLocalization (hU.primeIdealOf ⟨a x', hxU⟩).asIdeal.primeCompl (X.Os (a x')) := h₁
  have h₂ := hW.isLocalization_stalk ⟨x', hxW⟩
  have : IsLocalization (hW.primeIdealOf ⟨x', hxW⟩).asIdeal.primeCompl (X'.Os x') := h₂
  have : Module.Flat Γ(X', W) (X'.Os x') :=
    IsLocalization.flat _ (hW.primeIdealOf ⟨x', hxW⟩).asIdeal.primeCompl
  refine isRegular_baseChange (R := Γ(T, V)) (A₀ := Γ(X, U)) (D := Γ(T', V')) (P := Γ(X', W))
    (hU.primeIdealOf ⟨a x', hxU⟩).asIdeal.primeCompl (σ (a x')) (hσ _) ?_
  -- Flatness of `𝒪_{Z, z}` over `Γ(T, V)`.
  have key : ∀ (x : X) (hx : x ∈ U), j z = x →
      ((Ideal.Quotient.mk (Ideal.span {σ x})).comp
        ((X.germOs U x hx).comp (p.appLE V U hUV).hom)).Flat := by
    rintro _ hx rfl
    have hk : RingHom.ker (j.mapOs z) = Ideal.span {σ (j z)} := by rw [← j.stalk_ker, hj.stalk]
    refine (flat_quotient_iff _ (j.mapOs z) (SurjectiveOnStalks.stalkMap_surjective j _) hk).mpr ?_
    have hzV : (j ≫ p) z ∈ V := by
      rw [Scheme.Hom.comp_apply]
      exact hUV hx
    have e : (j.mapOs z).comp ((X.germOs U _ hx).comp (p.appLE V U hUV).hom) =
        ((j ≫ p).mapOs z).comp (T.germOs V _ hzV) := by
      ext s
      rw [Scheme.Hom.comp_mapOs]
      change j.mapOs z (X.germOs U _ hx (p.appLE V U hUV s)) =
        j.mapOs z (p.mapOs (j z) (T.germOs V _ hzV s))
      congr 1
      erw [p.mapOs_germOs]
      exact X.germOs_res (homOfLE hUV) _ hx _
    rw [e]
    have hs := hV.isLocalization_stalk ⟨(j ≫ p) z, hzV⟩
    let := (T.germOs V _ hzV).toAlgebra
    have : IsLocalization (hV.primeIdealOf ⟨(j ≫ p) z, hzV⟩).asIdeal.primeCompl
      (T.Os ((j ≫ p) z)) := hs
    have : (T.germOs V _ hzV).Flat :=
      IsLocalization.flat (T.Os ((j ≫ p) z))
        (hV.primeIdealOf ⟨(j ≫ p) z, hzV⟩).asIdeal.primeCompl
    exact this.comp (Flat.stalkMap (j ≫ p) z)
  exact key _ hxU hz

/-- The dimension of the cohomology of the structure sheaf of a fibre does not change under base
change. -/
theorem h_fiber_eq {Z Z' T T' : Scheme.{0}} {q : Z ⟶ T} {f : T' ⟶ T} {a : Z' ⟶ Z} {q' : Z' ⟶ T'}
    (sq : IsPullback a q' q f) [QuasiCompact q] [QuasiSeparated q] (t : T') (n : ℤ) :
    (RingSh.free (q'.fiber t).𝒪 Unit).h (k := T'.residueField t) (q'.fiberToSpecResidueField t) n =
      (RingSh.free (q.fiber (f t)).𝒪 Unit).h (k := T.residueField (f t))
        (q.fiberToSpecResidueField (f t)) n := by
  have sq' := isPullback_fiberToSpecResidueField_of_isPullback sq t
  have : QuasiSeparatedSpace (q.fiber (f t)) := by
    have : QuasiSeparated (q.fiberToSpecResidueField (f t)) :=
      inferInstanceAs (QuasiSeparated (pullback.snd q (T.fromSpecResidueField (f t))))
    exact quasiSeparatedSpace_of_quasiSeparated (q.fiberToSpecResidueField (f t))
  let a' : q'.fiber t ⟶ q.fiber (f t) := pullback.map q' (T'.fromSpecResidueField t) q
    (T.fromSpecResidueField (f t)) a (Spec.map (f.residueFieldMap t)) f sq.w.symm (by simp)
  have : CompactSpace ↥(pullback q (T.fromSpecResidueField (f t))) :=
    inferInstanceAs (CompactSpace (q.fiber (f t)))
  have : QuasiSeparatedSpace ↥(pullback q (T.fromSpecResidueField (f t))) := ‹_›
  refine ((ModSh.pbFree Unit a').h_eq (k := T'.residueField t) _ n).symm.trans ?_
  exact ModSh.h_pb (k := T.residueField (f t)) (K := T'.residueField t)
    (σ := (f.residueFieldMap t).hom) sq' (RingSh.vb_free _ Unit).qc n

end SectionConjecture.CartierLifting
