import SectionConjecture.Standard.ReducedCurveH1
import SectionConjecture.Standard.ProperGlobalSections
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Functorial

/-!
# Structure sheaves of reduced curves: unions and normalizations

We compare the structure sheaf of a reduced scheme `X` with pushforwards of structure sheaves,
and deduce relations between `h⁰` and `h¹` over a field.

* **Union of two closed subschemes.** Let `ν_b : C_b → X` (`b : Bool`) be closed immersions that
  cover `X`, and `Z = C_true ×_X C_false` with `j : Z → X`. If `X` is reduced, then
  `0 → 𝒪_X → ν_{true*} 𝒪 ⊕ ν_{false*} 𝒪 → j_* 𝒪_Z → 0` is exact
  (`shortExact_toPiFwd_diffFwd`). The first map is injective as `X` is reduced. Exactness in the
  middle holds on each affine open `V`: the ring `Γ(V, 𝒪_X)` maps onto the rings of functions on
  the `ν_b⁻¹ V`, and two functions on them that agree on `j⁻¹ V` come from one function on `V`
  (`exists_eq_of_isPushout`, applied to `isPushout_appTop_of_isPullback`). Over an algebraically
  closed field the cohomology sequence gives
  `h¹(𝒪_{C_true}) + h¹(𝒪_{C_false}) + h⁰(𝒪_Z) = h¹(𝒪_X) + 1` if `X` and the `C_b` are reduced,
  connected and proper and `Z` is finite (`h_one_add_h_one_add_h_zero`).
* **Normalization.** Let `X` be reduced of dimension one and proper over a field, and `ν : C → X`
  finite, surjective, and an open immersion over a dense open subset. The cokernel `Q` of the
  injection `𝒪_X → ν_* 𝒪_C` vanishes at the points of height `≥ 1`, so `h^i(Q) = 0` for `i ≥ 1`
  and `χ(Q) = h⁰(Q) = h⁰(𝒪_C) - h⁰(𝒪_X) + h¹(𝒪_X) - h¹(𝒪_C)`. If `𝒪_X` and `𝒪_C` have the same
  `h⁰` and `h¹`, then `χ(Q) = 0`, hence `Q = 0` (`ModSh.DimLT.euler_pos`). Then `ν` is a surjective
  closed immersion into a reduced scheme, hence an isomorphism (`isIso_of_h_eq`); compare
  R. Hartshorne, *Algebraic Geometry*, IV, Exercise 1.8.
-/

noncomputable section

namespace SectionConjecture.Standard.ReducedCurveExact

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open SectionConjecture.Standard.ReducedCurveH1

universe u

/-! ### Algebra -/

/-- In a pushout square of commutative rings whose legs `f`, `g` are surjective, two elements
with the same image in the pushout are the images of one element. -/
theorem exists_eq_of_isPushout {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {inl : B ⟶ D} {inr : C ⟶ D} (h : IsPushout f g inl inr) (hf : Function.Surjective f)
    (hg : Function.Surjective g) {b : B} {c : C} (e : inl b = inr c) :
    ∃ a, f a = b ∧ g a = c := by
  let I : Ideal A := RingHom.ker f.hom ⊔ RingHom.ker g.hom
  have hI (J : Ideal A) (hJ : J ≤ I) : J ≤ RingHom.ker (Ideal.Quotient.mk I) := by
    rwa [Ideal.mk_ker]
  let α : B →+* A ⧸ I := f.hom.liftOfSurjective hf ⟨Ideal.Quotient.mk I, hI _ le_sup_left⟩
  let β : C →+* A ⧸ I := g.hom.liftOfSurjective hg ⟨Ideal.Quotient.mk I, hI _ le_sup_right⟩
  have hα (a : A) : α (f a) = Ideal.Quotient.mk I a :=
    f.hom.liftOfSurjective_comp_apply hf _ a
  have hβ (a : A) : β (g a) = Ideal.Quotient.mk I a :=
    g.hom.liftOfSurjective_comp_apply hg _ a
  have w : f ≫ CommRingCat.ofHom α = g ≫ CommRingCat.ofHom β := by
    ext a
    exact (hα a).trans (hβ a).symm
  obtain ⟨s₁, rfl⟩ := hf b
  obtain ⟨s₂, rfl⟩ := hg c
  have h2 : h.desc _ _ w (inl (f s₁)) = α (f s₁) := by
    rw [← CommRingCat.comp_apply, h.inl_desc]
    rfl
  have h3 : h.desc _ _ w (inr (g s₂)) = β (g s₂) := by
    rw [← CommRingCat.comp_apply, h.inr_desc]
    rfl
  have e' : Ideal.Quotient.mk I s₁ = Ideal.Quotient.mk I s₂ := by
    rw [← hα, ← hβ, ← h2, ← h3, e]
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq.mp e')
  refine ⟨s₁ - y, ?_, ?_⟩
  · rw [map_sub, (RingHom.mem_ker).mp hy, sub_zero]
  · have : s₁ - y = s₂ + z := by linear_combination -hyz
    rw [this, map_add, (RingHom.mem_ker).mp hz, add_zero]

/-- On a reduced scheme, a function that vanishes on every member of a family of morphisms that
cover the scheme is zero. -/
theorem eq_zero_of_app_eq_zero {X : Scheme.{u}} [IsReduced X] {ι : Type*} {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ X) (hf : ∀ x, ∃ i y, f i y = x) {V : X.Opens} (s : Γ(X, V))
    (h : ∀ i, (f i).app V s = 0) : s = 0 := by
  refine (basicOpen_eq_bot_iff s).mp (eq_bot_iff.mpr fun x hx => ?_)
  obtain ⟨i, y, rfl⟩ := hf x
  have hy : y ∈ f i ⁻¹ᵁ X.basicOpen s := hx
  rw [Scheme.preimage_basicOpen, h i, Scheme.basicOpen_zero] at hy
  exact hy

/-- `f.resLE U V e` induces `f.appLE U V e` on global sections. -/
theorem resLE_appTop_comp_topIso_hom {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : (f.resLE U V e).appTop ≫ V.topIso.hom = U.topIso.hom ≫ f.appLE U V e :=
  (arrowResLEAppIso f U V e).hom.w.symm

/-! ### The map `𝒪_X → ν_* 𝒪_C` -/

section ToPiFwd

variable {X : Scheme.{0}} {V : Type} [Finite V] {C : V → Scheme.{0}} (ν : ∀ v, C v ⟶ X)

/-- The component of `𝒪_X → ∏_v ν_{v*} 𝒪_{C_v}` at a point of `C_v`. -/
theorem counit_toPiFwd (v : V) (y : C v) (m : X.𝒪 (ν v y)) :
    (C v).𝒪.self.counit (ν v) y (toPiFwd ν (ν v y) m v) = (ν v).map𝒪 y m :=
  ((C v).𝒪.self.isPush_counit (ν v)).lift_apply (ν v).map𝒪.toMod y m

/-- On sections over `W`, `𝒪_X → ∏_v ν_{v*} 𝒪_{C_v}` is `s ↦ (ν_v^* s)_v`. -/
theorem counit_app_toPiFwd (W : X.Opens) (s : X.𝒪.Sec W) (v : V) :
    ((C v).𝒪.self.counit (ν v)).app W
        (ModSh.piSec (fun v => (C v).𝒪.self.fwd (ν v)) W ((toPiFwd ν).sec W s) v) =
      (C v).secEquiv _ ((ν v).app W ((X.secEquiv W).symm s)) := by
  rw [Scheme.Hom.secEquiv_app, RingEquiv.apply_symm_apply]
  ext y hy
  exact counit_toPiFwd ν v y _

/-- If `X` is reduced and the `ν_v` cover `X`, then `𝒪_X → ∏_v ν_{v*} 𝒪_{C_v}` is injective. -/
theorem injective_toPiFwd [IsReduced X] (hsurj : ∀ x, ∃ v y, ν v y = x) (x : X) :
    Function.Injective (toPiFwd ν x) := by
  refine (Sheets.Hom.injective_iff_sec (toPiFwd ν).toSheets).mpr (fun W s₁ s₂ e => ?_) x
  have h (v : V) : (ν v).app W ((X.secEquiv W).symm s₁ - (X.secEquiv W).symm s₂) = 0 := by
    have e' := congrArg (fun s => ((C v).𝒪.self.counit (ν v)).app W
      (ModSh.piSec (fun v => (C v).𝒪.self.fwd (ν v)) W s v)) e
    change ((C v).𝒪.self.counit (ν v)).app W
        (ModSh.piSec (fun v => (C v).𝒪.self.fwd (ν v)) W ((toPiFwd ν).sec W s₁) v) =
      ((C v).𝒪.self.counit (ν v)).app W
        (ModSh.piSec (fun v => (C v).𝒪.self.fwd (ν v)) W ((toPiFwd ν).sec W s₂) v) at e'
    rw [counit_app_toPiFwd, counit_app_toPiFwd] at e'
    rw [map_sub, ((C v).secEquiv _).injective e', sub_self]
  have := eq_zero_of_app_eq_zero ν hsurj _ h
  exact (X.secEquiv W).symm.injective (sub_eq_zero.mp this)

end ToPiFwd

/-! ### The map `ν_{true*} 𝒪 ⊕ ν_{false*} 𝒪 → j_* 𝒪_Z` -/

section DiffFwd

variable {X Z : Scheme.{0}} {C : Bool → Scheme.{0}} (ν : ∀ b, C b ⟶ X) (q : ∀ b, Z ⟶ C b)
  {j : Z ⟶ X} (hq : ∀ b, q b ≫ ν b = j)

/-- The map `𝒪_{C_b} → q_{b*} 𝒪_Z`. -/
def unitFwd (b : Bool) : (C b).𝒪.self.Hom (Z.𝒪.self.fwd (q b)) :=
  (Z.𝒪.self.isPush_counit (q b)).lift (q b).map𝒪.toMod

/-- The map `ν_{b*} 𝒪_{C_b} → j_* 𝒪_Z`. -/
def toFwd (b : Bool) : ((C b).𝒪.self.fwd (ν b)).Hom (Z.𝒪.self.fwd j) :=
  (Z.𝒪.self.fwdCongr (hq b)).toHom.comp
    ((Z.𝒪.self.fwdComp (q b) (ν b)).toHom.comp ((unitFwd q b).fwd (ν b)))

/-- The difference map `ν_{true*} 𝒪 ⊕ ν_{false*} 𝒪 → j_* 𝒪_Z`. -/
def diffFwd : (ModSh.pi fun b => (C b).𝒪.self.fwd (ν b)).Hom (Z.𝒪.self.fwd j) :=
  (toFwd ν q hq true).comp (ModSh.proj _ true) - (toFwd ν q hq false).comp (ModSh.proj _ false)

/-- `ν_{b*} 𝒪_{C_b} → j_* 𝒪_Z` at a point of `Z`. -/
theorem counit_toFwd (b : Bool) (s : ((C b).𝒪.self.fwd (ν b)).Raw) (z : Z) :
    Z.𝒪.self.counit j z (toFwd ν q hq b (j z) (s (j z))) =
      (q b).map𝒪 z ((C b).𝒪.self.counit (ν b) (q b z) (s (ν b (q b z)))) := by
  let t := ((Z.𝒪.self.fwdComp (q b) (ν b)).toHom.comp ((unitFwd q b).fwd (ν b))).rawMap s
  refine (Z.𝒪.self.counit_fwdCongr (hq b) t z).trans ?_
  change Z.𝒪.self.counit (q b ≫ ν b) z (Z.𝒪.self.fwdComp (q b) (ν b) (ν b (q b z))
      ((unitFwd q b).fwd (ν b) (ν b (q b z)) (s (ν b (q b z))))) = _
  rw [ModSh.counit_fwdComp, ModSh.Hom.counit_fwd]
  exact (Z.𝒪.self.isPush_counit (q b)).lift_apply _ z _

/-- `ν_{true*} 𝒪 ⊕ ν_{false*} 𝒪 → j_* 𝒪_Z` at a point of `Z`. -/
theorem counit_diffFwd (y : (ModSh.pi fun b => (C b).𝒪.self.fwd (ν b)).Raw) (z : Z) :
    Z.𝒪.self.counit j z (diffFwd ν q hq (j z) (y (j z))) =
      (q true).map𝒪 z ((C true).𝒪.self.counit (ν true) (q true z)
        (y (ν true (q true z)) true)) -
      (q false).map𝒪 z ((C false).𝒪.self.counit (ν false) (q false z)
        (y (ν false (q false z)) false)) := by
  change Z.𝒪.self.counit j z (toFwd ν q hq true (j z) (y (j z) true) -
    toFwd ν q hq false (j z) (y (j z) false)) = _
  have h1 := counit_toFwd ν q hq true (fun x => y x true) z
  have h2 := counit_toFwd ν q hq false (fun x => y x false) z
  beta_reduce at h1 h2
  rw [map_sub, h1, h2]

/-- The composite `𝒪_X → ν_{true*} 𝒪 ⊕ ν_{false*} 𝒪 → j_* 𝒪_Z` vanishes. -/
theorem diffFwd_toPiFwd [IsClosedImmersion j] (x : X) (m : X.𝒪 x) :
    diffFwd ν q hq x (toPiFwd ν x m) = 0 := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨z, rfl⟩ := hx
    apply ((Z.𝒪.self.isPush_counit j).bijective_of_isInducing
      j.isClosedEmbedding.isInducing z).injective
    classical
    let M : X.Raw := Function.update 0 (j z) m
    have h := counit_diffFwd ν q hq (fun x => toPiFwd ν x (M x)) z
    simp only [M, Function.update_self] at h
    rw [h, counit_toPiFwd, counit_toPiFwd, map_zero, sub_eq_zero]
    change (q true).rawMap ((ν true).rawMap M) z = (q false).rawMap ((ν false).rawMap M) z
    simp only [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, hq]
  · have := (Z.𝒪.self.isPush_counit j).subsingleton (y := x)
      (by rwa [j.isClosedEmbedding.isClosed_range.closure_eq])
    exact Subsingleton.elim _ _

/-- On an affine open `U`, a section of `ν_{true*} 𝒪 ⊕ ν_{false*} 𝒪` killed by the difference map
comes from `𝒪_X`. -/
theorem exists_toPiFwd_sec_eq [∀ b, IsClosedImmersion (ν b)]
    (sq : IsPullback (q true) (q false) (ν true) (ν false)) {U : X.Opens} (hU : IsAffineOpen U)
    (t : (ModSh.pi fun b => (C b).𝒪.self.fwd (ν b)).Sec U)
    (ht : (diffFwd ν q hq).sec U t = 0) : ∃ s, (toPiFwd ν).sec U s = t := by
  classical
  let D := fun b => (C b).𝒪.self.fwd (ν b)
  let a : ∀ b, Γ(C b, ν b ⁻¹ᵁ U) := fun b =>
    ((C b).secEquiv _).symm (((C b).𝒪.self.counit (ν b)).app U (ModSh.piSec D U t b))
  have ha (b : Bool) (y : C b) (hy : y ∈ ν b ⁻¹ᵁ U) :
      (C b).germOs _ y hy (a b) = (C b).𝒪.self.counit (ν b) y (t (ν b y) ⟨hy⟩ b) :=
    (C b).germOs_secEquiv_symm _ y hy
  let W : Z.Opens := q true ⁻¹ᵁ (ν true ⁻¹ᵁ U) ⊓ q false ⁻¹ᵁ (ν false ⁻¹ᵁ U)
  have hW (b : Bool) : W ≤ q b ⁻¹ᵁ (ν b ⁻¹ᵁ U) := by
    cases b
    exacts [inf_le_right, inf_le_left]
  have key : (q true).appLE _ W (hW true) (a true) = (q false).appLE _ W (hW false) (a false) := by
    refine Z.germOs_ext fun z hz => ?_
    have hb (b : Bool) : q b z ∈ ν b ⁻¹ᵁ U := hW b hz
    have hjz : j z ∈ U := by
      rw [← hq true]
      exact hb true
    have h0 := congrArg (fun s => Z.𝒪.self.counit j z (s (j z) ⟨hjz⟩)) ht
    have h1 := counit_diffFwd ν q hq t.extend z
    simp only [t.extend_of_mem hjz, t.extend_of_mem (hb true), t.extend_of_mem (hb false)] at h1
    change Z.𝒪.self.counit j z (diffFwd ν q hq (j z) (t (j z) ⟨hjz⟩)) = _ at h0
    rw [h1, ← ha, ← ha] at h0
    have h2 (b : Bool) : (q b).map𝒪 z ((C b).germOs _ (q b z) (hb b) (a b)) =
        Z.germOs W z hz ((q b).appLE _ W (hW b) (a b)) := by
      change (q b).mapOs z _ = _
      rw [Scheme.Hom.mapOs_germOs, Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.germOs_res]
    rw [h2, h2] at h0
    exact sub_eq_zero.mp (h0.trans (map_zero _))
  have hUX (b : Bool) : IsAffineOpen (ν b ⁻¹ᵁ U) := hU.preimage (ν b)
  have : IsAffine U := hU
  have : IsAffine (ν true ⁻¹ᵁ U) := hUX true
  have : IsAffine (ν false ⁻¹ᵁ U) := hUX false
  have hpb := Scheme.Hom.isPullback_resLE sq (US := U) (UT := ν false ⁻¹ᵁ U)
    (UX := ν true ⁻¹ᵁ U) le_rfl le_rfl (UY := W) rfl
  have hpo := (isPushout_appTop_of_isPullback hpb).of_iso U.topIso (ν true ⁻¹ᵁ U).topIso
    (ν false ⁻¹ᵁ U).topIso W.topIso (resLE_appTop_comp_topIso_hom _ _ _ _)
    (resLE_appTop_comp_topIso_hom _ _ _ _) (resLE_appTop_comp_topIso_hom _ _ _ _)
    (resLE_appTop_comp_topIso_hom _ _ _ _)
  have hsurj (b : Bool) : Function.Surjective ((ν b).appLE U (ν b ⁻¹ᵁ U) le_rfl) := by
    rw [← Scheme.Hom.app_eq_appLE]
    exact (ν b).app_surjective U hU
  obtain ⟨s₀, hs₁, hs₂⟩ := exists_eq_of_isPushout hpo (hsurj true) (hsurj false) key
  have hs (b : Bool) : (ν b).app U s₀ = a b := by
    rw [Scheme.Hom.app_eq_appLE]
    cases b
    exacts [hs₂, hs₁]
  refine ⟨X.secEquiv U s₀, (ModSh.piSec D U).injective (funext fun b => ?_)⟩
  apply (((C b).𝒪.self.isPush_counit (ν b)).bijective_app U).injective
  rw [counit_app_toPiFwd, RingEquiv.symm_apply_apply, hs b]
  exact RingEquiv.apply_symm_apply _ _

/-- The sequence `0 → 𝒪_X → ν_{true*} 𝒪 ⊕ ν_{false*} 𝒪 → j_* 𝒪_Z → 0` for a reduced scheme
`X` covered by two closed subschemes with intersection `Z`. -/
theorem shortExact_toPiFwd_diffFwd [IsReduced X] [∀ b, IsClosedImmersion (ν b)]
    (hcov : ∀ x, ∃ b y, ν b y = x) (sq : IsPullback (q true) (q false) (ν true) (ν false)) :
    ModSh.ShortExact (toPiFwd ν) (diffFwd ν q hq) := by
  have hqi (b : Bool) : IsClosedImmersion (q b) := by
    cases b
    · exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq
        (inferInstance : IsClosedImmersion (ν true))
    · exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip
        (inferInstance : IsClosedImmersion (ν false))
  have : IsClosedImmersion j := by
    rw [← hq true]
    infer_instance
  have hpush := Z.𝒪.self.isPush_counit j
  have hbij := hpush.bijective_of_isInducing j.isClosedEmbedding.isInducing
  refine ⟨injective_toPiFwd ν hcov, fun x => ?_, fun x => ?_⟩
  · obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ x)
    have hL : X.𝒪.self.QC := (RingSh.vb_self _).qc
    have hM : (ModSh.pi fun b => (C b).𝒪.self.fwd (ν b)).QC :=
      ModSh.QC.pi fun b => (RingSh.vb_self _).qc.fwd (ν b)
    have hN : (Z.𝒪.self.fwd j).QC := (RingSh.vb_self _).qc.fwd j
    refine (ModSh.exact_sec_iff hU (toPiFwd ν) (diffFwd ν q hq) hL hM hN).mp
      (fun t => ⟨fun ht => exists_toPiFwd_sec_eq ν q hq sq hU t ht, ?_⟩) x hxU
    rintro ⟨s, rfl⟩
    ext p hp
    exact diffFwd_toPiFwd ν q hq p _
  · by_cases hx : x ∈ Set.range j
    · obtain ⟨z, rfl⟩ := hx
      intro n
      obtain ⟨a, ha⟩ := (q true).stalkMap_surjective z (Z.𝒪.self.counit j z n)
      obtain ⟨s₀, hs₀⟩ := (((C true).𝒪.self.isPush_counit (ν true)).bijective_of_isInducing
        (ν true).isClosedEmbedding.isInducing (q true z)).surjective a
      classical
      let s' : ((C true).𝒪.self.fwd (ν true)).Raw :=
        Function.update (0 : ((C true).𝒪.self.fwd (ν true)).Raw) (ν true (q true z)) s₀
      let y : (ModSh.pi fun b => (C b).𝒪.self.fwd (ν b)).Raw := fun p =>
        Pi.single (M := fun b => (C b).𝒪.self.fwd (ν b) p) true (s' p)
      refine ⟨y (j z), (hbij z).injective ?_⟩
      rw [counit_diffFwd ν q hq y z]
      simp only [y, s', Pi.single_eq_same, Function.update_self,
        Pi.single_eq_of_ne (show false ≠ true by decide), map_zero, sub_zero, hs₀]
      exact ha
    · have := hpush.subsingleton (y := x) (by rwa [j.isClosedEmbedding.isClosed_range.closure_eq])
      exact fun n => ⟨0, Subsingleton.elim _ _⟩

end DiffFwd

/-! ### Cohomology -/

section Cohomology

variable {k : Type} [Field k]

/-- A scheme finite over a field has `h¹(𝒪) = 0`. -/
theorem h_one_eq_zero_of_isFinite {Z : Scheme.{0}} (g : Z ⟶ Sp k) [IsFinite g] :
    Z.𝒪.self.h g 1 = 0 := by
  have h := ModSh.h_fwd (p := g) (𝟙 (Sp k)) (RingSh.vb_self Z.𝒪).qc 1
  rw [Category.comp_id] at h
  rw [← h]
  have : Subsingleton (Sp k) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact ModSh.h_vanish (𝟙 (Sp k)) _ (d := 0) Order.krullDim_nonpos_of_subsingleton
    (by norm_num)

/-- `h⁰(𝒪_Z)` is the dimension of `Γ(Z, 𝒪_Z)`. -/
theorem finrank_eq_h_zero {Z : Scheme.{0}} (g : Z ⟶ Sp k) :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
    Module.finrank k Γ(Z, ⊤) = Z.𝒪.self.h g 0 := by
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  let := Module.compHom Z.𝒪.self.Sections g.spSections
  rw [← ModSh.finrank_sections g]
  refine LinearEquiv.finrank_eq
    { Z.sectionsEquiv.toAddEquiv with
      map_smul' := fun c x => ?_ }
  change Z.sectionsEquiv (c • x) = g.spSections c * Z.sectionsEquiv x
  rw [Algebra.smul_def, map_mul, g.spSections_eq]
  rfl

/-- **Cohomology of a union.** Let `X` be a reduced connected proper scheme over an algebraically
closed field which is the union of two reduced connected closed subschemes `C₁`, `C₂` whose
intersection `Z` is finite over the field. Then
`h¹(𝒪_{C₁}) + h¹(𝒪_{C₂}) + h⁰(𝒪_Z) = h¹(𝒪_X) + 1`. -/
theorem h_one_add_h_one_add_h_zero [IsAlgClosed k] {X C₁ C₂ Z : Scheme.{0}} (f : X ⟶ Sp k)
    [IsProper f] [IsReduced X] [ConnectedSpace X] [IsReduced C₁] [ConnectedSpace C₁]
    [IsReduced C₂] [ConnectedSpace C₂] (ν₁ : C₁ ⟶ X) (ν₂ : C₂ ⟶ X) [IsClosedImmersion ν₁]
    [IsClosedImmersion ν₂] (hs : Set.range ν₁.base ∪ Set.range ν₂.base = Set.univ)
    (q₁ : Z ⟶ C₁) (q₂ : Z ⟶ C₂) (sq : IsPullback q₁ q₂ ν₁ ν₂) [IsFinite (q₁ ≫ ν₁ ≫ f)] :
    C₁.𝒪.self.h (ν₁ ≫ f) 1 + C₂.𝒪.self.h (ν₂ ≫ f) 1 + Z.𝒪.self.h (q₁ ≫ ν₁ ≫ f) 0 =
      X.𝒪.self.h f 1 + 1 := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsClosedImmersion q₁ :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip ‹IsClosedImmersion ν₂›
  let C : Bool → Scheme.{0} := fun b => cond b C₁ C₂
  let ν : ∀ b, C b ⟶ X := fun b => Bool.rec (motive := fun b => C b ⟶ X) ν₂ ν₁ b
  let q : ∀ b, Z ⟶ C b := fun b => Bool.rec (motive := fun b => Z ⟶ C b) q₂ q₁ b
  have hq (b : Bool) : q b ≫ ν b = q₁ ≫ ν₁ := by
    cases b
    exacts [sq.w.symm, rfl]
  have : ∀ b, IsClosedImmersion (ν b) := fun b => by
    cases b
    exacts [‹IsClosedImmersion ν₂›, ‹IsClosedImmersion ν₁›]
  have hcov (x : X) : ∃ b y, ν b y = x := by
    rcases (hs.ge (Set.mem_univ x) : x ∈ Set.range ν₁.base ∪ Set.range ν₂.base) with
      ⟨y, hy⟩ | ⟨y, hy⟩
    exacts [⟨true, y, hy⟩, ⟨false, y, hy⟩]
  have hfp (b : Bool) : ((C b).𝒪.self.fwd (ν b)).FP := (RingSh.vb_self _).fp.fwd (ν b)
  obtain ⟨a, b, c, g⟩ := (shortExact_toPiFwd_diffFwd ν q hq hcov sq).h_split f
    (RingSh.vb_self _).fp ((RingSh.vb_self _).fp.fwd (q₁ ≫ ν₁))
  have hD (i : ℤ) : (ModSh.pi fun b => (C b).𝒪.self.fwd (ν b)).h f i =
      C₁.𝒪.self.h (ν₁ ≫ f) i + C₂.𝒪.self.h (ν₂ ≫ f) i := by
    rw [ModSh.h_pi f hfp i, Fintype.sum_bool, ModSh.h_fwd f (RingSh.vb_self _).qc i,
      ModSh.h_fwd f (RingSh.vb_self _).qc i]
    rfl
  have hZ (i : ℤ) : (Z.𝒪.self.fwd (q₁ ≫ ν₁)).h f i = Z.𝒪.self.h (q₁ ≫ ν₁ ≫ f) i := by
    rw [ModSh.h_fwd f (RingSh.vb_self _).qc i, Category.assoc]
  have hX0 : X.𝒪.self.h f 0 = 1 :=
    ModSh.h_self_of_spSections f (Standard.spSections_bijective_of_isProper f)
  have hC₁ : C₁.𝒪.self.h (ν₁ ≫ f) 0 = 1 :=
    ModSh.h_self_of_spSections _ (Standard.spSections_bijective_of_isProper _)
  have hC₂ : C₂.𝒪.self.h (ν₂ ≫ f) 0 = 1 :=
    ModSh.h_self_of_spSections _ (Standard.spSections_bijective_of_isProper _)
  have hZ1 := h_one_eq_zero_of_isFinite (q₁ ≫ ν₁ ≫ f)
  have gm := g (-1)
  have g0 := g 0
  have g1 := g 1
  rw [hD, hZ] at gm g0 g1
  rw [ModSh.h_neg f _ (by norm_num), ModSh.h_neg _ _ (by norm_num),
    ModSh.h_neg _ _ (by norm_num), ModSh.h_neg _ _ (by norm_num)] at gm
  norm_num at gm g0 g1
  omega

/-- Let `X` be a reduced scheme of dimension one, proper over a field, and `ν : C → X` a finite
surjective morphism that is an open immersion over a dense open subset of `X`. If `𝒪_X` and `𝒪_C`
have the same `h⁰` and the same `h¹`, then `ν` is an isomorphism. -/
theorem isIso_of_h_eq {X C : Scheme.{0}} (f : X ⟶ Sp k) [IsProper f] [IsReduced X]
    (hd : topologicalKrullDim X = 1) (ν : C ⟶ X) [IsFinite ν] (hsurj : Function.Surjective ν.base)
    {U : X.Opens} (hU : Dense (U : Set X)) [IsOpenImmersion (ν ∣_ U)]
    (h0 : X.𝒪.self.h f 0 = C.𝒪.self.h (ν ≫ f) 0) (h1 : X.𝒪.self.h f 1 = C.𝒪.self.h (ν ≫ f) 1) :
    IsIso ν := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : AlgebraicGeometry.IsNoetherian X := f.noetherian_dom
  let u := toPiFwd (C := fun _ : Unit => C) fun _ => ν
  have hO : X.𝒪.self.FP := (RingSh.vb_self _).fp
  have hM : (ModSh.pi fun _ : Unit => C.𝒪.self.fwd ν).FP :=
    ModSh.FP.pi fun _ => (RingSh.vb_self _).fp.fwd ν
  have hQ : u.range.quotient.FP := ModSh.FP.coker u hO.qc hM
  have hse : ModSh.ShortExact u u.range.mkQ :=
    ⟨injective_toPiFwd (C := fun _ : Unit => C) (fun _ => ν) fun x => ⟨(), hsurj x⟩,
      fun x => LinearMap.exact_iff.mpr (Submodule.ker_mkQ _), u.range.mkQ_surjective⟩
  have hbij (x : X) (hxU : x ∈ U) : Function.Bijective (u x) := by
    obtain ⟨y, rfl⟩ := hsurj x
    let W := U.ι ''ᵁ (ν ∣_ U).opensRange
    have memW : ∀ z ∈ W, ∃ b : ν ⁻¹ᵁ U, ν b.1 = z := by
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b, (morphismRestrict_base_coe _ _ b).symm⟩
    refine bijective_toPiFwd (C := fun _ : Unit => C) (fun _ => ν) (v := ()) (W := W)
      ⟨(ν ∣_ U) ⟨y, hxU⟩, ⟨⟨y, hxU⟩, rfl⟩, morphismRestrict_base_coe _ _ _⟩
      (fun _ _ _ => rfl) fun W' hW' => isIso_app_of_le ν (U := U) ?_ ?_
    · intro z hz
      obtain ⟨b, rfl⟩ := memW z (hW' hz)
      exact b.2
    · intro z hz
      obtain ⟨b, hb⟩ := memW z (hW' hz)
      exact ⟨b.1, hb⟩
  have hQd : u.range.quotient.DimLT 1 := fun x hx => by
    have hxU := mem_of_one_le_height hd hU (by exact_mod_cast hx)
    refine subsingleton_of_forall_eq 0 fun m => ?_
    obtain ⟨m, rfl⟩ := u.range.mkQ_surjective _ m
    exact (Submodule.Quotient.mk_eq_zero (u.range _)).mpr ((hbij x hxU).2 m)
  obtain ⟨a, b, c, g⟩ := hse.h_split f hO hQ
  have hQ1 (i : ℤ) (hi : 1 ≤ i) : u.range.quotient.h f i = 0 :=
    ModSh.h_eq_zero f (ModSh.H_vanish_of_support _ 1 hQd (by exact_mod_cast hi))
  have hMh (i : ℤ) : (ModSh.pi fun _ : Unit => C.𝒪.self.fwd ν).h f i = C.𝒪.self.h (ν ≫ f) i := by
    rw [ModSh.h_pi f (fun _ => (RingSh.vb_self _).fp.fwd ν) i, Fintype.sum_unique,
      ModSh.h_fwd f (RingSh.vb_self _).qc i]
  have gm := g (-1)
  have g0 := g 0
  have g1 := g 1
  rw [hMh] at gm g0 g1
  rw [ModSh.h_neg f _ (by norm_num), ModSh.h_neg _ _ (by norm_num),
    ModSh.h_neg _ _ (by norm_num)] at gm
  rw [hQ1 1 le_rfl] at g1
  norm_num at gm g0 g1
  have hQ0 : u.range.quotient.h f 0 = 0 := by omega
  have he : u.range.quotient.euler f = 0 := by
    rw [ModSh.euler_eq_sum_of_vanish f 1 fun i hi => hQ1 i (by exact_mod_cast hi)]
    simp [hQ0]
  have hu (x : X) : Function.Surjective (u x) := by
    have : Subsingleton (u.range.quotient x) := by
      by_contra hne
      have hl : u.range.quotient.length x ≠ 0 := fun h =>
        hne ((ModSh.length_zero_iff _ _).mp h)
      exact (ModSh.DimLT.euler_pos f hQd hQ hl).ne' he
    intro m
    exact (Submodule.Quotient.mk_eq_zero (u.range x)).mp (Subsingleton.elim _ _)
  have happ (V : X.Opens) (hV : IsAffineOpen V) : Function.Surjective (ν.app V) := by
    intro a
    have hs := (ModSh.Hom.scheme_surjective_sec_iff u hO.qc hM.qc hV).mpr fun x _ => hu x
    obtain ⟨t, ht⟩ := ((C.𝒪.self.isPush_counit ν).bijective_app V).2 (C.secEquiv _ a)
    obtain ⟨s, hs'⟩ := hs ((ModSh.piSec (fun _ : Unit => C.𝒪.self.fwd ν) V).symm fun _ => t)
    refine ⟨(X.secEquiv V).symm s, (C.secEquiv _).injective ?_⟩
    have := counit_app_toPiFwd (C := fun _ : Unit => C) (fun _ => ν) V s ()
    rw [hs', LinearEquiv.apply_symm_apply] at this
    exact this.symm.trans ht
  have : IsClosedImmersion ν := isClosedImmersion_iff_isAffineHom.mpr ⟨inferInstance, happ⟩
  have : Surjective ν := ⟨hsurj⟩
  exact isIso_of_isClosedImmersion_of_surjective ν

end Cohomology

end SectionConjecture.Standard.ReducedCurveExact
