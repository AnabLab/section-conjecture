import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Push
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineTensor
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DimensionInvariant
import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-!
# `h¹(𝒪)` of a curve and of the normalizations of its components

Let `X` be a scheme proper over a field `k` with `dim X = 1`, and `ν_v : C_v → X` finitely many
finite morphisms that cover `X` and that over a dense open `U ⊆ X` are open immersions with
pairwise disjoint images. Then `Σ_v h¹(𝒪_{C_v}) ≤ h¹(𝒪_X)` (`sum_h1_le`), as in The Stacks
Project, Tag 0CE3.

The proof avoids the injectivity of `u : 𝒪_X → ∏_v ν_{v*} 𝒪_{C_v}` (`toPiFwd`). With `I` its
image, `K` its kernel and `Q` its cokernel, the long exact sequences give
`h¹(∏) ≤ h¹(I) + h¹(Q)` and `h¹(I) ≤ h¹(𝒪_X) + h²(K)`. Here `h²(K) = 0` as `dim X = 1`, and
`h¹(Q) = 0` as `Q` vanishes at the points of height `≥ 1`: these lie in `U`
(`mem_of_one_le_height`), where `u` is bijective on stalks (`bijective_toPiFwd`). Finally
`h¹(ν_{v*} 𝒪_{C_v}) = h¹(𝒪_{C_v})` as `ν_v` is affine, and `h¹` of a product is the sum.
-/

noncomputable section

namespace SectionConjecture.Standard.ReducedCurveH1

open AlgebraicGeometry CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence

/-- In a noetherian scheme of dimension `1`, a dense open contains every point of height `≥ 1`,
that is every point that is not closed. -/
theorem mem_of_one_le_height {X : Scheme.{0}} [NoetherianSpace X]
    (hd : topologicalKrullDim X = 1) {U : X.Opens} (hU : Dense (U : Set X)) {x : X}
    (hx : 1 ≤ Order.height x) : x ∈ U := by
  by_contra hxU
  obtain ⟨Z, hZ, hxZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (isIrreducible_singleton (x := x)).closure
  have hg := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  obtain ⟨W, hWo, hWne, hWZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
  obtain ⟨z, hzW, hzU⟩ := hU.inter_open_nonempty W hWo hWne
  have hηU : hZ.1.genericPoint ∈ U := (hg.specializes (hWZ hzW)).mem_open U.isOpen hzU
  have hxη : x < hZ.1.genericPoint :=
    lt_of_le_not_ge (hg.specializes (hxZ (subset_closure rfl)))
      fun h => hxU (h.mem_open U.isOpen hηU)
  have h2 := Order.height_add_one_le hxη
  have h3 := Scheme.height_le_dim hZ.1.genericPoint
  rw [hd] at h3
  have h4 : Order.height hZ.1.genericPoint ≤ 1 := by exact_mod_cast h3
  have h5 : (1 : ℕ∞) + 1 ≤ 1 := (by gcongr : (1 : ℕ∞) + 1 ≤ _ + 1).trans (h2.trans h4)
  exact absurd h5 (by decide)

/-- If `f ∣_ U` is an open immersion, then `f.app V` is an isomorphism for every open `V ⊆ U`
contained in the image of `f`. -/
theorem isIso_app_of_le {X Y : Scheme.{0}} (f : Y ⟶ X) {U : X.Opens}
    [IsOpenImmersion (f ∣_ U)] {V : X.Opens} (hVU : V ≤ U) (hV : ∀ x ∈ V, ∃ y, f y = x) :
    IsIso (f.app V) := by
  obtain ⟨V, rfl⟩ : ∃ V' : U.toScheme.Opens, U.ι ''ᵁ V' = V :=
    ⟨U.ι ⁻¹ᵁ V, by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr hVU⟩
  have : IsIso ((f ∣_ U).app V) := by
    refine (f ∣_ U).isIso_app V fun z hz => ?_
    obtain ⟨y, hy⟩ := hV _ ⟨z, hz, rfl⟩
    have hyU : y ∈ f ⁻¹ᵁ U := by
      change f y ∈ U
      rw [hy]
      exact z.2
    exact ⟨⟨y, hyU⟩, Subtype.ext ((morphismRestrict_base_coe f U _).trans hy)⟩
  rw [morphismRestrict_app, eqToHom_op, eqToHom_map] at this
  have hi {A B : CommRingCat} (h : A = B) : IsIso (eqToHom h) := by
    subst h
    rw [eqToHom_refl]
    infer_instance
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (hi _) this

/-- A map into a product is bijective if one component is bijective and all other factors are
subsingletons. -/
theorem bijective_pi_of_subsingleton {A : Type*} {ι : Type*} {B : ι → Type*}
    (F : A → ∀ i, B i) (v : ι) (hv : Function.Bijective fun a => F a v)
    (hw : ∀ w, w ≠ v → Subsingleton (B w)) : Function.Bijective F := by
  classical
  refine ⟨fun a b h => hv.1 (congrFun h v), fun g => ?_⟩
  obtain ⟨a, ha⟩ := hv.2 (g v)
  refine ⟨a, funext fun w => ?_⟩
  by_cases e : w = v
  · subst e
    exact ha
  · exact (hw w e).elim _ _

open ModSh in
/-- `h^i` of the free module of rank one is `h^i` of the structure sheaf. -/
theorem h_free_unit {k : Type} [Field k] {Y : Scheme.{0}} (π : Y ⟶ Sp k) [IsProper π] (i : ℤ) :
    (RingSh.free Y.𝒪 Unit).h π i = Y.𝒪.self.h π i := by
  rw [(freePi Y Unit).h_eq π i, h_pi π (fun _ => Y.𝒪.vbOfRank_self.fp) i, Fintype.sum_unique]

variable {X : Scheme.{0}} {V : Type} {C : V → Scheme.{0}} (ν : ∀ v, C v ⟶ X)

/-- The map `𝒪_X → ∏_v ν_{v*} 𝒪_{C_v}`. -/
def toPiFwd [Finite V] : X.𝒪.self.Hom (ModSh.pi fun v => (C v).𝒪.self.fwd (ν v)) :=
  ModSh.Hom.pi fun v => ((C v).𝒪.self.isPush_counit (ν v)).lift (ν v).map𝒪.toMod

/-- `𝒪_X → ∏_v ν_{v*} 𝒪_{C_v}` is bijective at `x` if `x` has an open neighbourhood `W` that meets
the image of `ν_w` only for `w = v`, and over whose opens `ν_v` induces isomorphisms on
sections. -/
theorem bijective_toPiFwd [Finite V] {x : X} {v : V} {W : X.Opens} (hx : x ∈ W)
    (hW : ∀ w y, ν w y ∈ W → w = v) (hiso : ∀ W' ≤ W, IsIso ((ν v).app W')) :
    Function.Bijective (toPiFwd ν x) := by
  refine Sheets.Hom.bijective_of_basis (toPiFwd ν).toSheets x
    fun U' hxU' => ⟨U' ⊓ W, inf_le_left, ⟨hxU', hx⟩, ?_⟩
  set W' := U' ⊓ W
  let e := ModSh.piSec (fun v => (C v).𝒪.self.fwd (ν v)) W'
  refine (e.toEquiv.comp_bijective (fun s => (toPiFwd ν).toSheets.comp s)).mp ?_
  refine bijective_pi_of_subsingleton _ v ?_ fun w hw => ?_
  · have hc := ((C v).𝒪.self.isPush_counit (ν v)).bijective_app W'
    refine (hc.of_comp_iff' _).mp ?_
    have := hiso W' inf_le_right
    have h1 : (((C v).𝒪.self.counit (ν v)).app W' ∘ fun a =>
        (e.toEquiv ∘ fun s => (toPiFwd ν).toSheets.comp s) a v) =
        fun s => (C v).secEquiv _ ((ν v).app W' ((X.secEquiv W').symm s)) := by
      funext s
      rw [Scheme.Hom.secEquiv_app, RingEquiv.apply_symm_apply]
      ext y hy
      exact ((C v).𝒪.self.isPush_counit (ν v)).lift_apply _ y _
    rw [h1]
    exact ((C v).secEquiv _).bijective.comp
      ((ConcreteCategory.bijective_of_isIso _).comp (X.secEquiv W').symm.bijective)
  · have hc := ((C w).𝒪.self.isPush_counit (ν w)).bijective_app W'
    refine ⟨fun a b => hc.1 ?_⟩
    ext y hy
    exact absurd (hW w y hy.down.2) hw

open ModSh in
/-- Let `X` be proper over a field `k` of dimension `1`, and `ν_v : C_v → X` (over `k`) finitely
many finite morphisms that cover `X` and that over a dense open `U` are open immersions with
pairwise disjoint images. Then `Σ_v h¹(𝒪_{C_v}) ≤ h¹(𝒪_X)`. This is the argument of The Stacks
Project, Tag 0CE3. -/
theorem sum_h1_le {k : Type} [Field k] [Fintype V] (π : X ⟶ Sp k) [IsProper π]
    (πC : ∀ v, C v ⟶ Sp k) (hν : ∀ v, ν v ≫ π = πC v) [∀ v, IsFinite (ν v)]
    (hd : topologicalKrullDim X = 1) (U : X.Opens) (hU : Dense (U : Set X))
    (hoi : ∀ v, IsOpenImmersion (ν v ∣_ U))
    (hdisj : ∀ v w y z, ν v y = ν w z → ν v y ∈ U → v = w)
    (hsurj : ∀ x, ∃ v y, ν v y = x) :
    ∑ v, (C v).𝒪.self.h (πC v) 1 ≤ X.𝒪.self.h π 1 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : AlgebraicGeometry.IsNoetherian X := π.noetherian_dom
  have hdim : Order.krullDim X ≤ (1 : ℕ) := by
    rw [← Scheme.topologicalKrullDim_eq, hd]
    rfl
  let u := toPiFwd ν
  have hO : X.𝒪.self.FP := X.𝒪.vbOfRank_self.fp
  have hN : (ModSh.pi fun v => (C v).𝒪.self.fwd (ν v)).FP :=
    FP.pi fun v => (C v).𝒪.vbOfRank_self.fp.fwd (ν v)
  have hI : u.range.mod.FP := FP.range u hO hN.qc
  have hQ : u.range.quotient.FP := FP.coker u hO.qc hN
  let u' := u.codRestrict u.range (fun p x => ⟨x, rfl⟩)
  have hs1 : ShortExact u'.ker.subtype u' :=
    Hom.shortExact_ker u' fun p ⟨_, x, rfl⟩ => ⟨x, rfl⟩
  have hK : u'.ker.mod.FP := FP.ker u' hO hI.qc
  have step1 := u.range.shortExact.h_le π hI hQ 1
  have step2 := hs1.h_right_le π hK hI 1
  have hK2 : u'.ker.mod.h π (1 + 1) = 0 := h_vanish π _ hdim (by norm_num)
  have hQ0 : u.range.quotient.h π 1 = 0 := by
    refine h_eq_zero π (H_vanish_of_support _ 1 (fun x hx => ?_) le_rfl)
    have hxU := mem_of_one_le_height hd hU hx
    obtain ⟨v, y, rfl⟩ := hsurj x
    have hb : Function.Bijective (u (ν v y)) := by
      have := hoi v
      let W := U.ι ''ᵁ (ν v ∣_ U).opensRange
      have memW : ∀ z ∈ W, ∃ b : ν v ⁻¹ᵁ U, ν v b.1 = z := by
        rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
        exact ⟨b, (morphismRestrict_base_coe _ _ b).symm⟩
      refine bijective_toPiFwd ν (W := W)
        ⟨(ν v ∣_ U) ⟨y, hxU⟩, ⟨⟨y, hxU⟩, rfl⟩, morphismRestrict_base_coe _ _ _⟩
        (fun w z hz => ?_) fun W' hW' => isIso_app_of_le (ν v) (U := U) ?_ ?_
      · obtain ⟨b, hb⟩ := memW _ hz
        exact (hdisj v w b.1 z hb b.2).symm
      · intro z hz
        obtain ⟨b, rfl⟩ := memW z (hW' hz)
        exact b.2
      · intro z hz
        obtain ⟨b, hb⟩ := memW z (hW' hz)
        exact ⟨b.1, hb⟩
    refine subsingleton_of_forall_eq 0 fun m => ?_
    obtain ⟨m, rfl⟩ := u.range.mkQ_surjective _ m
    exact (Submodule.Quotient.mk_eq_zero (u.range _)).mpr (hb.2 m)
  have hsum : (ModSh.pi fun v => (C v).𝒪.self.fwd (ν v)).h π 1 =
      ∑ v, (C v).𝒪.self.h (πC v) 1 := by
    rw [h_pi π (fun v => (C v).𝒪.vbOfRank_self.fp.fwd (ν v)) 1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [h_fwd π (C v).𝒪.vbOfRank_self.fp.qc 1, hν v]
  omega

end SectionConjecture.Standard.ReducedCurveH1
