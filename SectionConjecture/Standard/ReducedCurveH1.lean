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
# `h¹` of the structure sheaf of a curve and of its normalization

test
-/

noncomputable section

namespace SectionConjecture.Standard.ReducedCurveH1

open AlgebraicGeometry CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence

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

variable {X : Scheme.{0}} {V : Type} [Finite V] {C : V → Scheme.{0}} (ν : ∀ v, C v ⟶ X)

/-- The map `𝒪_X → ∏_v ν_{v*} 𝒪_{C_v}`. -/
def toPiFwd : X.𝒪.self.Hom (ModSh.pi fun v => (C v).𝒪.self.fwd (ν v)) :=
  ModSh.Hom.pi fun v => ((C v).𝒪.self.isPush_counit (ν v)).lift (ν v).map𝒪.toMod

theorem bijective_toPiFwd {x : X} {v : V} {W : X.Opens} (hx : x ∈ W)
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

end SectionConjecture.Standard.ReducedCurveH1
