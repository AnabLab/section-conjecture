import SectionConjecture.Standard.CocycleRepresentatives
import SectionConjecture.Standard.HochschildSerreEdgeRational.Conjugation
import SectionConjecture.Standard.TateModuleH1
import TauCeti.Topology.Algebra.Group.Generation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# `H¹` of a kernel acting trivially, as a representation of the quotient

Let `1 → V → U → Q → 1` be an extension of topological groups, with `U` compact and `Q`
Hausdorff, and let `M` be a finite dimensional continuous representation of `U` on which `V` acts
trivially. Then the continuous one-cocycles of `V` with values in `M` are the continuous
homomorphisms `V → M`, and they map isomorphically onto `H¹(V, M)`
(`cocycleClass_injective_of_trivial`). The conjugation action of `U` (`conjAction`) is
`c ↦ u • (c ∘ α_u)` on them; inner automorphisms act trivially (`contZ1_apply_conj`), so it
factors through `Q`. When `V` is topologically finitely generated this makes `H¹(V, M)` a finite
dimensional continuous representation of `Q` (`exists_topRep_H1_of_trivial`).
-/

namespace SectionConjecture.Standard

open CategoryTheory

noncomputable section

section Trivial

variable {R G : Type*} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  {X : TopRep R G}

/-- A continuous one-cocycle for a trivial action is a continuous additive map. -/
theorem mem_contZ1_iff_of_trivial (htriv : ∀ g (x : X), X.ρ g x = x) {c : G → X} :
    c ∈ contZ1 X ↔ Continuous c ∧ ∀ g h, c (g * h) = c g + c h := by
  simp only [mem_contZ1_iff, htriv]

/-- A continuous one-cocycle for a trivial action is invariant under conjugation. -/
theorem contZ1_apply_conj (htriv : ∀ g (x : X), X.ρ g x = x) (c : contZ1 X) (v w : G) :
    (c : G → X) (w⁻¹ * v * w) = (c : G → X) v := by
  have hc := ((mem_contZ1_iff_of_trivial htriv).mp c.2).2
  have h1 : (c : G → X) 1 = 0 := by
    have h := hc 1 1
    simp only [mul_one, left_eq_add] at h
    exact h
  have hinv : (c : G → X) w⁻¹ = -(c : G → X) w := by
    have h := hc w⁻¹ w
    rw [inv_mul_cancel, h1] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  rw [hc, hc, hinv]
  abel

variable [IsTopologicalGroup G] (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2)

/-- For a trivial action, the class map of continuous one-cocycles is injective: the only
coboundary is `0`. -/
theorem cocycleClass_injective_of_trivial (htriv : ∀ g (x : X), X.ρ g x = x) :
    Function.Injective (cocycleClass hX) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_
  obtain ⟨t, ht⟩ := coboundary_of_cocycleClass_eq_zero hX c hc
  exact Subtype.ext (funext fun g ↦ by rw [ht, htriv, sub_self]; rfl)

/-- For a topologically finitely generated group acting trivially on a finite dimensional
Hausdorff module, the continuous one-cocycles form a finite dimensional space: a continuous
homomorphism is determined by its values on topological generators. -/
theorem finiteDimensional_contZ1_of_trivial {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    {Y : TopRep 𝕜 G} [FiniteDimensional 𝕜 Y.V] [T2Space Y.V]
    (htriv : ∀ g (x : Y), Y.ρ g x = x) (hG : TauCeti.IsTopologicallyFinitelyGenerated G) :
    FiniteDimensional 𝕜 (contZ1 Y) := by
  obtain ⟨s, hs⟩ := hG
  let f : contZ1 Y →ₗ[𝕜] (s → Y.V) :=
    { toFun := fun c i ↦ (c : G → Y.V) i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.of_injective f ((injective_iff_map_eq_zero f).mpr fun c hc ↦ ?_)
  have hc' := (mem_contZ1_iff_of_trivial htriv).mp c.2
  have : T2Space (Multiplicative Y.V) := ‹T2Space Y.V›
  let φ : G →* Multiplicative Y.V :=
    { toFun := fun g ↦ Multiplicative.ofAdd ((c : G → Y.V) g)
      map_one' := by
        have h := hc'.2 1 1
        simp only [mul_one, left_eq_add] at h
        rw [h]; rfl
      map_mul' := fun g h ↦ by rw [hc'.2 g h]; rfl }
  have hφ : φ = 1 := MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top hs
    (continuous_ofAdd.comp hc'.1) continuous_const fun g hg ↦ by
      have := congrFun hc ⟨g, hg⟩
      change Multiplicative.ofAdd ((c : G → Y.V) g) = 1
      rw [show (c : G → Y.V) g = 0 from this]; rfl
  exact Subtype.ext (funext fun g ↦ congrArg Multiplicative.toAdd (DFunLike.congr_fun hφ g))

end Trivial

section Quotient

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
  {U V Q : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [Group V] [TopologicalSpace V] [Group Q]
  {j : V →ₜ* U} (hj : Topology.IsEmbedding j) {q : U →* Q} (hq : Function.Surjective q)
  (hjq : (j : V →* U).range = q.ker)
  {M : TopRep.{0} 𝕜 U} (htriv : ∀ v x, M.ρ (j v) x = x)

omit [IsTopologicalGroup U] in
include htriv in
/-- The kernel acts trivially on the restriction. -/
theorem res_triv : ∀ v (x : TopRep.res (j : V →* U) M),
    (TopRep.res (j : V →* U) M).ρ v x = x :=
  htriv

omit [IsTopologicalGroup U] in
include hjq in
theorem conj_mem_range (u : U) (v : V) : u⁻¹ * j v * u ∈ (j : V →* U).range := by
  have h : q (j v) = 1 := MonoidHom.mem_ker.mp (hjq ▸ MonoidHom.mem_range.mpr ⟨v, rfl⟩)
  rw [hjq, MonoidHom.mem_ker, map_mul, map_mul, map_inv]
  change (q u)⁻¹ * q (j v) * q u = 1
  rw [h, mul_one, inv_mul_cancel]

/-- A preimage in `V` of `u⁻¹ * j v * u`. -/
def conjKerFun (u : U) (v : V) : V :=
  (MonoidHom.mem_range.mp (conj_mem_range hjq u v)).choose

omit [IsTopologicalGroup U] in
theorem conjKerFun_spec (u : U) (v : V) : j (conjKerFun hjq u v) = u⁻¹ * j v * u :=
  (MonoidHom.mem_range.mp (conj_mem_range hjq u v)).choose_spec

/-- **Conjugation by `u ∈ U` on the kernel `V`**: `α_u` with `j (α_u v) = u⁻¹ * j v * u`. -/
def conjKer (u : U) : V →ₜ* V where
  toFun := conjKerFun hjq u
  map_one' := hj.injective (by
    rw [conjKerFun_spec, map_one]; group)
  map_mul' v w := hj.injective (by
    rw [map_mul, conjKerFun_spec, conjKerFun_spec, conjKerFun_spec, map_mul]
    group)
  continuous_toFun := by
    rw [hj.continuous_iff]
    have : (j ∘ conjKerFun hjq u) = fun v ↦ u⁻¹ * j v * u :=
      funext fun v ↦ conjKerFun_spec hjq u v
    rw [this]
    fun_prop

theorem conjKer_spec (u : U) (v : V) : j (conjKer hj hjq u v) = u⁻¹ * j v * u :=
  conjKerFun_spec hjq u v

/-- `conjKer` is the only endomorphism with the conjugation property. -/
theorem eq_conjKer (u : U) (α : V →ₜ* V) (hα : ∀ v, j (α v) = u⁻¹ * j v * u) :
    α = conjKer hj hjq u :=
  ContinuousMonoidHom.ext fun v ↦ hj.injective ((hα v).trans (conjKer_spec hj hjq u v).symm)

/-- The action of `u ∈ U` on the continuous one-cocycles of the kernel: `c ↦ u • (c ∘ α_u)`,
where `α_u` is conjugation by `u` (`conjKer`). -/
def kerAct (u : U) :
    contZ1 (TopRep.res (j : V →* U) M) →ₗ[𝕜] contZ1 (TopRep.res (j : V →* U) M) where
  toFun c := ⟨fun v ↦ M.ρ u ((c : V → M.V) (conjKer hj hjq u v)), by
    have hc := (mem_contZ1_iff_of_trivial (res_triv htriv)).mp c.2
    refine (mem_contZ1_iff_of_trivial (res_triv htriv)).mpr
      ⟨(M.ρ u).continuous.comp (hc.1.comp (conjKer hj hjq u).continuous), fun g h ↦ ?_⟩
    simp only [map_mul, hc.2, map_add]⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_smul _ _ _)

theorem kerAct_apply (u : U) (c : contZ1 (TopRep.res (j : V →* U) M)) (v : V) :
    ((kerAct hj hjq htriv u c : contZ1 _) : V → M.V) v =
      M.ρ u ((c : V → M.V) (conjKer hj hjq u v)) :=
  rfl

theorem kerAct_mul (u₁ u₂ : U) :
    kerAct hj hjq htriv (u₁ * u₂) = kerAct hj hjq htriv u₁ ∘ₗ kerAct hj hjq htriv u₂ := by
  have h (v : V) : conjKer hj hjq (u₁ * u₂) v = conjKer hj hjq u₂ (conjKer hj hjq u₁ v) :=
    hj.injective (by rw [conjKer_spec, conjKer_spec, conjKer_spec, mul_inv_rev]; group)
  refine LinearMap.ext fun c ↦ Subtype.ext (funext fun v ↦ ?_)
  rw [LinearMap.comp_apply, kerAct_apply, kerAct_apply, kerAct_apply, h, map_mul]
  rfl

theorem kerAct_apply_self (v₀ : V) : kerAct hj hjq htriv (j v₀) = LinearMap.id := by
  have h (v : V) : conjKer hj hjq (j v₀) v = v₀⁻¹ * v * v₀ :=
    hj.injective (by rw [conjKer_spec, map_mul, map_mul, map_inv])
  refine LinearMap.ext fun c ↦ Subtype.ext (funext fun v ↦ ?_)
  rw [kerAct_apply, h, htriv, contZ1_apply_conj (res_triv htriv)]
  rfl

theorem kerAct_eq_of_eq {u u' : U} (h : q u = q u') :
    kerAct hj hjq htriv u = kerAct hj hjq htriv u' := by
  have hmem : u'⁻¹ * u ∈ (j : V →* U).range := by
    rw [hjq, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  obtain ⟨v₀, hv₀⟩ := hmem
  have hu : u = u' * j v₀ := by
    change u = u' * (j : V →* U) v₀
    rw [hv₀, mul_inv_cancel_left]
  rw [hu, kerAct_mul, kerAct_apply_self, LinearMap.comp_id]

/-- The action of `Q = U / V` on the continuous one-cocycles of the kernel `V`, through any lift
to `U`. -/
def quotAct :
    Q →* (contZ1 (TopRep.res (j : V →* U) M) →ₗ[𝕜] contZ1 (TopRep.res (j : V →* U) M)) where
  toFun h := kerAct hj hjq htriv (hq h).choose
  map_one' := by
    rw [kerAct_eq_of_eq hj hjq htriv (u' := j 1)
      (by rw [(hq 1).choose_spec, map_one, map_one]), kerAct_apply_self]
    rfl
  map_mul' h₁ h₂ := by
    rw [kerAct_eq_of_eq hj hjq htriv (u' := (hq h₁).choose * (hq h₂).choose)
      (by rw [(hq _).choose_spec, map_mul, (hq _).choose_spec, (hq _).choose_spec]),
      kerAct_mul]
    rfl

theorem quotAct_apply (u : U) : quotAct hj hq hjq htriv (q u) = kerAct hj hjq htriv u :=
  kerAct_eq_of_eq hj hjq htriv (hq (q u)).choose_spec

end Quotient

section Rep

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {U V Q : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Group Q] [TopologicalSpace Q]
  [T2Space Q]

/-- **`H¹` of a kernel acting trivially is a representation of the quotient.** Let
`1 → V → U → Q → 1` be an extension of topological groups (`j` an embedding with image the kernel
of the continuous surjection `q`), with `U` compact, `Q` Hausdorff and `V` topologically finitely
generated. Let `M` be a finite dimensional Hausdorff continuous representation of `U` on which `V`
acts trivially. Then `H¹(V, M)`, with the conjugation action of `U` (`conjAction`), is a finite
dimensional continuous representation of `Q`: the conjugation action of `u` depends only on
`q u`, and `Q` acts continuously. Here `H¹(V, M) = Hom_cont(V, M)`. -/
theorem exists_topRep_H1_of_trivial (j : V →ₜ* U) (hj : Topology.IsEmbedding j) (q : U →* Q)
    (hqc : Continuous q) (hq : Function.Surjective q) (hjq : (j : V →* U).range = q.ker)
    (hV : TauCeti.IsTopologicallyFinitelyGenerated V) (M : TopRep.{0} 𝕜 U)
    [FiniteDimensional 𝕜 M.V] [T2Space M.V] (hMc : Continuous fun x : U × M.V ↦ M.ρ x.1 x.2)
    (htriv : ∀ v x, M.ρ (j v) x = x) :
    ∃ (W : TopRep.{0} 𝕜 Q) (_ : FiniteDimensional 𝕜 W.V) (_ : T2Space W.V)
      (e : continuousCohomology 1 (TopRep.res (j : V →* U) M) ≃ₗ[𝕜] W.V),
      (Continuous fun x : Q × W.V ↦ W.ρ x.1 x.2) ∧
      ∀ (u : U) (α : V →ₜ* V) (hα : ∀ v, j (α v) = u⁻¹ * j v * u)
        (x : continuousCohomology 1 (TopRep.res (j : V →* U) M)),
        e ((conjAction j M u α hα 1).hom x) = W.ρ (q u) (e x) := by
  set Z := contZ1 (TopRep.res (j : V →* U) M)
  have hX : Continuous fun p : V × TopRep.res (j : V →* U) M ↦
      (TopRep.res (j : V →* U) M).ρ p.1 p.2 :=
    hMc.comp (j.continuous.prodMap continuous_id)
  have : FiniteDimensional 𝕜 Z := finiteDimensional_contZ1_of_trivial (res_triv htriv) hV
  let φL : Q →* (Z →L[𝕜] Z) :=
    { toFun := fun h ↦ LinearMap.toContinuousLinearMap (quotAct hj hq hjq htriv h)
      map_one' := ContinuousLinearMap.ext fun c ↦ by
        change quotAct hj hq hjq htriv 1 c = c
        rw [map_one]
        rfl
      map_mul' := fun h₁ h₂ ↦ ContinuousLinearMap.ext fun c ↦ by
        change quotAct hj hq hjq htriv (h₁ * h₂) c =
          quotAct hj hq hjq htriv h₁ (quotAct hj hq hjq htriv h₂ c)
        rw [map_mul]
        rfl }
  let e : continuousCohomology 1 (TopRep.res (j : V →* U) M) ≃ₗ[𝕜] Z :=
    (LinearEquiv.ofBijective (cocycleClassₗ hX)
      ⟨cocycleClass_injective_of_trivial hX (res_triv htriv), cocycleClass_surjective hX⟩).symm
  have he (c : Z) : e (cocycleClass hX c) = c :=
    LinearEquiv.ofBijective_symm_apply_apply _ c
  refine ⟨TopRep.of (ContRepresentation.ofMonoidHom φL), this, inferInstance, e, ?_, ?_⟩
  · -- joint continuity of evaluation `(v, c) ↦ c v`, through a basis
    have hev : Continuous fun p : V × Z ↦ (p.2 : V → M.V) p.1 := by
      let b := Module.finBasis 𝕜 Z
      have h (p : V × Z) : (p.2 : V → M.V) p.1 =
          ∑ i, b.coord i p.2 • ((b i : Z) : V → M.V) p.1 := by
        conv_lhs => rw [← b.sum_repr p.2]
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          Module.Basis.coord_apply]
      simp_rw [h]
      refine continuous_finsetSum _ fun i _ ↦ ?_
      exact ((b.coord i).continuous_of_finiteDimensional.comp continuous_snd).smul
        ((mem_contZ1_iff.mp (b i).2).1.comp continuous_fst)
    have hF : Continuous fun x : U × Z ↦ kerAct hj hjq htriv x.1 x.2 := by
      refine Continuous.subtype_mk (continuous_pi fun v ↦ ?_) _
      have hk : Continuous fun u : U ↦ conjKer hj hjq u v := by
        rw [hj.continuous_iff]
        have : (j ∘ fun u ↦ conjKer hj hjq u v) = fun u ↦ u⁻¹ * j v * u :=
          funext fun u ↦ conjKer_spec hj hjq u v
        rw [this]
        fun_prop
      exact hMc.comp (continuous_fst.prodMk
        (hev.comp ((hk.comp continuous_fst).prodMk continuous_snd)))
    have hpq : Topology.IsQuotientMap (Prod.map q (id : Z → Z)) :=
      (hqc.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
        (hqc.prodMap continuous_id) (hq.prodMap Function.surjective_id)
    refine hpq.continuous_iff.mpr ?_
    convert hF using 1
    funext x
    exact congrArg (fun T : Z →ₗ[𝕜] Z ↦ T x.2) (quotAct_apply hj hq hjq htriv x.1)
  · intro u α hα x
    obtain ⟨c, rfl⟩ := cocycleClass_surjective hX x
    have h1 : (conjAction j M u α hα 1).hom (cocycleClass hX c) =
        cocycleClass hX ⟨_, comp_mem_contZ1 α (conjResHom j M u α hα) c⟩ :=
      map_cocycleClass α _ hX hX c
    have h2 : (⟨_, comp_mem_contZ1 α (conjResHom j M u α hα) c⟩ : Z) =
        kerAct hj hjq htriv u c := by
      refine Subtype.ext (funext fun v ↦ ?_)
      change M.ρ u ((c : V → M.V) (α v)) = M.ρ u ((c : V → M.V) (conjKer hj hjq u v))
      rw [eq_conjKer hj hjq u α hα]
    rw [h1, h2, he, he, ← quotAct_apply hj hq hjq htriv]
    rfl

end Rep

end

end SectionConjecture.Standard
