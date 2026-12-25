import SectionConjecture.PartI.Approximation
import SectionConjecture.PartI.MetroClasses
import TauCeti.RepresentationTheory.Homological.ContCohomology.Annihilation
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Integral cohomology with coefficients in a twist is finitely generated

Let `G` be a profinite group with finite `p`-primary cohomology on its open subgroups
(`PartI.HasFinitePCohomology`) and `ψ : G → ℤ_p^×` a continuous character. This file proves that
the continuous cohomology `Hⁱ(G, ℤ_p(ψ))` is a finitely generated `ℤ_p`-module
(`finite_continuousCohomology_twistRep_of_hasFinitePCohomology`).

The proof is Nakayama's lemma on cochains, as in J. Tate, *Relations between `K₂` and Galois
cohomology*, Invent. Math. 36 (1976), §2, and NSW (2.7.6), but without passing to the inverse limit
over `ℤ/p^n`.

* The homogeneous cochains with values in `ℤ_p(ψ)` are `p`-adically separated and precomplete
  (`isHausdorff_homogeneousCochains`, `isPrecomplete_homogeneousCochains`): every term
  `C(G, C(G, …, ℤ_p))` of the coinduced resolution carries the `p`-adic topology
  (`IsPadicTop`), because `G` is compact.
* So a complex with these properties whose homology is finite modulo `p` has finitely generated
  homology (`finite_homology_of_finite_quotient`).
* A class of `Hⁱ(G, ℤ_p(ψ))` that dies in `Hⁱ(G, 𝔽_p(ψ))` is divisible by `p`
  (`exists_smul_eq_of_map_red_eq_zero`): lift a primitive along the equivariant continuous section
  `sect` of `ℤ_p(ψ) → 𝔽_p(ψ)`, and divide by `p` on cochains. So `Hⁱ(G, ℤ_p(ψ)) / p` is finite as
  soon as `Hⁱ(G, 𝔽_p(ψ))` is, which `HasFinitePCohomology` gives on the open subgroup `G` itself,
  restriction to it being injective (`index_nsmul_eq_zero_of_res_eq_zero`).
* In degree zero `H⁰(G, ℤ_p(ψ)) ⊆ ℤ_p` is finitely generated since `ℤ_p` is noetherian.
-/

noncomputable section

open IsLocalRing CategoryTheory Filter Topology Set

namespace SectionConjecture.Standard.PadicCochains

variable {p : ℕ} [Fact p.Prime]

section Filtration

variable {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

/-- The `n`-th step of the adic filtration of a `ℤ_p`-module consists of the multiples of `p^n`. -/
theorem mem_pow_smul_top_iff (n : ℕ) (x : M) :
    x ∈ ((maximalIdeal ℤ_[p]) ^ n • ⊤ : Submodule ℤ_[p] M) ↔ ∃ y, (p : ℤ_[p]) ^ n • y = x := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem pow_smul_mem (n : ℕ) (y : M) :
    (p : ℤ_[p]) ^ n • y ∈ ((maximalIdeal ℤ_[p]) ^ n • ⊤ : Submodule ℤ_[p] M) :=
  (mem_pow_smul_top_iff n _).2 ⟨y, rfl⟩

theorem isHausdorff_iff_forall :
    IsHausdorff (maximalIdeal ℤ_[p]) M ↔
      ∀ x : M, (∀ n : ℕ, x ∈ ((maximalIdeal ℤ_[p]) ^ n • ⊤ : Submodule ℤ_[p] M)) → x = 0 :=
  ⟨fun h x hx ↦ h.haus' x fun n ↦ SModEq.sub_mem.2 (by simpa using hx n),
    fun h ↦ ⟨fun x hx ↦ h x fun n ↦ by simpa using SModEq.sub_mem.1 (hx n)⟩⟩

/-- A product of `p`-adically precomplete modules is `p`-adically precomplete. -/
theorem isPrecomplete_prod {N : Type*} [AddCommGroup N] [Module ℤ_[p] N]
    [hM : IsPrecomplete (maximalIdeal ℤ_[p]) M] [hN : IsPrecomplete (maximalIdeal ℤ_[p]) N] :
    IsPrecomplete (maximalIdeal ℤ_[p]) (M × N) := by
  refine ⟨fun f hf ↦ ?_⟩
  obtain ⟨L₁, hL₁⟩ := hM.prec (f := fun n ↦ (f n).1) fun {m n} h ↦ by
    have := SModEq.sub_mem.1 (hf h)
    rw [SModEq.sub_mem, mem_pow_smul_top_iff]
    rw [mem_pow_smul_top_iff] at this
    obtain ⟨z, hz⟩ := this
    exact ⟨z.1, by simpa using congrArg Prod.fst hz⟩
  obtain ⟨L₂, hL₂⟩ := hN.prec (f := fun n ↦ (f n).2) fun {m n} h ↦ by
    have := SModEq.sub_mem.1 (hf h)
    rw [SModEq.sub_mem, mem_pow_smul_top_iff]
    rw [mem_pow_smul_top_iff] at this
    obtain ⟨z, hz⟩ := this
    exact ⟨z.2, by simpa using congrArg Prod.snd hz⟩
  refine ⟨(L₁, L₂), fun n ↦ SModEq.sub_mem.2 ?_⟩
  obtain ⟨z₁, hz₁⟩ := (mem_pow_smul_top_iff _ _).1 (SModEq.sub_mem.1 (hL₁ n))
  obtain ⟨z₂, hz₂⟩ := (mem_pow_smul_top_iff _ _).1 (SModEq.sub_mem.1 (hL₂ n))
  exact (mem_pow_smul_top_iff _ _).2 ⟨(z₁, z₂), Prod.ext (by simpa using hz₁)
    (by simpa using hz₂)⟩

/-- `ℤ_p^ι` is `p`-adically precomplete. -/
theorem isPrecomplete_pi (ι : Type*) : IsPrecomplete (maximalIdeal ℤ_[p]) (ι → ℤ_[p]) := by
  refine ⟨fun f hf ↦ ?_⟩
  have h (i : ι) := (inferInstance : IsPrecomplete (maximalIdeal ℤ_[p]) ℤ_[p]).prec
    (f := fun n ↦ f n i) fun {m n} hmn ↦ by
      obtain ⟨z, hz⟩ := (mem_pow_smul_top_iff _ _).1 (SModEq.sub_mem.1 (hf hmn))
      exact SModEq.sub_mem.2 ((mem_pow_smul_top_iff _ _).2 ⟨z i, by simpa using congrFun hz i⟩)
  choose L hL using h
  refine ⟨L, fun n ↦ SModEq.sub_mem.2 ((mem_pow_smul_top_iff _ _).2 ?_)⟩
  choose z hz using fun i ↦ (mem_pow_smul_top_iff _ _).1 (SModEq.sub_mem.1 (hL i n))
  exact ⟨z, funext fun i ↦ by simpa using hz i⟩

end Filtration

/-! ### Nakayama's lemma on a cochain complex -/

section Nakayama

/-- **Finite generation of homology from finiteness modulo `p`.** Let `K` be a complex of
topological `ℤ_p`-modules whose term in degree `j = i - 1` is `p`-adically precomplete and whose
term in degree `i` is `p`-adically separated. If `Hⁱ(K) / p` is finite, then `Hⁱ(K)` is a finitely
generated `ℤ_p`-module. Representatives `s_q` of the classes modulo `p` make
`(c, y) ↦ ∑ c_q s_q + d y` onto the cycles modulo `p`, hence onto by Nakayama's lemma for
`p`-adically complete modules (`surjective_of_mkQ_comp_surjective`). -/
theorem finite_homology_of_finite_quotient {K : CochainComplex (TopModuleCat ℤ_[p]) ℕ} {i j : ℕ}
    (hij : (ComplexShape.up ℕ).prev i = j)
    [IsPrecomplete (maximalIdeal ℤ_[p]) (K.X j)] [IsHausdorff (maximalIdeal ℤ_[p]) (K.X i)]
    (h : Finite (K.homology i ⧸ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] (K.homology i)))) :
    Module.Finite ℤ_[p] (K.homology i) := by
  set H := K.homology i
  set Q := H ⧸ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] H)
  have hrep (q : Q) : ∃ z : K.cycles i,
      Submodule.mkQ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] H) ((K.homologyπ i).hom z) = q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨z, rfl⟩ := K.homologyπ_surjective i x
    exact ⟨z, rfl⟩
  choose s hs using hrep
  have := Fintype.ofFinite Q
  have : IsHausdorff (maximalIdeal ℤ_[p]) (K.cycles i) := by
    refine isHausdorff_iff_forall.2 fun x hx ↦ K.iCycles_injective i ?_
    rw [map_zero]
    refine (isHausdorff_iff_forall (p := p)).1 inferInstance _ fun n ↦ ?_
    obtain ⟨y, hy⟩ := (mem_pow_smul_top_iff _ _).1 (hx n)
    exact (mem_pow_smul_top_iff _ _).2 ⟨(K.iCycles i).hom y, by rw [← hy, map_smul]⟩
  have : IsPrecomplete (maximalIdeal ℤ_[p]) (Q → ℤ_[p]) := isPrecomplete_pi Q
  have : IsPrecomplete (maximalIdeal ℤ_[p]) ((Q → ℤ_[p]) × K.X j) := isPrecomplete_prod
  have hπd (y : K.X j) : (K.homologyπ i).hom ((K.toCycles j i).hom y) = 0 :=
    (K.homologyπ_eq_zero_iff i hij).2 ⟨y, rfl⟩
  let f : ((Q → ℤ_[p]) × K.X j) →ₗ[ℤ_[p]] K.cycles i :=
    (Fintype.linearCombination ℤ_[p] s).comp (LinearMap.fst _ _ _) +
      (K.toCycles j i).hom.toLinearMap.comp (LinearMap.snd _ _ _)
  have hf : Function.Surjective f := by
    refine surjective_of_mkQ_comp_surjective (I := maximalIdeal ℤ_[p]) fun y ↦ ?_
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    set q : Q := Submodule.mkQ _ ((K.homologyπ i).hom z)
    have hq : (K.homologyπ i).hom z - (K.homologyπ i).hom (s q) ∈
        (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] H) := by
      rw [← Submodule.Quotient.eq]
      exact (hs q).symm
    rw [← pow_one (maximalIdeal ℤ_[p]), mem_pow_smul_top_iff, pow_one] at hq
    obtain ⟨x, hx⟩ := hq
    obtain ⟨w, rfl⟩ := K.homologyπ_surjective i x
    have h0 : (K.homologyπ i).hom (z - s q - (p : ℤ_[p]) • w) = 0 := by
      rw [map_sub, map_sub, map_smul, hx, sub_self]
    obtain ⟨t, ht⟩ := (K.homologyπ_eq_zero_iff i hij).1 h0
    classical
    have hfi : f (Pi.single q 1, t) = s q + (K.toCycles j i).hom t := by
      simp [f, Fintype.linearCombination_apply_single]
    refine ⟨(Pi.single q 1, t), ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, hfi, ht]
    have : s q + (z - s q - (p : ℤ_[p]) • w) - z = -((p : ℤ_[p]) • w) := by abel
    rw [this, neg_mem_iff]
    exact Submodule.smul_mem_smul (by
      rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _)
      Submodule.mem_top
  refine Module.Finite.of_surjective
    ((K.homologyπ i).hom.toLinearMap.comp (Fintype.linearCombination ℤ_[p] s)) fun x ↦ ?_
  obtain ⟨z, rfl⟩ := K.homologyπ_surjective i x
  obtain ⟨⟨c, t⟩, rfl⟩ := hf z
  refine ⟨c, ?_⟩
  simp [f, hπd]

end Nakayama


/-! ### Modules whose topology is the `p`-adic one -/

section PadicTop

variable (p) in
/-- A topological `ℤ_p`-module `V` whose topology is the `p`-adic topology, `p`-torsion free,
`p`-adically separated and precomplete: the multiples `p^k V` are open and form a basis of the
neighbourhoods of `0`. For example `ℤ_p` (`isPadicTop_padicInt`), and `C(G, V)` for a compact `G`
(`IsPadicTop.continuousMap`). -/
structure IsPadicTop (V : Type*) [AddCommGroup V] [Module ℤ_[p] V] [TopologicalSpace V] :
    Prop where
  torsionFree : ∀ v : V, (p : ℤ_[p]) • v = 0 → v = 0
  isOpen : ∀ k : ℕ, IsOpen (((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] V) : Set V)
  basis : ∀ U ∈ 𝓝 (0 : V), ∃ k : ℕ, (((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] V) : Set V) ⊆ U
  haus : IsHausdorff (maximalIdeal ℤ_[p]) V
  prec : IsPrecomplete (maximalIdeal ℤ_[p]) V

variable {V : Type*} [AddCommGroup V] [Module ℤ_[p] V] [TopologicalSpace V]

namespace IsPadicTop

theorem pow_smul_eq_zero (hV : IsPadicTop p V) {k : ℕ} {v : V}
    (h : (p : ℤ_[p]) ^ k • v = 0) : v = 0 := by
  induction k generalizing v with
  | zero => rwa [pow_zero, one_smul] at h
  | succ k ih => exact ih (hV.torsionFree _ (by rw [← mul_smul, ← pow_succ']; exact h))

theorem pow_smul_injective (hV : IsPadicTop p V) {k : ℕ} {v w : V}
    (h : (p : ℤ_[p]) ^ k • v = (p : ℤ_[p]) ^ k • w) : v = w :=
  sub_eq_zero.1 (hV.pow_smul_eq_zero (by rw [smul_sub, h, sub_self]))

/-- If `p^k v` is divisible by `p^(m + k)`, then `v` is divisible by `p^m`. -/
theorem exists_of_pow_smul_eq (hV : IsPadicTop p V) {k m : ℕ} {v b : V}
    (h : (p : ℤ_[p]) ^ k • v = (p : ℤ_[p]) ^ (m + k) • b) : (p : ℤ_[p]) ^ m • b = v :=
  hV.pow_smul_injective (by rw [← mul_smul, ← pow_add, add_comm, h])

theorem mem_nhds_iff [IsTopologicalAddGroup V] (hV : IsPadicTop p V) {v : V} {U : Set V}
    (hU : U ∈ 𝓝 v) : ∃ m : ℕ, ∀ w : V,
      w - v ∈ ((maximalIdeal ℤ_[p]) ^ m • ⊤ : Submodule ℤ_[p] V) → w ∈ U := by
  have h : (fun x ↦ v + x) ⁻¹' U ∈ 𝓝 (0 : V) := by
    have hc : Continuous fun x : V ↦ v + x := continuous_const.add continuous_id
    exact hc.tendsto' 0 v (add_zero v) hU
  obtain ⟨m, hm⟩ := hV.basis _ h
  exact ⟨m, fun w hw ↦ by simpa using hm hw⟩

section ContinuousMap

variable {G : Type*} [TopologicalSpace G] [IsTopologicalAddGroup V] [ContinuousConstSMul ℤ_[p] V]

/-- A continuous function all of whose values are divisible by `p^k` is `p^k` times a continuous
function. -/
theorem exists_continuousMap_pow_smul_eq (hV : IsPadicTop p V) {k : ℕ} (F : C(G, V))
    (hF : ∀ x, F x ∈ ((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] V)) :
    ∃ F' : C(G, V), (p : ℤ_[p]) ^ k • F' = F := by
  choose w hw using fun x ↦ (mem_pow_smul_top_iff k (F x)).1 (hF x)
  refine ⟨⟨w, continuous_iff_continuousAt.2 fun x₀ U hU ↦ ?_⟩, ContinuousMap.ext hw⟩
  rw [Filter.mem_map]
  obtain ⟨m, hm⟩ := hV.mem_nhds_iff hU
  have hopen : IsOpen {x | F x - F x₀ ∈ ((maximalIdeal ℤ_[p]) ^ (m + k) • ⊤ :
      Submodule ℤ_[p] V)} :=
    (hV.isOpen (m + k)).preimage (F.continuous.sub continuous_const)
  refine Filter.mem_of_superset (IsOpen.mem_nhds (x := x₀) hopen (by simp)) fun x hx ↦ hm _ ?_
  obtain ⟨b, hb⟩ := (mem_pow_smul_top_iff _ _).1 hx
  refine (mem_pow_smul_top_iff _ _).2 ⟨b, hV.exists_of_pow_smul_eq (k := k) ?_⟩
  rw [smul_sub, hw, hw, hb]

theorem mem_pow_smul_top_continuousMap_iff (hV : IsPadicTop p V) {k : ℕ} (F : C(G, V)) :
    F ∈ ((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] C(G, V)) ↔
      ∀ x, F x ∈ ((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] V) := by
  refine ⟨fun hF x ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨F', rfl⟩ := (mem_pow_smul_top_iff _ _).1 hF
    exact pow_smul_mem k (F' x)
  · obtain ⟨F', hF'⟩ := hV.exists_continuousMap_pow_smul_eq F hF
    exact (mem_pow_smul_top_iff _ _).2 ⟨F', hF'⟩

/-- **`C(G, V)` has the `p`-adic topology** for a compact space `G`, when `V` has it. -/
theorem continuousMap [CompactSpace G] (hV : IsPadicTop p V) : IsPadicTop p C(G, V) := by
  have hS (k : ℕ) : (((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] C(G, V)) : Set C(G, V)) =
      {F : C(G, V) |
        MapsTo F univ (((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] V) : Set V)} := by
    ext F
    simp only [SetLike.mem_coe, mem_ofPred_eq, hV.mem_pow_smul_top_continuousMap_iff,
      MapsTo, mem_univ, true_imp_iff]
  refine ⟨fun F hF ↦ ContinuousMap.ext fun x ↦ hV.torsionFree _ ?_, fun k ↦ ?_, fun U hU ↦ ?_,
    ?_, ?_⟩
  · simpa using DFunLike.congr_fun hF x
  · rw [hS]
    exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (hV.isOpen k)
  · have hanti : Antitone fun k : ℕ ↦
        (((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] C(G, V)) : Set C(G, V)) :=
      fun a b hab ↦ Submodule.smul_mono_left (Ideal.pow_le_pow_right hab)
    have hle : (⨅ k : ℕ, 𝓟 (((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] C(G, V)) :
        Set C(G, V))) ≤ 𝓝 0 := by
      rw [ContinuousMap.nhds_compactOpen]
      refine le_iInf₂ fun K _ ↦ le_iInf₂ fun W hW ↦ le_iInf fun h0 ↦ ?_
      rw [le_principal_iff]
      rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact Filter.univ_mem' fun _ ↦ mapsTo_empty _ _
      obtain ⟨m, hm⟩ := hV.basis W (hW.mem_nhds (h0 hx))
      refine Filter.mem_iInf_of_mem m (Filter.mem_principal.2 fun F hF y _ ↦ hm ?_)
      rw [SetLike.mem_coe, hV.mem_pow_smul_top_continuousMap_iff] at hF
      exact hF y
    obtain ⟨k, hk⟩ := (Filter.mem_iInf_of_directed
      ((Filter.monotone_principal.comp_antitone hanti).directed_ge) U).1 (hle hU)
    exact ⟨k, Filter.mem_principal.1 hk⟩
  · refine isHausdorff_iff_forall.2 fun F hF ↦ ContinuousMap.ext fun x ↦ ?_
    exact (isHausdorff_iff_forall.1 hV.haus) _ fun n ↦
      (hV.mem_pow_smul_top_continuousMap_iff F).1 (hF n) x
  · refine ⟨fun f hf ↦ ?_⟩
    have hfx (x : G) {m n : ℕ} (hmn : m ≤ n) : f m x - f n x ∈
        ((maximalIdeal ℤ_[p]) ^ m • ⊤ : Submodule ℤ_[p] V) :=
      (hV.mem_pow_smul_top_continuousMap_iff _).1 (SModEq.sub_mem.1 (hf hmn)) x
    choose L hL using fun x ↦ hV.prec.prec (f := fun n ↦ f n x) fun hmn ↦
      SModEq.sub_mem.2 (hfx x hmn)
    have hL' (n : ℕ) (x : G) : f n x - L x ∈ ((maximalIdeal ℤ_[p]) ^ n • ⊤ : Submodule ℤ_[p] V) :=
      SModEq.sub_mem.1 (hL x n)
    have hcont : Continuous L := continuous_iff_continuousAt.2 fun x₀ U hU ↦ by
      rw [Filter.mem_map]
      obtain ⟨m, hm⟩ := hV.mem_nhds_iff hU
      have hopen : IsOpen {x | f m x - f m x₀ ∈ ((maximalIdeal ℤ_[p]) ^ m • ⊤ :
          Submodule ℤ_[p] V)} :=
        (hV.isOpen m).preimage ((f m).continuous.sub continuous_const)
      refine Filter.mem_of_superset (IsOpen.mem_nhds (x := x₀) hopen (by simp)) fun x hx ↦ hm _ ?_
      have : L x - L x₀ = (f m x - f m x₀) - (f m x - L x) + (f m x₀ - L x₀) := by abel
      rw [this]
      exact add_mem (sub_mem hx (hL' m x)) (hL' m x₀)
    refine ⟨⟨L, hcont⟩, fun n ↦ SModEq.sub_mem.2 ?_⟩
    exact (hV.mem_pow_smul_top_continuousMap_iff _).2 fun x ↦ hL' n x

end ContinuousMap

end IsPadicTop

theorem mem_pow_smul_top_padicInt_iff (k : ℕ) (v : ℤ_[p]) :
    v ∈ ((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] ℤ_[p]) ↔ ‖v‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
  rw [mem_pow_smul_top_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton']
  simp only [smul_eq_mul, mul_comm]

/-- **`ℤ_p` has the `p`-adic topology.** -/
theorem isPadicTop_padicInt : IsPadicTop p ℤ_[p] := by
  have hS (k : ℕ) : (((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] ℤ_[p]) : Set ℤ_[p]) =
      Metric.ball 0 ((p : ℝ) ^ (-k + 1 : ℤ)) := by
    ext v
    rw [SetLike.mem_coe, mem_pow_smul_top_padicInt_iff, mem_ball_zero_iff,
      PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
  refine ⟨fun v hv ↦ ?_, fun k ↦ ?_, fun U hU ↦ ?_, inferInstance, inferInstance⟩
  · rw [smul_eq_mul, mul_eq_zero] at hv
    exact hv.resolve_left (NeZero.ne _)
  · rw [hS]
    exact Metric.isOpen_ball
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨k, fun v hv ↦ hball ?_⟩
    rw [SetLike.mem_coe, mem_pow_smul_top_padicInt_iff] at hv
    rw [mem_ball_zero_iff]
    exact hv.trans_lt hk

end PadicTop

/-! ### Homogeneous cochains with `p`-adic coefficients -/

section Cochains

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem isHausdorff_invariants {Y : TopRep ℤ_[p] G} (hY : IsPadicTop p Y.V) :
    IsHausdorff (maximalIdeal ℤ_[p]) Y.ρ.invariants := by
  refine isHausdorff_iff_forall.2 fun x hx ↦ Subtype.ext ?_
  refine (isHausdorff_iff_forall.1 hY.haus) _ fun n ↦ ?_
  obtain ⟨y, hy⟩ := (mem_pow_smul_top_iff _ _).1 (hx n)
  exact (mem_pow_smul_top_iff _ _).2 ⟨y.1, congrArg Subtype.val hy⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem isPrecomplete_invariants {Y : TopRep ℤ_[p] G} (hY : IsPadicTop p Y.V) :
    IsPrecomplete (maximalIdeal ℤ_[p]) Y.ρ.invariants := by
  refine ⟨fun f hf ↦ ?_⟩
  obtain ⟨L, hL⟩ := hY.prec.prec (f := fun n ↦ (f n).1) fun {m n} hmn ↦ by
    obtain ⟨z, hz⟩ := (mem_pow_smul_top_iff _ _).1 (SModEq.sub_mem.1 (hf hmn))
    exact SModEq.sub_mem.2 ((mem_pow_smul_top_iff _ _).2 ⟨z.1, congrArg Subtype.val hz⟩)
  choose w hw using fun n ↦ (mem_pow_smul_top_iff _ _).1 (SModEq.sub_mem.1 (hL n))
  have hLinv : ∀ g : G, Y.ρ g L = L := fun g ↦ sub_eq_zero.1 <|
    (isHausdorff_iff_forall.1 hY.haus) _ fun n ↦ (mem_pow_smul_top_iff _ _).2
      ⟨w n - Y.ρ g (w n), by
        rw [smul_sub, ← map_smul, hw, map_sub, (f n).2 g]
        abel⟩
  have hwinv (n : ℕ) : w n ∈ Y.ρ.invariants := fun g ↦ by
    refine sub_eq_zero.1 (hY.pow_smul_eq_zero (k := n) ?_)
    rw [smul_sub, ← map_smul, hw, map_sub, (f n).2 g, hLinv g, sub_self]
  exact ⟨⟨L, hLinv⟩, fun n ↦ SModEq.sub_mem.2 ((mem_pow_smul_top_iff _ _).2
    ⟨⟨w n, hwinv n⟩, Subtype.ext (hw n)⟩)⟩

variable [CompactSpace G]

/-- Every term `C(G, C(G, …, V))` of the coinduced resolution of a representation on a module with
the `p`-adic topology has the `p`-adic topology. -/
theorem isPadicTop_resolutionX (X : TopRep ℤ_[p] G) (hX : IsPadicTop p X.V) :
    ∀ n, IsPadicTop p (TopRep.resolutionX X n).V
  | 0 => hX
  | n + 1 => (isPadicTop_resolutionX X hX n).continuousMap (G := G)

/-- Homogeneous continuous cochains with values in a module with the `p`-adic topology are
`p`-adically separated. -/
theorem isHausdorff_homogeneousCochains (X : TopRep ℤ_[p] G) (hX : IsPadicTop p X.V) (n : ℕ) :
    IsHausdorff (maximalIdeal ℤ_[p]) ((TopRep.homogeneousCochains X).X n) :=
  isHausdorff_invariants (Y := TopRep.resolutionX X (n + 1)) (isPadicTop_resolutionX X hX (n + 1))

/-- Homogeneous continuous cochains with values in a module with the `p`-adic topology are
`p`-adically precomplete. -/
theorem isPrecomplete_homogeneousCochains (X : TopRep ℤ_[p] G) (hX : IsPadicTop p X.V) (n : ℕ) :
    IsPrecomplete (maximalIdeal ℤ_[p]) ((TopRep.homogeneousCochains X).X n) :=
  isPrecomplete_invariants (Y := TopRep.resolutionX X (n + 1))
    (isPadicTop_resolutionX X hX (n + 1))

end Cochains


/-! ### Classes killed by a reduction are divisible -/

section Divisible

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Z : TopRep.{0} ℤ G} (f : X ⟶ X) (m : ℤ)

theorem resolutionMap_smul_apply (hf : ∀ v, f.hom v = m • v) :
    ∀ (n : ℕ) (F : (TopRep.resolutionX X n).V),
      (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) f n).hom F = m • F
  | 0, F => hf F
  | n + 1, F => ContinuousMap.ext fun x ↦ resolutionMap_smul_apply hf n (F x)

theorem cochainsMap_smul_apply (hf : ∀ v, f.hom v = m • v) (n : ℕ)
    (v : (TopRep.homogeneousCochains X).X n) :
    ((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f).f n).hom v = m • v :=
  Subtype.ext (resolutionMap_smul_apply f m hf (n + 1) v.1)

/-- **Classes killed by the reduction of `0 → X →m X → Z → 0` are divisible by `m`.** Let
`f : X → X` be multiplication by `m`, an embedding, and `g : X → Z` a map with kernel `m X`
that admits an equivariant continuous family of sections `σ`. If a class `x ∈ Hⁱ(G, X)` maps to
zero in `Hⁱ(G, Z)`, then `x = m y`. A primitive of the image of a cocycle lifts along `σ`; the
cocycle minus the coboundary of the lift is killed by `g`, hence is `m` times a cochain, which is
a cocycle since `f` is injective on cochains. -/
theorem exists_smul_eq_of_map_eq_zero [LocallyCompactSpace G] (g : X ⟶ Z)
    (hf : ∀ v, f.hom v = m • v) (hemb : IsEmbedding f.hom) (hfg : Function.Exact f.hom g.hom)
    (σ : C(G × Z.V, X.V)) (hσ : ∀ h z, g.hom (σ (h, z)) = z)
    (hσ' : ∀ k h z, X.ρ k (σ (h, z)) = σ (k * h, Z.ρ k z)) (i : ℕ)
    (x : continuousCohomology i X)
    (hx : (ContinuousCohomology.map (ContinuousMonoidHom.id G) g i).hom x = 0) :
    ∃ y, m • y = x := by
  set K := TopRep.homogeneousCochains X
  set KZ := TopRep.homogeneousCochains Z
  set φR := ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) g
  set j := (ComplexShape.up ℕ).prev i
  obtain ⟨z, rfl⟩ := K.homologyπ_surjective i x
  have hz : (KZ.homologyπ i).hom (HomologicalComplex.cyclesMap φR i z) = 0 := by
    have h := ConcreteCategory.congr_hom
      (ContinuousCohomology.π_map (ContinuousMonoidHom.id G) g i) z
    simp only [ConcreteCategory.comp_apply] at h
    exact h.symm.trans hx
  obtain ⟨yZ, hyZ⟩ := (KZ.homologyπ_eq_zero_iff i rfl).1 hz
  obtain ⟨y, hy⟩ : ∃ y, (φR.f j).hom y = yZ :=
    TauCeti.ContinuousCohomology.cochainsMap_id_f_surjective_of_section g σ hσ hσ' j yZ
  subst hy
  have hu : (φR.f i).hom (K.iCycles i z - (K.d j i).hom y) = 0 := by
    have h1 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φR i) z
    have h2 := ConcreteCategory.congr_hom (φR.comm j i) y
    simp only [ConcreteCategory.comp_apply] at h1 h2
    have h3 := KZ.iCycles_toCycles_apply (n := i) j ((φR.f j).hom y)
    rw [hyZ] at h3
    rw [map_sub, ← h1, ← h2, h3, sub_self]
  obtain ⟨w', hw'⟩ := ((TauCeti.ContinuousCohomology.cochainsMap_id_f_exact (X := X) (Y := X)
    (Z := Z) hemb hfg i) _).1 hu
  rw [cochainsMap_smul_apply f m hf] at hw'
  have hd : (K.d i (i + 1)).hom w' = 0 := by
    have h := ConcreteCategory.congr_hom (K.d_comp_d j i (i + 1)) y
    simp only [ConcreteCategory.comp_apply] at h
    have h' : m • (K.d i (i + 1)).hom w' = 0 := by
      rw [← map_zsmul, hw', map_sub, K.d_iCycles_apply, h]
      simp
    refine TauCeti.ContinuousCohomology.cochainsMap_f_injective (ContinuousMonoidHom.id G) f
      Function.surjective_id hemb.injective (i + 1) ?_
    exact (cochainsMap_smul_apply f m hf (i + 1) _).trans
      (h'.trans ((cochainsMap_smul_apply f m hf (i + 1) 0).trans (zsmul_zero m)).symm)
  let w := K.cyclesMkOfEq w' (i + 1) (by simp) hd
  have hzw : z = (K.toCycles j i).hom y + m • w := by
    apply K.iCycles_injective i
    rw [map_add, map_zsmul, K.iCycles_toCycles_apply, K.iCycles_cyclesMkOfEq, hw']
    abel
  refine ⟨(K.homologyπ i).hom w, ?_⟩
  rw [hzw, map_add, map_zsmul, (K.homologyπ_eq_zero_iff i rfl).2 ⟨y, rfl⟩, zero_add]

end Divisible

/-! ### Reduction modulo `p` of the twist -/

section Twist

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ψ : G →* ℤ_[p]ˣ)

/-- `ℤ_p(ψ)` as a representation over `ℤ`: `TopRep.restrictScalarsInt.obj` written out, so that
its carrier is reducibly `ℤ_p`. -/
abbrev twistInt : TopRep ℤ G :=
  TopRep.of (ContRepresentation.restrictScalarsInt (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G)).ρ)

local notation "Xℤ" => twistInt ψ

variable (p) in
/-- `𝔽_p` with the discrete topology, the carrier of `redRep`. It is a synonym of `ZMod p` so that
instance search for its topology does not run through the instances of `ZMod p`. -/
def Fp : Type := ZMod p

omit [Fact p.Prime] in
instance : CommRing (Fp p) := inferInstanceAs (CommRing (ZMod p))

omit [Fact p.Prime] in
instance : TopologicalSpace (Fp p) := ⊥

omit [Fact p.Prime] in
instance : DiscreteTopology (Fp p) := ⟨rfl⟩

omit [Fact p.Prime] in
instance : IsTopologicalAddGroup (Fp p) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

omit [Fact p.Prime] in
instance : ContinuousSMul ℤ (Fp p) := ⟨continuous_of_discreteTopology⟩

/-- The reduction `ℤ_p → 𝔽_p`. -/
def toFp : ℤ_[p] →+* Fp p :=
  PadicInt.toZMod

theorem ker_toFp : RingHom.ker (toFp (p := p)) = maximalIdeal ℤ_[p] :=
  PadicInt.ker_toZMod

theorem continuous_toFp : Continuous (toFp : ℤ_[p] → Fp p) := by
  refine continuous_discrete_rng.2 fun b ↦ isOpen_iff_mem_nhds.2 fun v hv ↦ ?_
  refine Filter.mem_of_superset (Metric.ball_mem_nhds v one_pos) fun w hw ↦ ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hv ⊢
  rw [← hv, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toFp, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]
  rwa [Metric.mem_ball, dist_eq_norm] at hw

theorem p_mem_maximalIdeal : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

theorem toFp_p : toFp (p : ℤ_[p]) = 0 := by
  rw [← RingHom.mem_ker, ker_toFp]
  exact p_mem_maximalIdeal

/-- The lift `𝔽_p → ℤ_p`, `z ↦ z.val`, a set-theoretic section of `toFp`. -/
def liftFp (z : Fp p) : ℤ_[p] :=
  ((ZMod.val (z : ZMod p) : ℕ) : ℤ_[p])

theorem toFp_liftFp (z : Fp p) : toFp (liftFp z) = z := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact (map_natCast _ _).trans (ZMod.natCast_zmod_val (n := p) z)

/-- The reduction `G → 𝔽_p` of the character `ψ`. -/
def redChar : G →* Fp p :=
  toFp.toMonoidHom.comp ((Units.coeHom ℤ_[p]).comp ψ)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem redChar_apply (g : G) : redChar ψ g = toFp (ψ g : ℤ_[p]) :=
  rfl

omit [IsTopologicalGroup G] in
theorem continuous_redChar (hψ : Continuous ψ) : Continuous (redChar ψ) :=
  continuous_toFp.comp (Units.continuous_val.comp hψ)

/-- The action of `G` on `𝔽_p(ψ)`: multiplication by the reduction of `ψ`. -/
def redAction : G →* (Fp p →L[ℤ] Fp p) where
  toFun g := ⟨LinearMap.mulLeft ℤ (redChar ψ g), continuous_of_discreteTopology⟩
  map_one' := by
    ext z
    simp
  map_mul' g h := by
    ext z
    simp

/-- **`𝔽_p(ψ)`**, the reduction modulo `p` of `ℤ_p(ψ)`, as a discrete representation over `ℤ`. -/
abbrev redRep : TopRep ℤ G :=
  TopRep.of (ContRepresentation.ofMonoidHom (redAction ψ))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem redRep_ρ_apply (g : G) (z : Fp p) : (redRep ψ).ρ g z = redChar ψ g * z :=
  rfl

/-- Multiplication by `p` on `ℤ_p(ψ)`. -/
def mulP : Xℤ ⟶ Xℤ :=
  TopRep.ofHom
    { toContinuousLinearMap := (p : ℤ) • ContinuousLinearMap.id ℤ _
      isIntertwining' := fun g ↦ by
        ext v
        change (p : ℤ) • ((ψ g : ℤ_[p]) * v) = (ψ g : ℤ_[p]) * ((p : ℤ) • v)
        rw [mul_smul_comm] }

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mulP_apply (v : ℤ_[p]) : (mulP ψ).hom v = (p : ℤ_[p]) * v := by
  change (p : ℤ) • v = _
  rw [zsmul_eq_mul, Int.cast_natCast]

/-- The reduction `ℤ_p(ψ) → 𝔽_p(ψ)`. -/
def red : Xℤ ⟶ redRep ψ :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        ⟨(toFp : ℤ_[p] →+* Fp p).toAddMonoidHom.toIntLinearMap, continuous_toFp⟩
      isIntertwining' := fun g ↦ by
        ext v
        change toFp ((ψ g : ℤ_[p]) * v) = redChar ψ g * toFp v
        exact map_mul _ _ _ }

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem red_apply (v : ℤ_[p]) : (red ψ).hom v = toFp v :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem injective_mulP : Function.Injective (mulP ψ).hom := fun a b h ↦
  mul_left_cancel₀ (NeZero.ne (p : ℤ_[p]))
    ((mulP_apply ψ a).symm.trans (h.trans (mulP_apply ψ b)))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem isEmbedding_mulP : IsEmbedding (mulP ψ).hom := by
  have hc : Continuous fun v : ℤ_[p] ↦ (mulP ψ).hom v :=
    (continuous_const.mul continuous_id).congr fun v ↦ (mulP_apply ψ v).symm
  exact (hc.isClosedEmbedding (injective_mulP ψ)).isEmbedding

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem exact_mulP_red : Function.Exact (mulP ψ).hom (red ψ).hom := by
  intro v
  constructor
  · intro hv
    have hv' : toFp (v : ℤ_[p]) = 0 := hv
    rw [← RingHom.mem_ker, ker_toFp, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton'] at hv'
    obtain ⟨a, ha⟩ := hv'
    exact ⟨a, (mulP_apply ψ a).trans ((mul_comm _ _).trans ha)⟩
  · rintro ⟨a, rfl⟩
    change toFp ((mulP ψ).hom a) = 0
    rw [congrArg toFp (mulP_apply ψ a), map_mul, toFp_p, zero_mul]

/-- A continuous family of sections of the reduction `ℤ_p(ψ) → 𝔽_p(ψ)`, equivariant in the sense
of `TauCeti.ContinuousCohomology.cochainsMap_id_f_surjective_of_section`:
`σ(h, z) = ψ(h) · s(ψ(h)⁻¹ z)` for the set-theoretic section `s` of `ℤ_p → 𝔽_p`. -/
def sect (hψ : Continuous ψ) : C(G × Fp p, ℤ_[p]) where
  toFun q := (ψ q.1 : ℤ_[p]) * liftFp (redChar ψ q.1⁻¹ * q.2)
  continuous_toFun := by
    refine continuous_prod_of_discrete_right.2 fun z ↦ ?_
    have h1 : Continuous fun h : G ↦ (ψ h : ℤ_[p]) := Units.continuous_val.comp hψ
    have h2 : Continuous fun h : G ↦ liftFp (redChar ψ h⁻¹ * z) :=
      (continuous_of_discreteTopology (f := fun c : Fp p ↦ liftFp (c * z))).comp
        ((continuous_redChar ψ hψ).comp continuous_inv)
    exact h1.mul h2

theorem red_sect (hψ : Continuous ψ) (h : G) (z : (redRep ψ).V) :
    (red ψ).hom (sect ψ hψ (h, z)) = z := by
  change toFp ((ψ h : ℤ_[p]) * liftFp (redChar ψ h⁻¹ * z)) = z
  rw [map_mul, toFp_liftFp]
  change redChar ψ h * (redChar ψ h⁻¹ * z) = z
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

theorem sect_equivariant (hψ : Continuous ψ) (k h : G) (z : (redRep ψ).V) :
    (Xℤ).ρ k (sect ψ hψ (h, z)) = sect ψ hψ (k * h, (redRep ψ).ρ k z) := by
  change (ψ k : ℤ_[p]) * ((ψ h : ℤ_[p]) * liftFp (redChar ψ h⁻¹ * z)) =
    (ψ (k * h) : ℤ_[p]) * liftFp (redChar ψ (k * h)⁻¹ * (redChar ψ k * z))
  have : redChar ψ (k * h)⁻¹ * (redChar ψ k * z) = redChar ψ h⁻¹ * z := by
    rw [← mul_assoc, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  rw [this, map_mul, Units.val_mul, mul_assoc]

/-- **A class of `Hⁱ(G, ℤ_p(ψ))` that vanishes in `Hⁱ(G, 𝔽_p(ψ))` is divisible by `p`.** -/
theorem exists_smul_eq_of_map_red_eq_zero [LocallyCompactSpace G] (hψ : Continuous ψ) (i : ℕ)
    (x : continuousCohomology i Xℤ)
    (hx : (ContinuousCohomology.map (X := Xℤ) (ContinuousMonoidHom.id G) (red ψ) i).hom x = 0) :
    ∃ y, (p : ℤ) • y = x :=
  exists_smul_eq_of_map_eq_zero (X := Xℤ) (Z := redRep ψ) (mulP ψ) p (red ψ) (fun _ ↦ rfl)
    (isEmbedding_mulP ψ)
    (exact_mulP_red ψ) (sect ψ hψ) (red_sect ψ hψ) (sect_equivariant ψ hψ) i x hx

/-- **`Hⁱ(G, ℤ_p(ψ)) / p` is finite when `Hⁱ(G, 𝔽_p(ψ))` is.** -/
theorem finite_quotient_of_finite [LocallyCompactSpace G] (hψ : Continuous ψ) (i : ℕ)
    (hZ : Finite (continuousCohomology i (redRep ψ))) :
    Finite (continuousCohomology i (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G)) ⧸
      (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p]
        (continuousCohomology i (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G))))) := by
  set H := continuousCohomology i (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G))
  let e : continuousCohomology i Xℤ ≃+ H :=
    TauCeti.ContCohomology.restrictScalarsIntEquiv (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G)) i
  let r := (ContinuousCohomology.map (X := Xℤ) (ContinuousMonoidHom.id G) (red ψ) i).hom
  let F : Set.range r → H ⧸ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] H) :=
    fun c ↦ Submodule.mkQ _ (e c.2.choose)
  refine Finite.of_surjective F fun q ↦ ?_
  obtain ⟨h, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨a, rfl⟩ := e.surjective h
  refine ⟨⟨r a, a, rfl⟩, ?_⟩
  have hc := (⟨r a, a, rfl⟩ : Set.range r).2.choose_spec
  obtain ⟨y, hy⟩ := exists_smul_eq_of_map_red_eq_zero ψ hψ i
    ((⟨r a, a, rfl⟩ : Set.range r).2.choose - a) (by rw [map_sub, hc, sub_self])
  change Submodule.mkQ _ (e (⟨r a, a, rfl⟩ : Set.range r).2.choose) = Submodule.mkQ _ (e a)
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub, ← hy,
    map_zsmul, ← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_natCast]
  exact Submodule.smul_mem_smul p_mem_maximalIdeal Submodule.mem_top

/-- **`Hⁱ(G, 𝔽_p(ψ))` is finite in positive degree** for `G` with finite `p`-primary cohomology:
`HasFinitePCohomology` applies to the open subgroup `G` itself, and restriction to it is injective.
-/
theorem finite_continuousCohomology_redRep [LocallyCompactSpace G]
    (hG : PartI.HasFinitePCohomology p G) (hψ : Continuous ψ) (n : ℕ) :
    Finite (continuousCohomology (n + 1) (redRep ψ)) := by
  obtain ⟨b, hb⟩ := hG
  let U : OpenSubgroup G := ⊤
  have hidx : U.toSubgroup.index = 1 := Subgroup.index_top
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : DiscreteTopology (TopRep.res (U.toSubgroup.subtype : U.toSubgroup →* G) (redRep ψ)).V :=
    inferInstanceAs (DiscreteTopology (Fp p))
  have hM : IsFiniteDiscreteRep (TopRep.res (U.toSubgroup.subtype : U.toSubgroup →* G)
      (redRep ψ)) :=
    { finite := inferInstanceAs (Finite (ZMod p))
      discrete := inferInstanceAs (DiscreteTopology (Fp p))
      continuous_action := by
        refine continuous_prod_of_discrete_right.2 fun z ↦ ?_
        change Continuous fun a : U.toSubgroup ↦ redChar ψ (a : G) * (z : Fp p)
        exact (continuous_of_discreteTopology (f := fun c : Fp p ↦ c * (z : Fp p))).comp
          ((continuous_redChar ψ hψ).comp continuous_subtype_val) }
  have hfin := (hb U _ hM ⟨1, by rw [pow_one]; exact Nat.card_zmod p⟩ (n + 1)).1
  have : U.toSubgroup.FiniteIndex := ⟨by rw [hidx]; exact one_ne_zero⟩
  refine Finite.of_injective (TauCeti.ContinuousCohomology.res U.toSubgroup (redRep ψ) (n + 1)).hom
    fun x y hxy ↦ ?_
  have h := TauCeti.ContinuousCohomology.index_nsmul_eq_zero_of_res_eq_zero (X := redRep ψ)
    U.isOpen (x := x - y) (by rw [map_sub, hxy, sub_self])
  rwa [hidx, one_smul, sub_eq_zero] at h

/-- `H⁰(G, ℤ_p(ψ)) ⊆ ℤ_p` is finitely generated, `ℤ_p` being noetherian. -/
theorem finite_continuousCohomology_zero :
    Module.Finite ℤ_[p] (continuousCohomology 0 (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G))) := by
  let e := (ContinuousCohomology.zeroIso
    (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G))).toContinuousLinearEquiv
  have : IsNoetherian ℤ_[p] (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G)).V :=
    inferInstanceAs (IsNoetherian ℤ_[p] ℤ_[p])
  have : Module.Finite ℤ_[p] (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G)).ρ.invariants :=
    Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
  exact Module.Finite.equiv e.symm.toLinearEquiv

end Twist

/-- **Integral cohomology with coefficients in a twist is finitely generated.** For a profinite
group `G` with finite `p`-primary cohomology on its open subgroups and a continuous character
`ψ : G → ℤ_p^×`, `Hⁱ(G, ℤ_p(ψ))` is a finitely generated `ℤ_p`-module (J. Tate, *Relations between
`K₂` and Galois cohomology*, Invent. Math. 36 (1976), Proposition 2.2; NSW, *Cohomology of Number
Fields*, 2nd ed., Corollary 2.7.6). -/
theorem finite_continuousCohomology_twistRep_of_hasFinitePCohomology {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hG : PartI.HasFinitePCohomology p G) (ψ : G →* ℤ_[p]ˣ) (hψ : Continuous ψ) (i : ℕ) :
    Module.Finite ℤ_[p] (continuousCohomology i (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G))) := by
  rcases i with _ | n
  · exact finite_continuousCohomology_zero ψ
  · have hX : IsPadicTop p (twistRep ψ (trivialRep ℤ_[p] ℤ_[p] G)).V := isPadicTop_padicInt
    have := isPrecomplete_homogeneousCochains _ hX n
    have := isHausdorff_homogeneousCochains _ hX (n + 1)
    exact finite_homology_of_finite_quotient (K := TopRep.homogeneousCochains _) (i := n + 1)
      (j := n) (by simp) (finite_quotient_of_finite ψ hψ (n + 1)
        (finite_continuousCohomology_redRep ψ hG hψ n))

end SectionConjecture.Standard.PadicCochains
