import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.Standard.GeometricPi1SurfaceGroup
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization

/-!
# Chevalley–Weil for the geometric pro-`p` fundamental group

A standard result for item B11 of the Theorem 5.1 work list (#557, #829). In §5 of the draft
(`splitglobal.tex` l.92–102): "A geometric pro-`p` surface group of genus at least two has
trivial center. Otherwise a nontrivial central element survives in a finite quotient, acting
trivially on the rational first homology of the open kernel. But this homology contains the
regular representation."

For an open normal subgroup `U` of `Δ = GeomProP K F p`, the finite group `Δ ⧸ U` acts on the
topological abelianization `U^ab` by conjugation. This is TauCeti's instance
`TopologicalAbelianization.instMulDistribMulActionQuotient`, with `(g : Δ ⧸ U) • [u] = [g u g⁻¹]`
(`TopologicalAbelianization.mk_smul_mk`). `U^ab` is the first homology with `ℤ_p` coefficients
of the étale cover of `X_{K̄}` with group `Δ ⧸ U`. For a curve of genus `g ≥ 1` the
Chevalley–Weil formula `ℚ_p ⊗ U^ab ≅ ℚ_p² ⊕ ℚ_p[Δ ⧸ U]^{2g−2}` holds.
`exists_linearIndependent_smul_geomProP` states its consequence that `U^ab` contains a free
`ℤ[Δ ⧸ U]`-module of rank `2g − 2`. For `g ≥ 2` it contains the regular representation, and so
`Δ` has trivial centre (`center_geomProP_eq_bot`).

It is deduced from the Chevalley–Weil formula for the surface group `Γ_g`
(`exists_linearIndependent_conj_surfaceGroup`) and from `Δ_X ≅ Γ̂_g`
(`nonempty_continuousMulEquiv_completion_surfaceGroup`). Then `Δ` is the pro-`p` completion of
`Γ_g` along `φ : Γ_g → Δ`, and for `N = φ⁻¹ U` the kernel of `N^ab → U^ab` is torsion: an
element of `N^ab` outside `p^k N^ab` survives in `U ⧸ V`, for `V` open normal in `Δ` with
`φ⁻¹ V = N^{p^k} [N, N]`.
-/

namespace SectionConjecture.Standard

open TopologicalAbelianization
open scoped commutatorElement

section Completion

open ProfiniteGrp.ProfiniteCompletion in
/-- A normal subgroup of index `p ^ n` of `G` is the preimage of an open normal subgroup `W` of
the profinite completion, and `x ^ p ^ n ∈ W` for every `x`. -/
private theorem exists_open_comap_etaFn {G : Type} [Group G] {p : ℕ} [hp : Fact p.Prime]
    (M : Subgroup G) [M.Normal] {n : ℕ} (hM : M.index = p ^ n) :
    ∃ W : Subgroup (completion (GrpCat.of G)), W.Normal ∧
      IsOpen (W : Set (completion (GrpCat.of G))) ∧
      (∀ x, x ^ p ^ n ∈ W) ∧ ∀ g : G, etaFn (GrpCat.of G) g ∈ W ↔ g ∈ M := by
  have : M.FiniteIndex := ⟨by rw [hM]; exact pow_ne_zero _ hp.out.ne_zero⟩
  let m : FiniteIndexNormalSubgroup (GrpCat.of G) := { toSubgroup := M }
  let π : completion (GrpCat.of G) →* G ⧸ M :=
    { toFun := fun x ↦ x.val m
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hπ : Continuous (fun x : completion (GrpCat.of G) ↦ x.val m) :=
    (continuous_apply m).comp continuous_subtype_val
  refine ⟨π.ker, inferInstance, ?_, fun x ↦ ?_, fun g ↦ ?_⟩
  · have : DiscreteTopology ((diagram (GrpCat.of G)).obj m) := ⟨rfl⟩
    exact (isOpen_discrete {(1 : (diagram (GrpCat.of G)).obj m)}).preimage hπ
  · rw [MonoidHom.mem_ker, map_pow, ← hM, Subgroup.index, pow_card_eq_one']
  · exact QuotientGroup.eq_one_iff g

end Completion

section Comparison

variable {Γ Δ : Type*} [Group Γ] [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ]

/-- The map `N^ab → U^ab` induced by `φ : Γ → Δ`, for `N = φ⁻¹ U`. -/
private noncomputable def abMap (φ : Γ →* Δ) (U : Subgroup Δ) [U.Normal] :
    Abelianization (U.comap φ) →* TopologicalAbelianization U :=
  Abelianization.lift ((QuotientGroup.mk' _).comp (φ.subgroupComap U))

private theorem abMap_of (φ : Γ →* Δ) (U : Subgroup Δ) [U.Normal] (n : U.comap φ) :
    abMap φ U (Abelianization.of n) = ((⟨φ n, n.2⟩ : U) : TopologicalAbelianization U) :=
  rfl

/-- An element of infinite order of a finitely generated abelian group is not divisible by
every power of `p`. -/
private theorem exists_forall_pow_smul_ne {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {a : A} (ha : a ∉ Submodule.torsion ℤ A) {p : ℕ} (hp : 1 < p) :
    ∃ k : ℕ, ∀ y : A, (p ^ k : ℤ) • y ≠ a := by
  let b := Module.Free.chooseBasis ℤ (A ⧸ Submodule.torsion ℤ A)
  have ha' : (Submodule.Quotient.mk a : A ⧸ Submodule.torsion ℤ A) ≠ 0 := by
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨i, hi⟩ : ∃ i, b.repr (Submodule.Quotient.mk a) i ≠ 0 := by
    by_contra! h
    exact ha' (b.repr.injective (Finsupp.ext fun i ↦ by rw [h i, map_zero, Finsupp.zero_apply]))
  refine ⟨(b.repr (Submodule.Quotient.mk a) i).natAbs, fun y hy ↦ ?_⟩
  have key : b.repr (Submodule.Quotient.mk
      (((p : ℤ) ^ (b.repr (Submodule.Quotient.mk a) i).natAbs) • y)) i =
      (p : ℤ) ^ (b.repr (Submodule.Quotient.mk a) i).natAbs *
        b.repr (Submodule.Quotient.mk y) i := by
    rw [Submodule.Quotient.mk_smul, map_smul]; rfl
  rw [hy] at key
  have h1 := Int.natAbs_dvd_natAbs.mpr (Dvd.intro _ key.symm)
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) h1
  exact absurd h2 (not_le.mpr (Nat.lt_pow_self hp))

/-- If `φ : Γ → Δ` has dense range and every normal subgroup of `p`-power index of `Γ` is the
preimage of an open normal subgroup of `Δ`, then for `U` open normal in `Δ` with `N = φ⁻¹ U` of
`p`-power index, the kernel of `N^ab → U^ab` is torsion. -/
private theorem isOfFinOrder_of_abMap_eq_one [Group.FG Γ] {p : ℕ} [hp : Fact p.Prime]
    (φ : Γ →* Δ) (hφ : DenseRange φ)
    (hφM : ∀ M : Subgroup Γ, M.Normal → (∃ n, M.index = p ^ n) →
      ∃ V : Subgroup Δ, V.Normal ∧ IsOpen (V : Set Δ) ∧ V.comap φ = M)
    (U : Subgroup Δ) [U.Normal] (hU : IsOpen (U : Set Δ)) {n : ℕ}
    (hUp : (U.comap φ).index = p ^ n) (a : Abelianization (U.comap φ))
    (ha : abMap φ U a = 1) : IsOfFinOrder a := by
  have : (U.comap φ).FiniteIndex := ⟨by rw [hUp]; exact pow_ne_zero _ hp.out.ne_zero⟩
  have : Group.FG (Abelianization (U.comap φ)) :=
    inferInstanceAs (Group.FG (U.comap φ ⧸ commutator (U.comap φ)))
  have : Module.Finite ℤ (Additive (Abelianization (U.comap φ))) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  by_contra hfin
  have ha' : Additive.ofMul a ∉ Submodule.torsion ℤ (Additive (Abelianization (U.comap φ))) := by
    rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int, AddCommGroup.mem_torsion,
      isOfFinAddOrder_ofMul_iff]
    exact hfin
  obtain ⟨k, hk⟩ := exists_forall_pow_smul_ne ha' hp.out.one_lt
  -- `M = N^{p^k} [N, N]`, the kernel of `N → N^ab / p^k N^ab`.
  let A := Additive (Abelianization (U.comap φ))
  let P : Submodule ℤ A := LinearMap.range ((p ^ k : ℤ) • LinearMap.id)
  have hP : ∀ z : A, z ∈ P ↔ ∃ y : A, (p ^ k : ℤ) • y = z := fun z ↦ by
    rw [LinearMap.mem_range]; simp only [LinearMap.smul_apply, LinearMap.id_apply]
  let ψ : (U.comap φ) →* Multiplicative (A ⧸ P) :=
    (AddMonoidHom.toMultiplicative P.mkQ.toAddMonoidHom).comp Abelianization.of
  have hψ : ∀ x : (U.comap φ), ψ x = 1 ↔ Additive.ofMul (Abelianization.of x) ∈ P := fun x ↦ by
    change Multiplicative.ofAdd (Submodule.Quotient.mk _) = 1 ↔ _
    rw [ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  have hconj : ∀ (g : Γ) (x : (U.comap φ)), ψ x = 1 → ψ (MulAut.conjNormal g x) = 1 := by
    intro g x hx
    rw [hψ] at hx ⊢
    obtain ⟨y, hy⟩ := (hP _).mp hx
    let F' : A →+ A := (Abelianization.map (MulAut.conjNormal g).toMonoidHom).toAdditive
    refine (hP _).mpr ⟨F' y, ?_⟩
    rw [← map_zsmul, hy]
    change Additive.ofMul (Abelianization.map _ (Abelianization.of x)) = _
    rw [Abelianization.map_of]
    rfl
  let M : Subgroup Γ := ψ.ker.map (U.comap φ).subtype
  have hMN : M ≤ (U.comap φ) := Subgroup.map_subtype_le _
  have hmemM : ∀ x : (U.comap φ), (x : Γ) ∈ M ↔ ψ x = 1 := fun x ↦
    (Subgroup.mem_map_iff_mem (U.comap φ).subtype_injective).trans MonoidHom.mem_ker
  have hMnormal : M.Normal := ⟨fun c hc g ↦ by
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hc
    have := hconj g x hx
    rw [← hmemM, MulAut.conjNormal_apply] at this
    exact this⟩
  have htors : ∀ z : A ⧸ P, (p ^ k : ℤ) • z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective P z
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact (hP _).mpr ⟨w, rfl⟩
  have : Finite (A ⧸ P) := Module.finite_of_fg_torsion _ fun z ↦
    ⟨⟨(p ^ k : ℤ), mem_nonZeroDivisors_of_ne_zero
      (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))⟩, htors z⟩
  have hpg : IsPGroup p (Multiplicative (A ⧸ P)) := fun q ↦ ⟨k, by
    rw [← ofAdd_toAdd q, ← ofAdd_nsmul, ← natCast_zsmul, Nat.cast_pow, htors, ofAdd_zero]⟩
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hpg
  have hψsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective P (Multiplicative.toAdd q)
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
    refine ⟨x, ?_⟩
    change Multiplicative.ofAdd (P.mkQ (Additive.ofMul (Abelianization.of x))) = q
    rw [show Abelianization.of x = Additive.toMul z from hx, ofMul_toMul, hz, ofAdd_toAdd]
  have hMidx : M.index = p ^ (j + n) := by
    rw [← Subgroup.relIndex_mul_index hMN, hUp, pow_add, Subgroup.relIndex]
    congr 1
    rw [← Subgroup.comap_subtype,
      Subgroup.comap_map_eq_self_of_injective (U.comap φ).subtype_injective,
      Subgroup.index_ker, MonoidHom.range_eq_top.mpr hψsurj, Subgroup.card_top, hj]
  obtain ⟨V, hVn, hVo, hVM⟩ := hφM M hMnormal ⟨_, hMidx⟩
  have hWo : IsOpen ((V ⊓ U : Subgroup Δ) : Set Δ) := by
    rw [Subgroup.coe_inf]; exact hVo.inter hU
  have hW : ∀ u ∈ U, ∃ c : Γ, c ∈ (U.comap φ) ∧
      (QuotientGroup.mk (φ c) : Δ ⧸ (V ⊓ U)) = QuotientGroup.mk u := by
    intro u hu
    obtain ⟨c, hc⟩ := hφ.exists_mem_open (hWo.smul u)
      ⟨u, Set.mem_smul_set.mpr ⟨1, (V ⊓ U).one_mem, mul_one u⟩⟩
    obtain ⟨w, hw, hcw⟩ := Set.mem_smul_set.mp hc
    refine ⟨c, ?_, ?_⟩
    · change φ c ∈ U
      rw [← hcw, smul_eq_mul]
      exact U.mul_mem hu (Subgroup.mem_inf.mp hw).2
    · rw [QuotientGroup.eq, ← hcw, smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact inv_mem hw
  have hcomm : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ⁅u₁, u₂⁆ ∈ V ⊓ U := by
    intro u₁ h₁ u₂ h₂
    obtain ⟨c₁, hc₁, e₁⟩ := hW u₁ h₁
    obtain ⟨c₂, hc₂, e₂⟩ := hW u₂ h₂
    have hc : ⁅c₁, c₂⁆ ∈ M := by
      have := (hmemM ⁅(⟨c₁, hc₁⟩ : U.comap φ), ⟨c₂, hc₂⟩⁆).mpr (by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm])
      have hco : ((⁅(⟨c₁, hc₁⟩ : U.comap φ), ⟨c₂, hc₂⟩⁆ : U.comap φ) : Γ) = ⁅c₁, c₂⁆ := by
        simp [commutatorElement_def]
      rwa [hco] at this
    have hφc : φ ⁅c₁, c₂⁆ ∈ V ⊓ U := by
      rw [← hVM] at hc
      exact ⟨hc, hMN (hVM ▸ hc)⟩
    rw [← QuotientGroup.eq_one_iff]
    rw [← QuotientGroup.eq_one_iff] at hφc
    rw [← hφc]
    simp only [commutatorElement_def, map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      e₁, e₂]
  let W' : Subgroup U := (V ⊓ U).subgroupOf U
  have hW'closed : IsClosed (W' : Set U) := by
    refine Subgroup.isClosed_of_isOpen W' ?_
    rw [Subgroup.coe_subgroupOf]
    exact hWo.preimage continuous_subtype_val
  have hcommW' : commutator U ≤ W' := by
    rw [commutator_def, Subgroup.commutator_le]
    rintro x - y -
    have hco : ((⁅x, y⁆ : U) : Δ) = ⁅(x : Δ), (y : Δ)⁆ := by simp [commutatorElement_def]
    exact Subgroup.mem_subgroupOf.mpr (by rw [hco]; exact hcomm x x.2 y y.2)
  have hclW' : (commutator U).topologicalClosure ≤ W' :=
    Subgroup.topologicalClosure_minimal _ hcommW' hW'closed
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  have ha2 : ((⟨φ x, x.2⟩ : U) : TopologicalAbelianization U) = 1 := ha
  rw [QuotientGroup.eq_one_iff] at ha2
  have h1 : φ x ∈ V ⊓ U := Subgroup.mem_subgroupOf.mp (hclW' ha2)
  have h2 : (x : Γ) ∈ M := by rw [← hVM]; exact (Subgroup.mem_inf.mp h1).1
  rw [hmemM, hψ] at h2
  obtain ⟨y, hy⟩ := (hP _).mp h2
  exact hk y hy

/-- A homomorphism of abelian groups with torsion kernel preserves `ℤ`-linear independence. -/
private theorem linearIndependent_comp_of_isOfFinAddOrder {ι M M' : Type*} [AddCommGroup M]
    [AddCommGroup M'] (F : M →+ M') (hF : ∀ y, F y = 0 → IsOfFinAddOrder y) {v : ι → M}
    (hv : LinearIndependent ℤ v) : LinearIndependent ℤ (F ∘ v) := by
  refine hv.map (f := F.toIntLinearMap) ?_
  rw [Submodule.disjoint_def]
  intro y hy hyk
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  obtain ⟨m, hm, hmy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hF _ (LinearMap.mem_ker.mp hyk))
  rw [← Finsupp.linearCombination_apply, ← map_nsmul] at hmy
  have hc : m • c = 0 := linearIndependent_iff.mp hv _ hmy
  have : c = 0 := by
    refine Finsupp.ext fun i ↦ ?_
    have := DFunLike.congr_fun hc i
    rw [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, smul_eq_zero] at this
    rw [Finsupp.zero_apply]
    exact this.resolve_left hm.ne'
  simp [this]

end Comparison

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

/-- `Δ` is the pro-`p` completion of the surface group: a homomorphism `Γ_g → Δ` with dense
range for which every normal subgroup of `p`-power index of `Γ_g` is the preimage of an open
normal subgroup of `Δ`. -/
private theorem exists_denseRange_geomProP (hF : IsCurveFunctionField K F) (p : ℕ)
    [Fact p.Prime] :
    ∃ φ : SurfaceGroup (genus K F) →* GeomProP K F p, DenseRange φ ∧
      ∀ M : Subgroup (SurfaceGroup (genus K F)), M.Normal → (∃ n, M.index = p ^ n) →
        ∃ V : Subgroup (GeomProP K F p), V.Normal ∧ IsOpen (V : Set (GeomProP K F p)) ∧
          V.comap φ = M := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_completion_surfaceGroup hF
  let η := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (SurfaceGroup (genus K F)))).hom
  let q : (pi1Res K F).ker →* GeomProP K F p := QuotientGroup.mk' (TauCeti.proPKernel p _)
  have hq : Continuous q := continuous_geomProPMk K F p
  have hqs : Function.Surjective q := geomProPMk_surjective K F p
  refine ⟨q.comp (e.symm.toMulEquiv.toMonoidHom.comp η), ?_, ?_⟩
  · exact (hqs.comp e.symm.surjective).denseRange.comp
      (ProfiniteGrp.ProfiniteCompletion.denseRange _) (hq.comp e.symm.continuous)
  rintro M hM ⟨n, hn⟩
  obtain ⟨W, hWn, hWo, hWp, hWM⟩ := exists_open_comap_etaFn M hn
  let V' : Subgroup (pi1Res K F).ker := W.comap e.toMulEquiv.toMonoidHom
  have hV'o : IsOpen (V' : Set (pi1Res K F).ker) := hWo.preimage e.continuous
  have : V'.Normal := hWn.comap _
  have hle : TauCeti.proPKernel p (pi1Res K F).ker ≤ V' :=
    TauCeti.proPKernel_le (U := { toSubgroup := V', isOpen' := hV'o }) fun r ↦
      QuotientGroup.induction_on r fun y ↦ ⟨n, by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        change e (y ^ p ^ n) ∈ W
        rw [map_pow]
        exact hWp _⟩
  refine ⟨V'.map q, hWn.comap _ |>.map q hqs, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact QuotientGroup.isOpenMap_coe _ hV'o
  ext g
  have hqV : (V'.map q).comap q = V' := by
    rw [Subgroup.comap_map_eq, sup_eq_left]
    exact (QuotientGroup.ker_mk' (TauCeti.proPKernel p _)).le.trans hle
  change q (e.symm (η g)) ∈ V'.map q ↔ g ∈ M
  rw [← Subgroup.mem_comap, hqV]
  change e (e.symm (η g)) ∈ W ↔ g ∈ M
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact hWM g

/-- **Standard result.** Chevalley–Weil for the geometric pro-`p` fundamental group. Let `F/K`
be the function field of a curve `X` of genus `g` over a field of characteristic zero, `p` a
prime and `Δ = GeomProP K F p` the maximal pro-`p` quotient of `Δ_X = π₁(X_{K̄})`. Let `U` be an
open normal subgroup of `Δ`, and let `Δ ⧸ U` act on `U^ab` by conjugation. Then there are
`x₁, …, x_{2g−2} ∈ U^ab` (none if `g ≤ 1`) whose translates `γ • xᵢ`, `γ ∈ Δ ⧸ U`, are linearly
independent over `ℤ`: `U^ab` contains a free `ℤ[Δ ⧸ U]`-module of rank `2g − 2`. So for `g ≥ 2`
the representation of `Δ ⧸ U` on `ℚ_p ⊗ U^ab` contains the regular representation.

For `g ≥ 1` this follows from the Chevalley–Weil formula
`ℚ_p ⊗ U^ab ≅ ℚ_p² ⊕ ℚ_p[Δ ⧸ U]^{2g−2}`: take for the `xᵢ` the generators of the regular
summands, multiplied by a power of `p` so that they lie in the lattice `U^ab` (which is torsion
free). The formula comes from the topological one.
* For a finite group `G` acting freely by automorphisms on a compact Riemann surface `Y` whose
  quotient has genus `g ≥ 1`, `H₁(Y, ℚ) ≅ ℚ² ⊕ ℚ[G]^{2g−2}`: `H₀` and `H₂` are trivial
  representations, and by the Lefschetz fixed point formula the character of `H₀ − H₁ + H₂` is
  `2 − 2g` times the regular character. C. Chevalley and A. Weil, *Über das Verhalten der
  Integrale 1. Gattung bei Automorphismen des Funktionenkörpers*, Abh. Math. Sem. Hamburg 10
  (1934), 358–361. For the surface group `Γ` of genus `g` and `N ◁ Γ` of finite index this says
  `ℚ ⊗ N^ab ≅ ℚ² ⊕ ℚ[Γ ⧸ N]^{2g−2}`. W. Gaschütz, *Über modulare Darstellungen endlicher
  Gruppen, die von freien Gruppen induziert werden*, Math. Z. 60 (1954), 274–286, proves the
  analogue for free groups; the surface-group version is classical.
* `Δ_X` is the profinite completion of `Γ`: A. Grothendieck, SGA 1, Exposé X, Corollaire 3.10
  (the fundamental group of a curve is the completion of a surface group). So `Δ` is the
  pro-`p` completion `Γ^(p)`, and `U` is the closure of the preimage `N` of `U` in `Γ`, a normal
  subgroup of `p`-power index with `Γ ⧸ N = Δ ⧸ U`.
* For `N ◁ Γ` of `p`-power index, the closure of `N` in `Γ^(p)` is `N^(p)` (a normal subgroup of
  `p`-power index of `N` contains one of `Γ`), and `(N^(p))^ab = N^ab ⊗ ℤ_p`, as `N^ab` is
  finitely generated. So `U^ab = N^ab ⊗ ℤ_p` as a module over `Γ ⧸ N = Δ ⧸ U`.

Searched Mathlib, TauCeti, openai/math (also `preprints/`), the other dependencies about
fundamental groups (`pi1`, `tempered-fundamental-groups`, `orbicurve-cores`, `belyi`, `iut`) and
this project for surface groups, Demushkin groups, Chevalley–Weil, Gaschütz's theorem and
regular representations. TauCeti has Demushkin groups and their open subgroups
(`TauCeti.IsDemushkin.openSubgroup`, `TauCeti.IsDemushkin.demushkinRank_openSubgroup`), the
relation module of a presentation (`TauCeti.MonoidAlgebra.relationModule`) and the action of
`Δ ⧸ U` on `U^ab` used here, but not the structure of `U^ab` as a module. No dependency has
surface groups or relates étale fundamental groups of curves to them. -/
theorem exists_linearIndependent_smul_geomProP (hF : IsCurveFunctionField K F) (p : ℕ)
    [Fact p.Prime] (U : Subgroup (GeomProP K F p)) [U.Normal]
    (hU : IsOpen (U : Set (GeomProP K F p))) :
    ∃ x : Fin (2 * genus K F - 2) → TopologicalAbelianization U,
      LinearIndependent ℤ fun i : Fin (2 * genus K F - 2) × (GeomProP K F p ⧸ U) ↦
        Additive.ofMul (i.2 • x i.1) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨φ, hφ, hφM⟩ := exists_denseRange_geomProP hF p
  set N := U.comap φ
  let e : SurfaceGroup (genus K F) ⧸ N →* GeomProP K F p ⧸ U := QuotientGroup.map N U φ le_rfl
  have he : Function.Bijective e := by
    constructor
    · refine (injective_iff_map_eq_one e).mpr fun a ha ↦ ?_
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective a
      rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at ha
      exact (QuotientGroup.eq_one_iff c).mpr ha
    · intro δ
      obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective δ
      obtain ⟨c, hc⟩ := hφ.exists_mem_open (hU.smul δ)
        ⟨δ, Set.mem_smul_set.mpr ⟨1, U.one_mem, mul_one δ⟩⟩
      obtain ⟨u, hu, hcu⟩ := Set.mem_smul_set.mp hc
      refine ⟨QuotientGroup.mk c, ?_⟩
      rw [QuotientGroup.map_mk, QuotientGroup.eq, ← hcu, smul_eq_mul, mul_inv_rev, mul_assoc,
        inv_mul_cancel, mul_one]
      exact inv_mem hu
  have : Finite (GeomProP K F p ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp
    (isProP_geomProP K F p { toSubgroup := U, isOpen' := hU })
  have hNidx : N.index = p ^ n := by
    rw [Subgroup.index, Nat.card_congr (Equiv.ofBijective e he), hn]
  have : N.FiniteIndex := ⟨by rw [hNidx]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Group.FG (SurfaceGroup (genus K F)) :=
    inferInstanceAs (Group.FG (FreeGroup _ ⧸ Subgroup.normalClosure _))
  obtain ⟨x, hx⟩ := exists_linearIndependent_conj_surfaceGroup (genus K F) N
  refine ⟨fun i ↦ ((⟨φ (x i), (x i).2⟩ : U) : TopologicalAbelianization U), ?_⟩
  refine (linearIndependent_equiv ((Equiv.refl _).prodCongr (Equiv.ofBijective e he))).mp ?_
  convert linearIndependent_comp_of_isOfFinAddOrder (abMap φ U).toAdditive (fun y hy ↦
    isOfFinAddOrder_ofMul_iff.mpr
      (isOfFinOrder_of_abMap_eq_one φ hφ hφM U hU hNidx (Additive.toMul y) hy)) hx using 1
  funext ⟨i, γ⟩
  have hγ : e γ = ((φ (Quotient.out γ) : GeomProP K F p) : GeomProP K F p ⧸ U) := by
    conv_lhs => rw [← QuotientGroup.out_eq' γ]
    rfl
  change Additive.ofMul (e γ • _) = Additive.ofMul (abMap φ U (Abelianization.of _))
  rw [hγ, mk_smul_mk, abMap_of]
  congr 2
  ext
  simp [MulAut.conjNormal_apply]

end SectionConjecture.Standard
