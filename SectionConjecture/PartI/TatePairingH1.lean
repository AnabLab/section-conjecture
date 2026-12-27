import SectionConjecture.PartI.AbelianCovers
import SectionConjecture.PartI.MetroClasses
import SectionConjecture.Standard.KernelH1Rep

/-!
# `H¹` with trivial action against a Tate module

Draft §5, splitglobal.tex l.340–342: "The middle piece is `H¹(L_{j,w}, V_p J_n)`". Let `D` act
trivially on `ℚ_p(χ)`, so that `H¹(D, ℚ_p(χ))` is the space of continuous homomorphisms
`D → ℚ_p`. Suppose that a compact group `E` maps onto `D` and onto the Tate module `T = T_p A` of a
group `A` with `A[p^n] ≅ (ℤ/p^n)^r`, so that the continuous homomorphisms `D → ℚ_p` are those
`E → ℚ_p` that factor through `T`. Then evaluation `P(c, θ δ) = c(β δ)` is a pairing
`H¹(D, ℚ_p(χ)) × T → ℚ_p` that is perfect after `⊗ ℚ_p`, since `T ≅ ℤ_p^r`, and equivariant for
conjugation (`exists_tatePairing_of_surjective`).

* `proPKernel_le_ker_tateModule`: a continuous homomorphism to a Tate module kills the pro-`p`
  kernel.
* `continuous_linearMap_tateModule`: `ℤ_p`-linear forms on a Tate module are continuous.
* `eq_one_of_forall_mem_abelianLevel`: a continuous homomorphism `Δ_X → ℚ_p` kills the
  intersection of the levels `Δ_n = abelianLevel K F p n`.
* `exists_tateModule_hom_of_algEquiv`: the map `Δ_X → T_p J_X(Ω)` to the Tate module of the
  Jacobian over an isomorphic copy `Ω` of `K̄`, with the properties that the pairing needs.
-/

namespace SectionConjecture

open CategoryTheory TauCeti Standard

section TateModule

variable {p : ℕ} {A : Type*} [AddCommGroup A]

/-- **A Tate module is pro-`p`**: a continuous homomorphism from a topological group to the Tate
module `T_p A` kills the pro-`p` kernel. Each projection to `A[p^n]` has open kernel, with a
quotient of exponent dividing `p^n`. -/
theorem proPKernel_le_ker_tateModule {G : Type*} [Group G] [TopologicalSpace G]
    (θ : G →* Multiplicative (TateModule p A)) (hθ : Continuous θ) : proPKernel p G ≤ θ.ker := by
  intro x hx
  have h (n : ℕ) : TateModule.proj n (θ x).toAdd = 0 := by
    let f : G →* Multiplicative (TateModuleLevel p A n) :=
      (AddMonoidHom.toMultiplicative (TateModule.proj n)).comp θ
    have hf : IsOpen (f.ker : Set G) :=
      ((TateModule.isLocallyConstant_proj n).comp_continuous
        (continuous_toAdd.comp hθ)).isOpen_fiber 0
    let V : OpenNormalSubgroup G := ⟨⟨f.ker, hf⟩, f.normal_ker⟩
    have hV : IsPGroup p (G ⧸ V.toSubgroup) := fun q ↦ by
      induction q using QuotientGroup.induction_on with
      | H y =>
        refine ⟨n, ?_⟩
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        change f (y ^ p ^ n) = 1
        rw [map_pow, ← ofAdd_toAdd (f y), ← ofAdd_nsmul, AddSubgroup.torsionBy.nsmul, ofAdd_zero]
    exact proPKernel_le hV hx
  exact TateModule.ext fun n ↦ (h n).trans (map_zero _).symm

variable [Fact p.Prime]

/-- **`ℤ_p`-linear forms on a Tate module are continuous.** The kernel of the projection to
`A[p^n]` is open and consists of the multiples of `p^n` (`TateModule.proj_eq_zero_iff`), which
a linear form sends to `p^n ℤ_p`. -/
theorem continuous_linearMap_tateModule (ℓ : TateModule p A →ₗ[ℤ_[p]] ℤ_[p]) : Continuous ℓ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  refine continuous_of_continuousAt_zero ℓ ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  have hopen : IsOpen {x : TateModule p A | TateModule.proj n x = 0} :=
    (TateModule.isLocallyConstant_proj n).isOpen_fiber 0
  filter_upwards [hopen.mem_nhds (map_zero (TateModule.proj (p := p) (A := A) n))] with x hx
  obtain ⟨y, rfl⟩ := (TateModule.proj_eq_zero_iff n x).mp hx
  rw [dist_zero_right, map_smul, smul_eq_mul, norm_mul, PadicInt.norm_p_pow]
  calc (p : ℝ) ^ (-(n : ℤ)) * ‖ℓ y‖ ≤ (p : ℝ) ^ (-(n : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
    _ = ((p : ℝ)⁻¹) ^ n := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
    _ < ε := hn

end TateModule

section AbelianLevel

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime]

/-- **Continuous homomorphisms `Δ_X → ℚ_p` factor through the Tate module.** A continuous
homomorphism `g : Δ_X → ℚ_p` kills every element lying in all the levels
`Δ_n = abelianLevel K F p n`. Its image is bounded, by `B` say, since `Δ_X` is compact. The
elements with `‖g‖ ≤ B p^{-n}` form an open, hence closed, subgroup, which contains the
commutators and the `p^n`-th powers of `Δ_X`, so it contains `Δ_n`. -/
theorem eq_one_of_forall_mem_abelianLevel [CharZero F]
    (g : (pi1Res K F).ker →* Multiplicative ℚ_[p]) (hg : Continuous g) {δ : (pi1Res K F).ker}
    (hδ : ∀ n, (δ : Pi1 K F) ∈ abelianLevel K F p n) : g δ = 1 := by
  have := compactSpace_ker_pi1Res K F
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x : (pi1Res K F).ker ↦ (g x).toAdd) (continuous_toAdd.comp hg).continuousOn
  have hB1 : (0 : ℝ) < max B 1 := lt_max_of_lt_right one_pos
  have hle (n : ℕ) : ‖(g δ).toAdd‖ ≤ max B 1 * ((p : ℝ)⁻¹) ^ n := by
    have hr : 0 < max B 1 * ((p : ℝ)⁻¹) ^ n := by positivity
    let W := IsUltrametricDist.closedBall_openAddSubgroup ℚ_[p] hr
    let S' : Subgroup (pi1Res K F).ker := (AddSubgroup.toSubgroup W.toAddSubgroup).comap g
    have hS'mem (x : (pi1Res K F).ker) :
        x ∈ S' ↔ ‖(g x).toAdd‖ ≤ max B 1 * ((p : ℝ)⁻¹) ^ n := by
      change (g x).toAdd ∈ Metric.closedBall (0 : ℚ_[p]) _ ↔ _
      rw [mem_closedBall_zero_iff]
    have hS'o : IsOpen (S' : Set (pi1Res K F).ker) :=
      W.isOpen.preimage (continuous_toAdd.comp hg)
    let S : Subgroup (Pi1 K F) := S'.map (pi1Res K F).ker.subtype
    have hS'c : IsClosed (S' : Set (pi1Res K F).ker) := Subgroup.isClosed_of_isOpen _ hS'o
    have hS : IsClosed (S : Set (Pi1 K F)) := by
      rw [Subgroup.coe_map]
      exact (isClosed_ker_pi1Res K F).isClosedEmbedding_subtypeVal.isClosedMap _ hS'c
    have hlev : abelianLevel K F p n ≤ S := by
      refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) hS
      · have h1 : (pi1Res K F).ker =
            (⊤ : Subgroup ↥(pi1Res K F).ker).map (pi1Res K F).ker.subtype := by
          rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
        rw [h1, ← Subgroup.map_commutator]
        refine Subgroup.map_mono ((Abelianization.commutator_subset_ker g).trans fun x hx ↦ ?_)
        rw [hS'mem, MonoidHom.mem_ker.mp hx, toAdd_one, norm_zero]
        exact hr.le
      · refine (Subgroup.closure_le S).mpr fun x hx ↦ ?_
        obtain ⟨_, ⟨y, hy, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
        obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
        refine ⟨⟨c * y * c⁻¹, (pi1Res K F).normal_ker.conj_mem y hy c⟩ ^ p ^ n, ?_, ?_⟩
        · rw [SetLike.mem_coe, hS'mem, map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow, norm_mul,
            Padic.norm_p_pow, zpow_neg, zpow_natCast, ← inv_pow, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hB _ trivial).trans (le_max_left _ _))
            (by positivity)
        · simp only [map_pow, Subgroup.coe_subtype, conj_pow]
    obtain ⟨y, hy, hyδ⟩ := hlev (hδ n)
    rw [show y = δ from Subtype.ext hyδ] at hy
    exact (hS'mem δ).mp hy
  have hlim : Filter.Tendsto (fun n : ℕ ↦ max B 1 * ((p : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hp)).const_mul (max B 1)
  have h0 : ‖(g δ).toAdd‖ ≤ 0 := ge_of_tendsto' hlim hle
  rw [← ofAdd_toAdd (g δ), norm_le_zero_iff.mp h0, ofAdd_zero]

/-- **The geometric abelianization over an isomorphic copy of `K̄`.** Let `F/K` be the function
field of a curve over a field of characteristic zero, and `τ : K̄ ≅ Ω` an isomorphism over `K`.
There is a continuous surjection `θ : Δ_X → T_p J_X(Ω)` such that:
* every continuous homomorphism `Δ_X → ℚ_p` kills `ker θ`;
* `σ(θ δ) = θ(γ δ γ⁻¹)` for `γ ∈ π₁(X)` and `σ ∈ Aut(Ω/K)` with `σ ∘ τ = τ ∘ γ|_{K̄}`.

This is `Standard.exists_geometricAbelianization_tateModule`, composed with the isomorphism
`T_p J_X(K̄) ≅ T_p J_X(Ω)` induced by `τ`. Its kernel is the intersection of the levels `Δ_n`, which
continuous homomorphisms to `ℚ_p` kill (`eq_one_of_forall_mem_abelianLevel`). -/
theorem exists_tateModule_hom_of_algEquiv [CharZero K] (hF : IsCurveFunctionField K F) {Ω : Type}
    [Field Ω] [Algebra K Ω] (τ : Kbar K F ≃ₐ[K] Ω) :
    ∃ θ : (pi1Res K F).ker →* Multiplicative (TateModule p (hF.jacobian.Point Ω)),
      Continuous θ ∧ Function.Surjective θ ∧
      (∀ g : (pi1Res K F).ker →* Multiplicative ℚ_[p], Continuous g → θ.ker ≤ g.ker) ∧
      ∀ (γ : Pi1 K F) (σ : Ω ≃ₐ[K] Ω), (∀ x, σ (τ x) = τ (pi1Res K F γ x)) → ∀ δ,
        TateModule.map (hF.jacobian.map σ.toAlgHom) (θ δ).toAdd =
          (θ (MulAut.conjNormal γ δ)).toAdd := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hab := Standard.exists_geometricAbelianization_tateModule hF p
  obtain ⟨θ₀, hθ₀c, hθ₀s, _hθ₀proj, hθ₀lev, hθ₀conj⟩ := hab
  have hmapc {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T]
      [Algebra K T] (g : S →ₐ[K] T) (f : R →ₐ[K] S) (x : TateModule p (hF.jacobian.Point R)) :
      TateModule.map (hF.jacobian.map g) (TateModule.map (hF.jacobian.map f) x) =
        TateModule.map (hF.jacobian.map (g.comp f)) x := by
    refine TateModule.ext fun n ↦ Subtype.ext ?_
    simp only [TateModule.proj_map, TateModule.levelMap_apply]
    exact (SAV.AbVar.map_comp _ g f _).symm
  have hmapid {R : Type} [CommRing R] [Algebra K R] (x : TateModule p (hF.jacobian.Point R)) :
      TateModule.map (hF.jacobian.map (AlgHom.id K R)) x = x := by
    refine TateModule.ext fun n ↦ Subtype.ext ?_
    simp only [TateModule.proj_map, TateModule.levelMap_apply]
    exact SAV.AbVar.map_id _ _
  have hττ : τ.symm.toAlgHom.comp τ.toAlgHom = AlgHom.id K (Kbar K F) :=
    AlgHom.ext fun a ↦ τ.symm_apply_apply a
  have hττ' : τ.toAlgHom.comp τ.symm.toAlgHom = AlgHom.id K Ω :=
    AlgHom.ext fun a ↦ τ.apply_symm_apply a
  let θ : (pi1Res K F).ker →* Multiplicative (TateModule p (hF.jacobian.Point Ω)) :=
    (AddMonoidHom.toMultiplicative (TateModule.map (hF.jacobian.map τ.toAlgHom))).comp θ₀
  have hθ (δ : (pi1Res K F).ker) :
      (θ δ).toAdd = TateModule.map (hF.jacobian.map τ.toAlgHom) (θ₀ δ).toAdd :=
    rfl
  refine ⟨θ, ?_, fun t ↦ ?_, fun g hg δ hδ ↦ ?_, fun γ σ hστ δ ↦ ?_⟩
  · exact continuous_ofAdd.comp ((TateModule.continuous_map _).comp (continuous_toAdd.comp hθ₀c))
  · obtain ⟨δ, hδ⟩ := hθ₀s
      (Multiplicative.ofAdd (TateModule.map (hF.jacobian.map τ.symm.toAlgHom) t.toAdd))
    refine ⟨δ, ?_⟩
    rw [← ofAdd_toAdd (θ δ), hθ, hδ, toAdd_ofAdd, hmapc, hττ', hmapid, ofAdd_toAdd]
  · -- `θ δ = 1` forces `θ₀ δ = 1`, so `δ` lies in every level
    have h1 : (θ δ).toAdd = 0 := by rw [MonoidHom.mem_ker.mp hδ, toAdd_one]
    rw [hθ] at h1
    have h' := hmapc τ.symm.toAlgHom τ.toAlgHom (θ₀ δ).toAdd
    rw [h1, map_zero, hττ, hmapid] at h'
    refine eq_one_of_forall_mem_abelianLevel g hg fun n ↦ (hθ₀lev n δ).mp ?_
    rw [← h', map_zero]
  · rw [hθ, hθ, hθ₀conj, hmapc, hmapc,
      show σ.toAlgHom.comp τ.toAlgHom = τ.toAlgHom.comp (pi1Res K F γ).toAlgHom from
        AlgHom.ext fun x ↦ hστ x]

end AbelianLevel

section Pairing

variable {p : ℕ} [Fact p.Prime]
  {D V E A : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [Group V] [TopologicalSpace V] [Group E] [TopologicalSpace E] [CompactSpace E] [AddCommGroup A]

/-- **The evaluation pairing of `H¹(D, ℚ_p(χ))` with a Tate module.** Let `j : D → V` be a
continuous homomorphism and `χ` a character of `V` trivial on `D`, so that
`H¹(D, ℚ_p(χ)) = Hom_cont(D, ℚ_p)`. Let `E` be a compact group with continuous surjections
`β : E → D` and `θ : E → T_p A`, where `A[p^n] ≅ (ℤ/p^n)^r`, such that `ker β ⊆ ker θ` and every
continuous homomorphism `E → ℚ_p` kills `ker θ`. Then the pairing `P(c, θ δ) = c(β δ)` satisfies:
* every linear form on `H¹(D, ℚ_p(χ))` is a multiple of `P(·, t)` for some `t`;
* `P(·, t) = 0` only for `t = 0`;
* `P(u · y, s t) = χ(u) P(y, t)`, for `u ∈ V` acting by conjugation (`conjAction`) and a map `s`
  of `T_p A`, given a map `κ` of `E` with `s ∘ θ = θ ∘ κ` and `α ∘ β ∘ κ = β`.

The cocycles of `D` are the continuous homomorphisms `c : D → ℚ_p`, and they inject into
`H¹(D, ℚ_p(χ))` (`cocycleClass_injective_of_trivial`). Each `c ∘ β` kills `ker θ`, so it is
`P(c, ·) ∘ θ` for an additive map `P(c, ·)`, continuous since `θ` is a quotient map, hence
`ℤ_p`-linear. Conversely a continuous additive map `f : T_p A → ℚ_p` gives `f ∘ θ`, which kills
`ker β` and so descends to `D`. The coordinate forms of `T_p A ≅ ℤ_p^r`
(`TateModule.nonempty_linearEquiv_of_natCard`) are continuous
(`continuous_linearMap_tateModule`), so `P` identifies `H¹(D, ℚ_p(χ))` with
`Hom_{ℤ_p}(T_p A, ℚ_p) ≅ ℚ_p^r`, whose dual is `T_p A ⊗ ℚ_p`. -/
theorem exists_tatePairing_of_surjective {r : ℕ}
    (hA : ∀ n, Nat.card (TateModuleLevel p A n) = (p ^ n) ^ r)
    (j : D →ₜ* V) (χ : V →* ℚ_[p]ˣ) (hχ : ∀ d, χ (j d) = 1)
    (β : E →* D) (hβc : Continuous β) (hβs : Function.Surjective β)
    (θ : E →* Multiplicative (TateModule p A)) (hθc : Continuous θ)
    (hθs : Function.Surjective θ) (hβθ : β.ker ≤ θ.ker)
    (hθ : ∀ g : E →* Multiplicative ℚ_[p], Continuous g → θ.ker ≤ g.ker) :
    ∃ P : continuousCohomology 1 (TopRep.res (j : D →* V)
        (twistRep χ (trivialRep ℚ_[p] ℚ_[p] V))) →ₗ[ℚ_[p]] (TateModule p A →+ ℚ_[p]),
      (∀ μ : Module.Dual ℚ_[p] _, ∃ (c : ℚ_[p]) (t : TateModule p A), ∀ y, μ y = c * P y t) ∧
      (∀ t, (∀ y, P y t = 0) → t = 0) ∧
      ∀ (u : V) (α : D →ₜ* D) (hα : ∀ d, j (α d) = u⁻¹ * j d * u)
        (s : TateModule p A → TateModule p A) (κ : E → E),
        (∀ δ, s (θ δ).toAdd = (θ (κ δ)).toAdd) → (∀ δ, α (β (κ δ)) = β δ) → ∀ y t,
          P ((conjAction j (twistRep χ (trivialRep ℚ_[p] ℚ_[p] V)) u α hα 1).hom y) (s t) =
            ((χ u : ℚ_[p]ˣ) : ℚ_[p]) * P y t := by
  classical
  let M := twistRep χ (trivialRep ℚ_[p] ℚ_[p] V)
  let X := TopRep.res (j : D →* V) M
  -- `D` acts trivially on `ℚ_p(χ)`, so the cocycles are the continuous homomorphisms
  have htriv (d : D) (x : X) : X.ρ d x = x := by
    change ((χ (j d) : ℚ_[p]ˣ) : ℚ_[p]) • x = x
    rw [hχ, Units.val_one, one_smul]
  have hX : Continuous fun q : D × X ↦ X.ρ q.1 q.2 := by
    have h : (fun q : D × X ↦ X.ρ q.1 q.2) = Prod.snd := funext fun q ↦ htriv q.1 q.2
    rw [h]
    exact continuous_snd
  have hcoc (c : contZ1 X) := (mem_contZ1_iff_of_trivial htriv).mp c.2
  -- `β` and `θ` are quotient maps
  have hβq : Topology.IsQuotientMap β := hβc.isClosedMap.isQuotientMap hβc hβs
  have hθt (t : TateModule p A) : ∃ δ, (θ δ).toAdd = t :=
    (hθs (Multiplicative.ofAdd t)).imp fun _ h ↦ congrArg Multiplicative.toAdd h
  have hθq : Topology.IsQuotientMap fun δ ↦ (θ δ).toAdd :=
    (continuous_toAdd.comp hθc).isClosedMap.isQuotientMap (continuous_toAdd.comp hθc) hθt
  -- the evaluation `Λ c (θ δ) = c (β δ)`
  let homOf (c : contZ1 X) : D →* Multiplicative ℚ_[p] :=
    MonoidHom.mk' (fun d ↦ Multiplicative.ofAdd ((c : D → X) d)) fun a b ↦ by
      rw [(hcoc c).2 a b]
      rfl
  have hker (c : contZ1 X) : θ.ker ≤ ((homOf c).comp β).ker :=
    hθ _ (continuous_ofAdd.comp ((hcoc c).1.comp hβc))
  let Λf (c : contZ1 X) : TateModule p A →+ ℚ_[p] :=
    AddMonoidHom.toMultiplicative.symm (θ.liftOfSurjective hθs ⟨_, hker c⟩)
  have hΛf (c : contZ1 X) (δ : E) : Λf c (θ δ).toAdd = (c : D → X) (β δ) := by
    change Multiplicative.toAdd (θ.liftOfSurjective hθs ⟨_, hker c⟩ (θ δ)) = _
    rw [MonoidHom.liftOfRightInverse_comp_apply]
    rfl
  let Λ : contZ1 X →ₗ[ℚ_[p]] (TateModule p A →+ ℚ_[p]) :=
    { toFun := Λf
      map_add' := fun c c' ↦ by
        ext t
        obtain ⟨δ, rfl⟩ := hθt t
        rw [AddMonoidHom.add_apply, hΛf, hΛf, hΛf]
        rfl
      map_smul' := fun a c ↦ by
        ext t
        obtain ⟨δ, rfl⟩ := hθt t
        rw [AddMonoidHom.smul_apply, hΛf, hΛf]
        rfl }
  let eH := LinearEquiv.ofBijective (cocycleClassₗ hX)
    ⟨cocycleClass_injective_of_trivial hX htriv, cocycleClass_surjective hX⟩
  let P := Λ ∘ₗ eH.symm.toLinearMap
  have hP (c : contZ1 X) (δ : E) : P (cocycleClass hX c) (θ δ).toAdd = (c : D → X) (β δ) := by
    change Λf (eH.symm (eH c)) (θ δ).toAdd = _
    rw [eH.symm_apply_apply]
    exact hΛf c δ
  -- `P y` is continuous and `ℤ_p`-linear
  have hcont (y : continuousCohomology 1 X) : Continuous (P y) := by
    obtain ⟨c, rfl⟩ := cocycleClass_surjective hX y
    refine hθq.continuous_iff.mpr ?_
    have h : (P (cocycleClass hX c) ∘ fun δ ↦ (θ δ).toAdd) = fun δ ↦ (c : D → X) (β δ) :=
      funext (hP c)
    rw [h]
    exact (hcoc c).1.comp hβc
  have hlin (y : continuousCohomology 1 X) (a : ℤ_[p]) (t : TateModule p A) :
      P y (a • t) = (a : ℚ_[p]) * P y t := by
    have hg : Continuous fun a : ℤ_[p] ↦ P y (a • t) :=
      (hcont y).comp (continuous_id.smul continuous_const)
    have hh : Continuous fun a : ℤ_[p] ↦ (a : ℚ_[p]) * P y t :=
      continuous_subtype_val.mul continuous_const
    have h := PadicInt.denseRange_natCast.equalizer hg hh (funext fun n : ℕ ↦ by
      simp only [Function.comp_apply, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul,
        PadicInt.coe_natCast])
    exact congrFun h a
  -- `P` is injective
  have hinj : Function.Injective P := by
    refine (injective_iff_map_eq_zero P).mpr fun y hy ↦ ?_
    obtain ⟨c, rfl⟩ := cocycleClass_surjective hX y
    have hc : c = 0 := Subtype.ext (funext fun d ↦ by
      obtain ⟨δ, rfl⟩ := hβs d
      rw [← hP c δ, hy]
      rfl)
    rw [hc, map_zero]
  -- every continuous additive form on `T_p A` is a `P y`
  have hsurj (f : TateModule p A →+ ℚ_[p]) (hf : Continuous f) : ∃ y, P y = f := by
    let fθ : E →* Multiplicative ℚ_[p] := (AddMonoidHom.toMultiplicative f).comp θ
    have hfθ : β.ker ≤ fθ.ker := fun δ hδ ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (hβθ hδ), map_one]
    let cf : D →* Multiplicative ℚ_[p] := β.liftOfSurjective hβs ⟨fθ, hfθ⟩
    have hcf (δ : E) : cf (β δ) = fθ δ := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    have hcfc : Continuous cf := by
      refine hβq.continuous_iff.mpr ?_
      have h : (cf ∘ β) = fθ := funext hcf
      rw [h]
      exact continuous_ofAdd.comp (hf.comp (continuous_toAdd.comp hθc))
    have hmem : (fun d ↦ (cf d).toAdd : D → X) ∈ contZ1 X :=
      (mem_contZ1_iff_of_trivial htriv).mpr
        ⟨continuous_toAdd.comp hcfc, fun a b ↦ by rw [map_mul]; rfl⟩
    refine ⟨cocycleClass hX ⟨_, hmem⟩, ?_⟩
    ext t
    obtain ⟨δ, rfl⟩ := hθt t
    rw [hP]
    change (cf (β δ)).toAdd = _
    rw [hcf]
    rfl
  -- coordinates on `T_p A ≅ ℤ_p^r`
  obtain ⟨e⟩ := TateModule.nonempty_linearEquiv_of_natCard hA
  let bas := Module.Basis.ofEquivFun e
  let ℓ (i : Fin r) : TateModule p A →+ ℚ_[p] :=
    (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.comp
      ((LinearMap.proj i).comp e.toLinearMap).toAddMonoidHom
  have hℓ (i : Fin r) (t : TateModule p A) : ℓ i t = (e t i : ℚ_[p]) := rfl
  have hℓc (i : Fin r) : Continuous (ℓ i) :=
    continuous_subtype_val.comp (continuous_linearMap_tateModule ((LinearMap.proj i).comp
      e.toLinearMap))
  choose y hy using fun i ↦ hsurj (ℓ i) (hℓc i)
  have hdec (w : continuousCohomology 1 X) : w = ∑ i, P w (bas i) • y i := by
    apply hinj
    ext t
    have ht : P w t = ∑ i, (e t i : ℚ_[p]) * P w (bas i) := by
      conv_lhs => rw [← bas.sum_repr t]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hlin, Module.Basis.ofEquivFun_repr_apply]
    rw [ht, map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, AddMonoidHom.smul_apply, hy, hℓ, smul_eq_mul, mul_comm]
  refine ⟨P, fun μ ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · -- clear the denominators of the `μ (y i)`
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p])
      (fun i ↦ μ (y i))
    have hb' (i : Fin r) : ∃ z : ℤ_[p], (z : ℚ_[p]) = ((b : ℤ_[p]) : ℚ_[p]) * μ (y i) := by
      obtain ⟨z, hz⟩ := hb i
      exact ⟨z, by rw [← PadicInt.algebraMap_apply, hz, Algebra.smul_def,
        PadicInt.algebraMap_apply]⟩
    choose z hz using hb'
    have hb0 : ((b : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      PadicInt.coe_eq_zero.not.mpr (nonZeroDivisors.coe_ne_zero b)
    refine ⟨((b : ℤ_[p]) : ℚ_[p])⁻¹, ∑ i, z i • bas i, fun w ↦ ?_⟩
    conv_lhs => rw [hdec w]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, hlin, hz, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hb0,
      one_mul, mul_comm]
  · -- separation: a coordinate of a nonzero `t` is nonzero
    by_contra h0
    have he : e t ≠ 0 := fun h ↦ h0 (e.injective (h.trans (map_zero e).symm))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    apply hi
    have h := ht (y i)
    rw [hy, hℓ, PadicInt.coe_eq_zero] at h
    exact h
  · -- equivariance
    intro u α hα s κ hs hκ w t
    obtain ⟨c, rfl⟩ := cocycleClass_surjective hX w
    obtain ⟨δ, rfl⟩ := hθt t
    have hmap := map_cocycleClass α (conjResHom j M u α hα) hX hX c
    rw [hs]
    change P (ContinuousCohomology.map α (conjResHom j M u α hα) 1 (cocycleClass hX c)) _ = _
    rw [hmap, hP, hP]
    change ((χ u : ℚ_[p]ˣ) : ℚ_[p]) • (c : D → X) (α (β (κ δ))) = _
    rw [hκ, smul_eq_mul]

end Pairing

end SectionConjecture
