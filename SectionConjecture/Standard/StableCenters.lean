import SectionConjecture.Curves.Pi1
import SectionConjecture.Standard.SectionValuation
import SectionConjecture.Standard.SturdyCoordinates
import SectionConjecture.Standard.SylowInertia

/-!
# Components and centers in the Pop–Stix fixed point argument

We record the part of the model used in §5.2 of Pop and Stix,
arXiv:1111.1354v1. All the local rings are viewed inside the function
field of a common cover, hence inside the chosen algebraic closure.
-/

namespace SectionConjecture.Standard

/-- The fiber over a generic point or node of the stable model (Pop–Stix,
Lemma 32). Use the incidence tree, coloring its vertices by whether they
represent components or nodes. A one-point fiber gives a singleton tree.
Each center maps to a projective chart on the special fiber. -/
structure CenterTree {M : Type} [Field M] (A : Set M) (p : ℕ) (D : Finset M) where
  Vertex : Type
  [finite : Finite Vertex]
  graph : SimpleGraph Vertex
  tree : graph.IsTree
  color : Vertex → Bool
  proper : ∀ ⦃v w⦄, graph.Adj v w → color v ≠ color w
  ring : Vertex → LocalSubring M
  constants : ∀ v, A ⊆ (ring v).toSubring
  special : ∀ v, (p : M)⁻¹ ∉ (ring v).toSubring
  chart : ∀ v, ∃ t ∈ D, ∀ d ∈ D, d / t ∈ (ring v).toSubring

/-- An automorphism transports centers along a symmetry of the fiber that
preserves the two kinds of vertices (Pop–Stix, Lemma 32). -/
def CenterTree.Lifts {M : Type} [Field M] {A : Set M} {p : ℕ} {D : Finset M}
    (Y : CenterTree A p D) (σ : M ≃+* M) : Prop :=
  ∃ e : Y.graph ≃g Y.graph, (∀ v, Y.color (e v) = Y.color v) ∧
    ∀ v x, σ x ∈ (Y.ring (e v)).toSubring ↔ x ∈ (Y.ring v).toSubring

/-- Inertia in the specialization kernel after tensoring with ℚ_ℓ (Pop–Stix,
Proposition 4 and §5.2, pp. 19–20). Each translated set of components
supports a nonzero multiple of the same tame inertia vector. -/
def SupportsTameInertia {G C : Type} [Group G] [MulAction G C]
    (p : ℕ) (S : Finset C) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), ℓ ≠ p ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[ℓ] V)
      (I : C → Submodule ℚ_[ℓ] V) (f : ℚ_[ℓ] →ₗ[ℚ_[ℓ] ] V),
      iSupIndep I ∧ f ≠ 0 ∧
        ∀ g : G, ∃ z : ℚ_[ℓ], z ≠ 0 ∧ f z ∈ ⨆ i ∈ S, I (g • i)

section LocalCharacter

open TauCeti ValuativeRel
open scoped zHat

/-- If the ℓ-part of an element is trivial, a power with exponent prime
to ℓ belongs to each given open normal subgroup. Reduce the idempotent
modulo ℓ times the order of the finite quotient. -/
theorem exists_coprime_pow_mem_of_zpowHat_idem {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    {x : G} (h : x ^ᶻ zHat.idem.{0} ℓ = 1) (U : OpenNormalSubgroup G) :
    ∃ m : ℕ, ℓ.Coprime m ∧ x ^ m ∈ U := by
  have hℓ : ℓ.Prime := Fact.out
  let n : ℕ+ := ⟨ℓ * Nat.card (G ⧸ U.toSubgroup), Nat.mul_pos hℓ.pos Nat.card_pos⟩
  let u := zHat.toZMod n (zHat.idem.{0} ℓ)
  let f : G →ₜ* (G ⧸ U.toSubgroup) :=
    ⟨QuotientGroup.mk' U.toSubgroup, continuous_quotient_mk'⟩
  have hn : f x ^ (n : ℕ) = 1 := by
    rw [show (n : ℕ) = ℓ * Nat.card (G ⧸ U.toSubgroup) from rfl, mul_comm, pow_mul,
      pow_card_eq_one', one_pow]
  refine ⟨u.val, ?_, ?_⟩
  · refine hℓ.coprime_iff_not_dvd.mpr fun hd => ?_
    have hzero : (u.val : ZMod (ℓ ^ 1)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (by simpa using hd)
    have hdvd : ℓ ^ 1 ∣ (n : ℕ) := by simp [n]
    have heq := zHat.cast_toZMod_eq_toZModPow_component n hdvd (zHat.idem.{0} ℓ)
    rw [zHat.component_idem_self, map_one, ZMod.cast_eq_val] at heq
    have : Fact (1 < ℓ ^ 1) := ⟨by simpa using hℓ.one_lt⟩
    exact one_ne_zero (heq.symm.trans hzero)
  · apply (QuotientGroup.eq_one_iff _).mp
    change f (x ^ u.val) = 1
    have hf := congrArg f h
    rw [map_zpowHat, zpowHat_eq_pow_val_toZMod (n := n) hn, map_one] at hf
    rw [map_pow]
    exact hf

/-- A primitive generator of the prime-to-p Tate module has no relation
whose profinite exponent has a nonzero ℓ-adic component. Project to each
level of order `ℓ ^ n` (Pop–Stix, §5.2, p. 19). -/
theorem component_eq_zero_of_tate_power_one {p ℓ : ℕ} [Fact ℓ.Prime] (hc : ℓ.Coprime p)
    {L : Type} [Field L] (w : PrimeToPTateModule p L)
    (hw : ∀ m, IsPrimitiveRoot (PrimeToPTateModule.proj m w : Lˣ) (m : ℕ))
    (a : Additive zHat.{0}) (ha : w ^ᶻ a = 1) : zHat.component ℓ a = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_zero, zHat.toZModPow_component]
  let m : {m : ℕ // m ≠ 0 ∧ m.Coprime p} :=
    ⟨ℓ ^ n, pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero, hc.pow_left n⟩
  let : TopologicalSpace (rootsOfUnity (m : ℕ) L) := ⊥
  have : DiscreteTopology (rootsOfUnity (m : ℕ) L) := ⟨rfl⟩
  have : NeZero (m : ℕ) := ⟨m.2.1⟩
  let f : PrimeToPTateModule p L →ₜ* rootsOfUnity (m : ℕ) L :=
    ⟨PrimeToPTateModule.proj m, (PrimeToPTateModule.isLocallyConstant_proj m).continuous⟩
  let N : ℕ+ := ⟨m, Nat.pos_of_ne_zero m.2.1⟩
  have hpow : f w ^ (m : ℕ) = 1 := Subtype.ext (hw m).pow_eq_one
  have he := congrArg f ha
  rw [map_zpowHat, zpowHat_eq_pow_val_toZMod (n := N) hpow, map_one] at he
  have hdiv := (hw m).dvd_of_pow_eq_one (zHat.toZMod N a).val (congrArg Subtype.val he)
  have : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  exact (ZMod.val_eq_zero (zHat.toZMod N a)).mp
    (Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt (zHat.toZMod N a)))

/-- The tame ℓ-coordinate, in the additive normalization of Pop–Stix
§5.2. Descend the ℓ-component of the profinite integers along the
surjection supplied by a primitive generator. -/
theorem exists_tate_component {p ℓ : ℕ} [Fact ℓ.Prime] (hc : ℓ.Coprime p)
    {L : Type} [Field L] (w : PrimeToPTateModule p L)
    (hw : ∀ m, IsPrimitiveRoot (PrimeToPTateModule.proj m w : Lˣ) (m : ℕ)) :
    ∃ χ : PrimeToPTateModule p L →* Multiplicative ℚ_[ℓ],
      Continuous (fun x => (χ x).toAdd) ∧
      ∀ x, (χ x).toAdd = 0 → x ^ᶻ zHat.idem.{0} ℓ = 1 := by
  let f : zHat.{0} →ₜ* PrimeToPTateModule p L := zHat.lift w
  have hf : Function.Surjective f := zHat.lift_surjective w
    (PrimeToPTateModule.topologicalClosure_zpowers_eq_top hw)
  let g : zHat.{0} →* Multiplicative ℚ_[ℓ] := AddMonoidHom.toMultiplicativeRight
    (PadicInt.Coe.ringHom.comp (zHat.component ℓ)).toAddMonoidHom
  have hgf : f.toMonoidHom.ker ≤ g.ker := by
    intro a ha
    change ((zHat.component ℓ (Additive.ofMul a) : ℤ_[ℓ]) : ℚ_[ℓ]) = 0
    exact congrArg (fun b : ℤ_[ℓ] => (b : ℚ_[ℓ]))
      (component_eq_zero_of_tate_power_one hc w hw (Additive.ofMul a) ha)
  let χ := f.toMonoidHom.liftOfSurjective hf ⟨g, hgf⟩
  have he (a : zHat.{0}) : (χ (f a)).toAdd = (zHat.component ℓ (Additive.ofMul a) : ℚ_[ℓ]) :=
    congrArg Multiplicative.toAdd (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ a)
  refine ⟨χ, ?_, ?_⟩
  · refine (f.continuous.isClosedMap.isQuotientMap f.continuous hf).continuous_iff.mpr ?_
    exact (continuous_subtype_val.comp
      ((zHat.continuous_component ℓ).comp continuous_ofMul)).congr fun a => (he a).symm
  · intro x hx
    obtain ⟨a, rfl⟩ := hf x
    rw [he] at hx
    have ha : zHat.component ℓ (Additive.ofMul a) = 0 := Subtype.ext hx
    have hz : zHat.idem ℓ * Additive.ofMul a = 0 := by
      refine zHat.ext_of_component fun q _ => ?_
      rw [map_zero]
      by_cases hq : q = ℓ
      · subst q
        rwa [zHat.component_idem_mul]
      · exact zHat.component_idem_mul_of_ne ℓ hq _
    change (w ^ᶻ Additive.ofMul a) ^ᶻ zHat.idem ℓ = 1
    rw [← zpowHat_mul, mul_comm, hz, zpowHat_zero]

/-- Pop–Stix, §5.2, Lemma 30. The ℓ-part of an element in the kernel of
the tame ℓ-coordinate lies in wild inertia. A pro-ℓ subgroup of the
pro-p wild inertia group is trivial. -/
theorem exists_local_tame_coordinate (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : ℓ ≠ ringChar 𝓀[K]) :
    ∃ χ : TauCeti.inertiaSubgroup K →* Multiplicative ℚ_[ℓ],
      Continuous (fun x => (χ x).toAdd) ∧
      ∀ x, (χ x).toAdd = 0 →
        (x : Field.absoluteGaloisGroup K) ^ᶻ zHat.idem.{0} ℓ = 1 := by
  have hp := CharP.prime_ringChar 𝓀[K]
  have : Fact (ringChar 𝓀[K]).Prime := ⟨hp⟩
  have : CompactSpace (TauCeti.inertiaSubgroup K) :=
    isCompact_iff_compactSpace.mp (isClosed_inertiaSubgroup K).isCompact
  obtain ⟨τ, hτ⟩ := PrimeToPTateModule.exists_forall_isPrimitiveRoot_proj
    (inertiaTameCharacter K).continuous (proj_inertiaTameCharacter_surjective K) fun m => by
      have : NeZero ((m : ℕ) : K) := ⟨natCast_ne_zero_of_isUnit
        (IsLocalRing.isUnit_natCast_iff_not_dvd.2 (hp.coprime_iff_not_dvd.1 m.2.2.symm))⟩
      exact HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  obtain ⟨χ, hχ, hker⟩ := exists_tate_component
    ((Fact.out : ℓ.Prime).coprime_iff_not_dvd.mpr
      (fun h => hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out hp).mp h)))
    (inertiaTameCharacter K τ) hτ
  refine ⟨χ.comp (inertiaTameCharacter K).toMonoidHom,
    hχ.comp (inertiaTameCharacter K).continuous, fun x hx => ?_⟩
  let y := x ^ᶻ zHat.idem.{0} ℓ
  have hy : (y : Field.absoluteGaloisGroup K) ∈ wildInertiaSubgroup K := by
    apply (inertiaTameCharacter_eq_one_iff y.2).mp
    change inertiaTameCharacter K (x ^ᶻ zHat.idem.{0} ℓ) = 1
    rw [map_zpowHat]
    exact hker _ hx
  let j : TauCeti.inertiaSubgroup K →ₜ* Field.absoluteGaloisGroup K :=
    ⟨(TauCeti.inertiaSubgroup K).subtype, continuous_subtype_val⟩
  rw [show (x : Field.absoluteGaloisGroup K) = j x from rfl, ← map_zpowHat]
  have hq : IsProP ℓ (closedZpowers (j y)) := by
    dsimp only [y]
    rw [map_zpowHat]
    exact isProP_closedZpowers_zpowHat_idem _ _
  have hp' : IsProP (ringChar 𝓀[K]) (closedZpowers (j y)) :=
    (isProP_wildInertiaSubgroup K (ringChar 𝓀[K])).mono
      ((closedZpowers_le (isClosed_wildInertiaSubgroup K)).mpr hy)
  have := hq.subsingleton_of_ne hp' hℓ
  exact congrArg Subtype.val (Subsingleton.elim (⟨j y, mem_closedZpowers _⟩ : closedZpowers (j y)) 1)

end LocalCharacter

open TauCeti ValuativeRel in
/-- Reverse direction of the inertia comparison used in
`exists_mem_sylow_inertia_not_isOfFinOrder`. The Teichmüller roots defining
unramified extensions have order prime to the residue characteristic.
Thus trivial residue action fixes them by `CyclicNorm.smul_eq_of_sub_mem`. -/
theorem autCongr_mem_local_inertia {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] = p)
    {L : Type} [Field L] [Algebra K L] (φ : L ≃ₐ[K] AlgebraicClosure K)
    (R : ValuationSubring L) (hp : (p : L)⁻¹ ∉ R) {σ : Gal(L/K)}
    (hσ : σ ∈ (R.inertiaSubgroup K).map (Subgroup.subtype _)) :
    AlgEquiv.autCongr φ σ ∈ TauCeti.inertiaSubgroup K := by
  apply TauCeti.mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mpr
  intro x f hf hx
  change φ (σ (φ.symm x)) = x
  suffices σ (φ.symm x) = φ.symm x by rw [this, φ.apply_symm_apply]
  by_cases hx0 : x = 0
  · simp [hx0]
  let m := Nat.card 𝓀[K] ^ f - 1
  have hu : IsUnit (m : 𝒪[K]) := isUnit_natCast_natCard_pow_sub_one K hf
  have hnd : ¬ p ∣ m := by
    intro hd
    rw [← hchar] at hd
    have h0 := (CharP.cast_eq_zero_iff 𝓀[K] (ringChar 𝓀[K]) _).mpr hd
    rw [← map_natCast (IsLocalRing.residue 𝒪[K])] at h0
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu h0
  have hm : 0 < m := Nat.pos_of_ne_zero (fun e => hnd (e ▸ dvd_zero p))
  have hm1 : φ.symm x ^ m = 1 := by
    rw [← map_pow]
    have heq : x ^ m = 1 := mul_right_cancel₀ hx0 (by
      rw [← pow_succ, show m + 1 = Nat.card 𝓀[K] ^ f from
        Nat.sub_add_cancel (pow_pos Nat.card_pos f), hx, one_mul])
    rw [heq, map_one]
  have hpR := R.mem_nonunits_iff_or.mpr (Or.inr hp)
  refine CyclicNorm.smul_eq_of_sub_mem R hm (CyclicNorm.valuation_natCast_eq_one R hpR hnd)
    hm1 σ ?_
  obtain ⟨g, hg, rfl⟩ := hσ
  have hmem : φ.symm x ∈ R :=
    (R.valuation_le_one_iff _).mp (CyclicNorm.valuation_eq_one_of_pow_eq_one R hm hm1).le
  exact (mem_inertiaSubgroup_iff_sub_mem_nonunits g).mp hg ⟨_, hmem⟩

open _root_.ValuationSubring in
/-- The local-field input to Pop–Stix, arXiv:1111.1354v1, §5.2, p. 19,
Lemma 30. In the valuation-subring presentation of inertia, choose a continuous
additive coordinate on its tame ℓ-component. Its kernel is an extension of
the other tame factors by wild inertia, so its elements have order prime to
ℓ in every finite quotient. Transport the tame character and wild inertia
of TauCeti through the algebraic-closure identification in
`exists_mem_sylow_inertia_not_isOfFinOrder`. -/
theorem exists_inertia_padic_character (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (L : Type) [Field L] [Algebra k L]
    [IsAlgClosure k L] (R : ValuationSubring L)
    (hp : (p : L)⁻¹ ∉ R) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    let I := (inertiaSubgroup k R).map (Subgroup.subtype _)
    ∃ χ : I →* Multiplicative ℚ_[ℓ], Continuous (fun x => (χ x).toAdd) ∧
      ∀ x : I, (χ x).toAdd = 0 → ∀ U : OpenNormalSubgroup Gal(L/k),
        ∃ m : ℕ, ℓ.Coprime m ∧ (x : Gal(L/k)) ^ m ∈ U := by
  intro I
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  have := TauCeti.finiteExtension_valuativeExtension ℚ_[p] k
  have hchar := ringChar_residueField_of_padic p k
  let φ := IsAlgClosure.equiv k L (AlgebraicClosure k)
  let e : Gal(L/k) ≃ₜ* Field.absoluteGaloisGroup k :=
    { toMulEquiv := AlgEquiv.autCongr φ
      continuous_toFun := continuous_algEquiv_autCongr φ
      continuous_invFun := continuous_algEquiv_autCongr φ.symm }
  let i := (e.toMonoidHom.comp I.subtype).codRestrict (TauCeti.inertiaSubgroup k)
    (fun x => autCongr_mem_local_inertia hchar φ R hp x.2)
  have hi : Continuous i :=
    (e.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨χ, hχ, hker⟩ := exists_local_tame_coordinate k ℓ (hchar ▸ hℓ)
  refine ⟨χ.comp i, hχ.comp hi, fun x hx => exists_coprime_pow_mem_of_zpowHat_idem ?_⟩
  apply e.injective
  rw [TauCeti.map_zpowHat, map_one]
  exact hker (i x) hx

/-- Pop–Stix, arXiv:1111.1354v1, §5.2, Lemma 30. If a continuous additive
character on a compact group has kernel killed by `ρ`, the image of `ρ` lies
on a line. Choose the largest norm attained by the character. Every other
value is an integral multiple over `ℤ_ℓ`, and the graph of the two maps is
closed under these multiples by density. -/
theorem exists_line_of_padic_character {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[ℓ] V]
    (χ : G →* Multiplicative ℚ_[ℓ]) (hχ : Continuous (fun x => (χ x).toAdd))
    (ρ : G →* Multiplicative V) (hρ : Continuous (fun x => (ρ x).toAdd))
    (hker : ∀ x, (χ x).toAdd = 0 → (ρ x).toAdd = 0) :
    ∃ v : V, ∀ x, (ρ x).toAdd ∈ ℚ_[ℓ] ∙ v := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hχ.norm.continuousOn
  refine ⟨(ρ y).toAdd, fun x => ?_⟩
  have hxy : ‖(χ x).toAdd‖ ≤ ‖(χ y).toAdd‖ := hy (Set.mem_univ x)
  by_cases h0 : (χ y).toAdd = 0
  · rw [h0, norm_zero, norm_le_zero_iff] at hxy
    rw [hker _ hxy]
    exact Submodule.zero_mem _
  let a : ℤ_[ℓ] := ⟨(χ x).toAdd / (χ y).toAdd, by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr h0)).mpr hxy⟩
  let F (x : G) := ((χ x).toAdd, (ρ x).toAdd)
  have hF : IsClosed (Set.range F) := (isCompact_range (hχ.prodMk hρ)).isClosed
  have hmul (b : ℤ_[ℓ]) : (b : ℚ_[ℓ]) • F y ∈ Set.range F := by
    refine PadicInt.denseRange_natCast.induction_on b ?_ ?_
    · exact hF.preimage (show Continuous (fun b : ℤ_[ℓ] => (b : ℚ_[ℓ]) • F y) from
        continuous_subtype_val.smul continuous_const)
    · intro m
      refine ⟨y ^ m, ?_⟩
      rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
      simp only [F, map_pow, toAdd_pow, Prod.smul_mk]
  obtain ⟨z, hz⟩ := hmul a
  have hzχ : (χ z).toAdd = (χ x).toAdd := by
    have h := congrArg Prod.fst hz
    change (χ z).toAdd = (χ x).toAdd / (χ y).toAdd * (χ y).toAdd at h
    rwa [div_mul_cancel₀ _ h0] at h
  have hzx : (ρ z).toAdd = (ρ x).toAdd := by
    have h := hker (z / x) (by rw [map_div, toAdd_div, hzχ, sub_self])
    rwa [map_div, toAdd_div, sub_eq_zero] at h
  exact Submodule.mem_span_singleton.mpr ⟨a, (congrArg Prod.snd hz).symm.trans hzx⟩

/-- Pop–Stix, §5.2, Lemma 30. A continuous map to a rational ℓ-adic vector
space, trivial on the kernel of `r`, kills any element whose image under `r`
has order prime to ℓ in every finite quotient. Otherwise a compact set of
elements of large image norm projects away from one, yet meets every open
normal subgroup by taking powers of exponent prime to ℓ. -/
theorem eq_zero_of_coprime_powers {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[ℓ] V]
    (r : G →* B) (hr : Continuous r)
    (ρ : G →* Multiplicative V) (hρ : Continuous (fun x => (ρ x).toAdd))
    (hker : ∀ x, r x = 1 → (ρ x).toAdd = 0)
    (x : G) (hpow : ∀ U : OpenNormalSubgroup B, ∃ m : ℕ, ℓ.Coprime m ∧ r x ^ m ∈ U) :
    (ρ x).toAdd = 0 := by
  by_contra hne
  let S := {y | ‖(ρ x).toAdd‖ ≤ ‖(ρ y).toAdd‖}
  have hclosed : IsClosed S := isClosed_le continuous_const hρ.norm
  have hone : (1 : B) ∈ (r '' S)ᶜ := by
    rintro ⟨y, hy, hy1⟩
    change ‖(ρ x).toAdd‖ ≤ ‖(ρ y).toAdd‖ at hy
    rw [hker y hy1, norm_zero, norm_le_zero_iff] at hy
    exact hne hy
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hclosed.isCompact.image hr).isClosed.isOpen_compl hone
  obtain ⟨m, hm, hxm⟩ := hpow U
  refine hU hxm ⟨x ^ m, ?_, map_pow r x m⟩
  change ‖(ρ x).toAdd‖ ≤ ‖(ρ (x ^ m)).toAdd‖
  rw [map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], norm_smul,
    Padic.norm_natCast_eq_one_iff.mpr hm, one_mul]

/-- The kernel condition on an ℓ-adic tame character detects all nontrivial
pro-ℓ elements of inertia (Pop–Stix, §5.2, p. 19). -/
theorem ne_zero_of_tame_character {ℓ : ℕ} [Fact ℓ.Prime]
    {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    {I : Subgroup B} (χ : I →* Multiplicative ℚ_[ℓ])
    (hχ : ∀ x : I, (χ x).toAdd = 0 → ∀ U : OpenNormalSubgroup B,
      ∃ m : ℕ, ℓ.Coprime m ∧ (x : B) ^ m ∈ U)
    (x : I) (hne : (x : B) ≠ 1)
    (hpro : ∀ U : OpenNormalSubgroup B, ∃ j : ℕ,
      orderOf (QuotientGroup.mk' U.toSubgroup (x : B)) = ℓ ^ j) : (χ x).toAdd ≠ 0 := by
  intro h0
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := (x : B))) (show (1 : B) ∈ ({(x : B)} : Set B)ᶜ from hne.symm)
  obtain ⟨m, hm, hxm⟩ := hχ x h0 U
  obtain ⟨j, hj⟩ := hpro U
  have hpow : QuotientGroup.mk' U.toSubgroup (x : B) ^ m = 1 := by
    rw [← map_pow]
    exact QuotientGroup.eq_one_iff _ |>.mpr hxm
  have hdiv := orderOf_dvd_of_pow_eq_one hpow
  rw [hj] at hdiv
  have hx1 := orderOf_eq_one_iff.mp (hj.trans ((hm.pow_left j).eq_one_of_dvd hdiv))
  exact hU ((QuotientGroup.eq_one_iff _).mp hx1) rfl

/-- Pop–Stix, §5.2, Lemma 30 applied to the intersection with a section.
On this closed subgroup the map to the constants has kernel killed by `ρ`.
Its tame character therefore controls the whole image in the vector space. -/
theorem exists_section_inertia_line {k F : Type} [Field k] [Field F] [Algebra k F]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[ℓ] V]
    {Ik : Subgroup (GK k F)} (χ : Ik →* Multiplicative ℚ_[ℓ])
    (hχ : Continuous (fun x => (χ x).toAdd))
    (hc : ∀ x : Ik, (χ x).toAdd = 0 → ∀ U : OpenNormalSubgroup (GK k F),
      ∃ m : ℕ, ℓ.Coprime m ∧ (x : GK k F) ^ m ∈ U)
    {N : Subgroup Gal(Ω F / F)} (hcl : IsClosed (N : Set Gal(Ω F / F)))
    (hr : ∀ n : N, res k F n ∈ Ik)
    (ρ : N →* Multiplicative V) (hρ : Continuous (fun x => (ρ x).toAdd))
    (hker : ∀ n : N, (n : Gal(Ω F / F)) ∈ inertiaKernel k F → (ρ n).toAdd = 0)
    (t : GaloisSection k F) :
    ∃ v : V, ∀ (n : N) (g h : GK k F), h ∈ Ik →
      ((n : Gal(Ω F / F)) : Pi1 k F) = t.toHom (g * h * g⁻¹) → (ρ n).toAdd ∈ ℚ_[ℓ] ∙ v := by
  have : IsClosed (inertiaKernel k F : Set Gal(Ω F / F)) := Subgroup.isClosed_topologicalClosure _
  have : CompactSpace N := isCompact_iff_compactSpace.mp hcl.isCompact
  let q := (QuotientGroup.mk' (inertiaKernel k F)).comp N.subtype
  let r := (res k F).comp N.subtype
  let H := q.eqLocus (t.toHom.toMonoidHom.comp r)
  have hrc : Continuous r := (continuous_res k F).comp continuous_subtype_val
  have hqc : Continuous q := continuous_quotient_mk'.comp continuous_subtype_val
  have hH : IsClosed (H : Set N) := isClosed_eq hqc (t.toHom.continuous.comp hrc)
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let r' := (r.codRestrict Ik hr).comp H.subtype
  let χ' := χ.comp r'
  let ρ' := ρ.comp H.subtype
  have hχ' : Continuous (fun x => (χ' x).toAdd) :=
    hχ.comp ((hrc.subtype_mk hr).comp continuous_subtype_val)
  have hρ' : Continuous (fun x => (ρ' x).toAdd) := hρ.comp continuous_subtype_val
  have hzero (x : H) (hx : r (x : N) = 1) : (ρ' x).toAdd = 0 := by
    apply hker
    apply (QuotientGroup.eq_one_iff _).mp
    change q x = 1
    have hx' : q x = t.toHom (r x) := x.2
    rw [hx', hx, map_one]
  obtain ⟨v, hv⟩ := exists_line_of_padic_character χ' hχ' ρ' hρ' fun x hx =>
    eq_zero_of_coprime_powers (r.comp H.subtype) (hrc.comp continuous_subtype_val) ρ' hρ'
      hzero x (hc (r' x) hx)
  refine ⟨v, fun n g h _ hnt => hv ⟨n, ?_⟩⟩
  change ((n : Gal(Ω F / F)) : Pi1 k F) = t.toHom (res k F n)
  rw [t.isSection _ _ hnt, hnt]

/-- The action on component coordinates after taking the augmentation on
each summand of (2.6) in Pop–Stix, §2. A permutation of the components is
accompanied by the common Tate twist. -/
noncomputable def componentTwist {G C K : Type} [Group G] [MulAction G C] [Field K]
    (ω : G →* Kˣ) : G →* ((C → K) ≃ₗ[K] (C → K)) where
  toFun σ := (LinearEquiv.funCongrLeft K K (MulAction.toPerm σ).symm).trans
    (LinearEquiv.smulOfUnit (ω σ))
  map_one' := by
    ext v i
    change (ω 1 : K) * v ((1 : G)⁻¹ • i) = v i
    simp
  map_mul' σ τ := by
    ext v i
    change (ω (σ * τ) : K) * v ((σ * τ)⁻¹ • i) =
      (ω σ : K) * ((ω τ : K) * v (τ⁻¹ • σ⁻¹ • i))
    rw [map_mul, Units.val_mul, mul_assoc, mul_inv_rev, mul_smul]

/-- Pop–Stix, §5.2. The twisted permutation action carries each component
line onto the line of the translated component. -/
theorem map_component_axis {G C K : Type} [Group G] [MulAction G C] [Field K] [Finite C]
    (ω : G →* Kˣ) (σ : G) (c : C) :
    K ∙ Pi.basisFun K C (σ • c) =
      (K ∙ Pi.basisFun K C c).map (componentTwist ω σ).toLinearMap := by
  classical
  have h : (componentTwist ω σ).toLinearMap (Pi.basisFun K C c) =
      (ω σ : K) • Pi.basisFun K C (σ • c) := by
    ext j
    change (ω σ : K) * Pi.basisFun K C c (σ⁻¹ • j) = (ω σ : K) * Pi.basisFun K C (σ • c) j
    simp only [Pi.basisFun_apply, Pi.single_apply, inv_smul_eq_iff]
  rw [Submodule.map_span, Set.image_singleton, h, Submodule.span_singleton_smul_eq (ω σ).isUnit]

/-- A vector supported on the components through the center belongs to the
sum of their component lines (Pop–Stix, Corollary 10 and §5.2). -/
theorem mem_component_sum {C K : Type} [Field K] [Finite C] (S : Finset C) (v : C → K)
    (hv : ∀ c ∉ S, v c = 0) : v ∈ ⨆ c ∈ S, K ∙ Pi.basisFun K C c := by
  classical
  have h : v = ∑ c ∈ S, v c • Pi.basisFun K C c := by
    ext j
    by_cases hj : j ∈ S
    · simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply, hj]
    · simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply, hj, hv j hj]
  rw [h]
  exact Submodule.sum_mem _ fun c hc => (le_iSup₂ (f := fun c _ => K ∙ Pi.basisFun K C c) c hc)
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- Pop–Stix, §5.2, Theorem 27, Lemmas 32–33. A stabilizer-invariant
valuation on the finite cover gives a one-vertex tree of centers for
every projective coordinate family on that cover. Its local ring is
viewed in the algebraic closure, and a coordinate of maximal value
serves as denominator. -/
theorem exists_centerTree_of_valuation {F M : Type} [Field F] [Field M] [Algebra F M]
    {E : IntermediateField F M} [Normal F E] (p : ℕ) (A : Set M)
    (D : Finset M) (hne : D.Nonempty) (h0 : 0 ∉ D) (hD : ∀ d ∈ D, d ∈ E)
    (R : ValuationSubring E) (hA : A ⊆ (R.toLocalSubring.map (algebraMap E M)).toSubring)
    (hp : (p : E)⁻¹ ∉ R) :
    ∃ Y : CenterTree A p D, ∀ σ : M ≃ₐ[F] M,
      (∀ x : E, σ.restrictNormal E x ∈ R ↔ x ∈ R) → Y.Lifts σ.toRingEquiv := by
  let i := algebraMap E M
  let B := R.toLocalSubring.map i
  have hspecial : (p : M)⁻¹ ∉ B.toSubring := by
    rintro ⟨x, hx, he⟩
    have h : x = (p : E)⁻¹ := i.injective (by rw [map_inv₀, map_natCast]; exact he)
    exact hp (h ▸ hx)
  let z (d : D) : E := ⟨d.1, hD d.1 d.2⟩
  obtain ⟨t, -, ht⟩ := D.attach.exists_max_image (fun d => R.valuation (z d))
    (by simpa using hne)
  have ht0 : z t ≠ 0 := by
    intro h
    have h' : t.val = 0 := congrArg Subtype.val h
    exact h0 (h' ▸ t.2)
  have hchart : ∀ d ∈ D, d / t.val ∈ B.toSubring := by
    intro d hd
    refine ⟨z ⟨d, hd⟩ / z t, ?_, map_div₀ i _ _⟩
    change z ⟨d, hd⟩ / z t ∈ R
    rw [← R.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).mpr ht0)]
    exact ht ⟨d, hd⟩ (Finset.mem_attach _ _)
  let Y : CenterTree A p D :=
    { Vertex := Unit
      graph := ⊥
      tree := SimpleGraph.IsTree.of_subsingleton
      color := fun _ => false
      proper := by simp
      ring := fun _ => B
      constants := fun _ => hA
      special := fun _ => hspecial
      chart := fun _ => ⟨t, t.2, hchart⟩ }
  refine ⟨Y, fun σ hσ => ⟨.refl, fun _ => rfl, fun _ x => ?_⟩⟩
  change σ x ∈ B.toSubring ↔ x ∈ B.toSubring
  have he (u : E) : i (σ.restrictNormal E u) = σ (i u) :=
    AlgEquiv.restrictNormal_commutes σ E u
  constructor
  · rintro ⟨u, hu, hux⟩
    obtain ⟨v, rfl⟩ := (σ.restrictNormal E).surjective u
    exact ⟨v, (hσ v).mp hu, σ.injective ((he v).symm.trans hux)⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨σ.restrictNormal E u, (hσ u).mpr hu, he u⟩

/-- Conjugation acts on a continuous character of the inertia group of `k` with values in `ℚ_ℓ`,
`ℓ ≠ p`, through a character of `G_k`. For a nontrivial character this is the `ℓ`-adic cyclotomic
character, the Tate twist in Pop–Stix, arXiv:1111.1354v1, (2.6). By Lemma 30 (p. 19) the values of
the character and of its conjugate lie on a common line. -/
theorem exists_inertia_character_twist {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] {F : Type} [Field F] [Algebra k F]
    {W : ValuationSubring (Ω F)} (hW : LiesOverPadic p k W) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (χ : baseInertia k W →* Multiplicative ℚ_[ℓ]) (hχ : Continuous fun x => (χ x).toAdd) :
    ∃ ω : GK k F →* ℚ_[ℓ]ˣ, ∀ (g : GK k F) (x : baseInertia k W)
      (h : g * x * g⁻¹ ∈ baseInertia k W),
      (χ ⟨g * x * g⁻¹, h⟩).toAdd = (ω g : ℚ_[ℓ]) * (χ x).toAdd := by
  by_cases h0 : ∀ x, (χ x).toAdd = 0
  · exact ⟨1, fun g x h => by rw [h0, h0, mul_zero]⟩
  push Not at h0
  obtain ⟨x₀, hx₀⟩ := h0
  have hN := hW.baseInertia_normal
  have hcl : IsClosed (baseInertia k W : Set (GK k F)) := isClosed_inertiaIn _
  have : CompactSpace (baseInertia k W) := isCompact_iff_compactSpace.mp hcl.isCompact
  have hpR : (p : Kbar k F)⁻¹ ∉ W.comap (algebraMap (Kbar k F) (Ω F)) := by
    change algebraMap (Kbar k F) (Ω F) (p : Kbar k F)⁻¹ ∉ W
    simpa only [map_inv₀, map_natCast] using hW.2
  obtain ⟨χ₀, hχ₀, hc⟩ := exists_inertia_padic_character p k (Kbar k F) _ hpR ℓ hℓ
  have key (g : GK k F) : ∃ c : ℚ_[ℓ], ∀ x : baseInertia k W,
      (χ (MulAut.conjNormal g x)).toAdd = c * (χ x).toAdd := by
    let ρ : baseInertia k W →* Multiplicative (ℚ_[ℓ] × ℚ_[ℓ]) :=
      { toFun := fun x => .ofAdd ((χ x).toAdd, (χ (MulAut.conjNormal g x)).toAdd)
        map_one' := by simp only [map_one, toAdd_one]; rfl
        map_mul' := fun x y => by simp only [map_mul, toAdd_mul]; rfl }
    have hρ : Continuous fun x => (ρ x).toAdd := by
      refine hχ.prodMk (hχ.comp (Continuous.subtype_mk (p := fun x => x ∈ baseInertia k W) ?_ _))
      exact (continuous_const.mul continuous_subtype_val).mul continuous_const
    obtain ⟨v, hv⟩ := exists_line_of_padic_character χ₀ hχ₀ ρ hρ fun x hx =>
      eq_zero_of_coprime_powers (baseInertia k W).subtype continuous_subtype_val ρ hρ
        (fun y hy => by rw [(Subtype.ext hy : y = 1), map_one, toAdd_one]) x (hc x hx)
    have hv' (x) : ∃ a : ℚ_[ℓ], a * v.1 = (χ x).toAdd ∧
        a * v.2 = (χ (MulAut.conjNormal g x)).toAdd := by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hv x)
      exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
    have hv1 : v.1 ≠ 0 := by
      intro h
      obtain ⟨a, ha, -⟩ := hv' x₀
      exact hx₀ (by rw [← ha, h, mul_zero])
    refine ⟨v.2 / v.1, fun x => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hv' x
    rw [← ha, ← ha']
    field_simp
  choose c hc' using key
  let ω : GK k F →* ℚ_[ℓ] :=
    { toFun := c
      map_one' := by
        have h := hc' 1 x₀
        rw [map_one, MulAut.one_apply] at h
        exact (mul_right_cancel₀ hx₀ ((one_mul _).trans h)).symm
      map_mul' := fun g h => by
        have h1 := hc' (g * h) x₀
        rw [map_mul, MulAut.mul_apply, hc' g, hc' h, ← mul_assoc] at h1
        exact (mul_right_cancel₀ hx₀ h1).symm }
  exact ⟨ω.toHomUnits, fun g x h => hc' g x⟩

open _root_.ValuationSubring in
/-- Sturdy reduction and component coordinates for the specialization kernel
(Pop–Stix, *Arithmetic in the fundamental group of a p-adic curve*,
arXiv:1111.1354v1, §5.2, Theorem 27, pp. 18–20). Use Lemmas 11, 28 and
stable reduction (Liu, *Algebraic Geometry and Arithmetic Curves*, Theorem
10.4.3) to refine the finite étale cover of `E` to a finite Galois étale
cover with subgroup `H`, a split sturdy stable model with at most one node
per pair, and the action by uniqueness. For a singleton take the component
valuation. For a pair the stabilizer preserves the unique node. Resolve
equivariantly as in Lemmas 32–33. The chain between the two strict transforms
has an invariant middle component or an invariant middle intersection.
In the latter case blow up that point. Its sole exceptional component is
invariant even if the two branches are exchanged. Restrict the resulting
divisorial valuation to the Galois subfield `E`. Let `N` be the
preimage of the specialization kernel. In (2.6) of §2, take the augmentation
on the prolongations of each positive-genus component. In the regular
resolution the exceptional rational chains are eliminated by the restricted
intersection matrix as in Proposition 4. Normalize the remaining coordinates
by the given tame character on the constants. Their sum is its pullback,
and conjugation permutes them with common Tate twist `ω`. Proposition 17
allows computation in the logarithmic quotient. The finite-index inclusion
of Corollary 10 gives vanishing off the components through the center
after tensoring with `ℚ_ℓ`.
This needs further decomposition. -/
theorem exists_sturdy_specialization_coordinates (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F)
    (E : IntermediateField F (Ω F)) [FiniteDimensional F E] [IsGalois F E]
    (het : E ≤ IntermediateField.fixedField (inertiaKernel k F))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (W : ValuationSubring (Ω F))
    (hA : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) :
    let Ik := (inertiaSubgroup k (W.comap (algebraMap (Kbar k F) (Ω F)))).map
      (Subgroup.subtype _)
    ∀ χ : Ik →* Multiplicative ℚ_[ℓ], Continuous (fun x => (χ x).toAdd) →
    ∃ (C : Type) (_ : Fintype C) (_ : MulAction Gal(Ω F / F) C) (S : Finset C)
      (H : OpenNormalSubgroup Gal(Ω F / F)) (N : Subgroup Gal(Ω F / F)) (hN : N.Normal)
      (hr : ∀ n : N, res k F n ∈ Ik) (ω : Gal(Ω F / F) →* ℚ_[ℓ]ˣ)
      (ρ : N →* Multiplicative (C → ℚ_[ℓ])),
      inertiaKernel k F ≤ H.toSubgroup ∧ (∀ σ ∈ H, ∀ c : C, σ • c = c) ∧ S.card ≤ 2 ∧
      (∀ T : Finset C, T.Nonempty → T ⊆ S → ∃ R : ValuationSubring E,
        (∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap F E (algebraMap k F (algebraMap ℚ_[p] k a)) ∈ R) ∧
        (p : E)⁻¹ ∉ R ∧
        ∀ σ : Gal(Ω F / F), (∀ c, σ • c ∈ T ↔ c ∈ T) →
          ∀ x : E, σ.restrictNormal E x ∈ R ↔ x ∈ R) ∧
      IsClosed (N : Set Gal(Ω F / F)) ∧ Continuous (fun x => (ρ x).toAdd) ∧
      (∀ n : N, (n : Gal(Ω F / F)) ∈ inertiaKernel k F → (ρ n).toAdd = 0) ∧
      (∀ σ (n : N) c, (ρ ⟨σ * n * σ⁻¹, hN.conj_mem _ n.2 σ⟩).toAdd (σ • c) =
        (ω σ : ℚ_[ℓ]) * (ρ n).toAdd c) ∧
      (∀ τ ∈ inertiaSubgroup F W, (τ : Gal(Ω F / F)) ∈ H → (τ : Gal(Ω F / F)) ∈ N) ∧
      (∀ τ ∈ inertiaSubgroup F W, ∀ h : (τ : Gal(Ω F / F)) ∈ N,
        ∀ c ∉ S, (ρ ⟨τ, h⟩).toAdd c = 0) ∧
      ∀ n : N, ∑ c, (ρ n).toAdd c = (χ ⟨res k F n, hr n⟩).toAdd := by
  intro Ik χ hχ
  have hW : LiesOverPadic p k W := ⟨hA, hp⟩
  -- a cover above `E` with a sturdy model
  obtain ⟨hE, hO⟩ := hW.constants_facts hF E
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero (algebraicClosure k E) :=
    charZero_of_injective_algebraMap (algebraMap k (algebraicClosure k E)).injective
  obtain ⟨X, η, hη⟩ := hE.exists_smoothProjCurve
  obtain ⟨E', hEE', _, _, het', ⟨𝒳⟩⟩ := exists_sturdyModel p k F hF hg E het hW
    (exists_semistable_model _ X η hη)
  -- the coordinates on that cover
  obtain ⟨ω, hω⟩ := exists_inertia_character_twist hW hℓ χ hχ
  obtain ⟨C, i₁, i₂, S, H, N, hN, hr, ω', ρ, hH, hfix, hS, hval, h⟩ :=
    exists_coordinates_of_sturdyModel hF het' hW 𝒳 ℓ hℓ χ hχ ω hω
  obtain ⟨hcl, hρ, hker, hconj, hIN, hoff, hsum⟩ := h
  refine ⟨C, i₁, i₂, S, H, N, hN, hr, ω', ρ, hH, hfix, hS, fun T hT hTS => ?_, hcl, hρ, hker,
    hconj, fun τ hτ => hIN τ ⟨τ, hτ, rfl⟩, fun τ hτ => hoff τ ⟨τ, hτ, rfl⟩, hsum⟩
  -- restrict the invariant valuations to `E`
  obtain ⟨R, hR, hσR⟩ := hval T hT hTS
  let i : E →+* E' := IntermediateField.inclusion hEE'
  have hconst (a : algebraicClosure k E') : (a : E') ∈ R ↔ ((a : E') : Ω F) ∈ W :=
    SetLike.ext_iff.mp hR a
  refine ⟨R.comap i, fun a ha => ?_, fun h => ?_, fun σ hσ x => ?_⟩
  · refine (hconst (algebraMap k _ (algebraMap ℚ_[p] k a))).mpr ?_
    change algebraMap F (Ω F) (algebraMap k F (algebraMap ℚ_[p] k a)) ∈ W
    rw [← IsScalarTower.algebraMap_apply]
    exact hA a ha
  · refine hp ?_
    have h1 : (((p : algebraicClosure k E')⁻¹ : algebraicClosure k E') : E') ∈ R := by
      change i (p : E)⁻¹ ∈ R at h
      rw [map_inv₀, map_natCast] at h
      push_cast
      exact h
    have h2 := (hconst _).mp h1
    push_cast at h2
    exact h2
  · have hx : i (σ.restrictNormal E x) = σ.restrictNormal E' (i x) := by
      apply (algebraMap E' (Ω F)).injective
      rw [AlgEquiv.restrictNormal_commutes]
      exact AlgEquiv.restrictNormal_commutes σ E x
    change i (σ.restrictNormal E x) ∈ R ↔ i x ∈ R
    rw [hx]
    exact hσR σ hσ (i x)

open _root_.ValuationSubring in
/-- The section-free part of the proof of Pop–Stix, arXiv:1111.1354v1, Theorem 27, §5.2,
pp. 18–20: the sturdy stable model of a cover, the fibers over its points, and the inertia in
the kernel of specialisation, for a valuation `W` of `Ω` over `ℤ_p`.

After replacing `E` by a finite Galois extension `E'` inside `K̃`, the curve `X'` of `E'` has a
stable model over the integers of its field of constants which is sturdy (Lemma 28, after
Mochizuki, Lemma 2.9) and whose distinct components meet at most once (Lemma 11). It exists by
the stable reduction theorem (Deligne–Mumford; Q. Liu, *Algebraic Geometry and Arithmetic
Curves*, Theorem 10.4.3), and `Gal(Ω/F)` acts on it by uniqueness. `C` is its set of components
and `S` the set of those through the image `y` of the center of `W`; a point of a stable curve
lies on at most two. A singleton `T` selects the generic point of its component, a pair the
unique common node. `Y` is the fiber over that point in an equivariant regular model dominating
the stable model and the graph of the map given by `D` (Lemma 32); the latter gives the charts.

`N` is the preimage of the kernel `N_{X'|𝒳'}` of specialisation, `V = N_{X'|𝒳'}^{ab} ⊗ ℚ_ℓ`
with `Gal(Ω/F)` acting by conjugation through `ψ`, `ρ` is the natural map, and `I α` is spanned
by the images of the inertia groups of the prolongations of `α`. Independence is the computation
(2.6) behind Proposition 4, since all components have positive genus. The inertia of `W` maps
into the span of the components through `y` by Corollary 10 and Proposition 17. With `m` the
exponent of `Gal(E'/F)`, `τ ^ m` lies in the inertia of `W` over `E'`. The map from `N` to the
tame inertia `ℤ_ℓ(1)` of `k` (p. 19) is injective on pro-`ℓ` elements of `I_k`. By Lemma 30 the
intersection of `N` with the image of `I_k` under a section has procyclic maximal pro-`ℓ`
quotient, so its image in `V` lies on a line. Here it suffices to use the quotient with
one coordinate per component and, in each fiber, a single invariant valuation center. -/
theorem exists_sturdy_model_inertia (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F)
    (E : IntermediateField F (Ω F)) [FiniteDimensional F E] [IsGalois F E]
    (het : E ≤ IntermediateField.fixedField (inertiaKernel k F))
    (D : Finset (Ω F)) (hne : D.Nonempty) (h0 : 0 ∉ D) (hD : ∀ d ∈ D, d ∈ E)
    (hgal : ∀ (σ : Gal(Ω F / F)) d, σ d ∈ D ↔ d ∈ D)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (W : ValuationSubring (Ω F))
    (hA : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) :
    let A := {x : Ω F | ∃ a : ℚ_[p], ‖a‖ ≤ 1 ∧ x = algebraMap k (Ω F) (algebraMap ℚ_[p] k a)}
    let Ik := (inertiaSubgroup k (W.comap (algebraMap (Kbar k F) (Ω F)))).map
      (Subgroup.subtype _)
    ∃ (C : Type) (_ : Finite C) (_ : MulAction Gal(Ω F / F) C) (S : Finset C)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[ℓ] V)
      (ψ : Gal(Ω F / F) →* (V ≃ₗ[ℚ_[ℓ]] V)) (I : C → Submodule ℚ_[ℓ] V)
      (N : Subgroup Gal(Ω F / F)) (hN : N.Normal) (ρ : N →* Multiplicative V) (m : ℕ),
      (∀ σ ∈ inertiaKernel k F, ∀ c : C, σ • c = c) ∧ S.card ≤ 2 ∧
      (∀ T : Finset C, T.Nonempty → T ⊆ S → ∃ Y : CenterTree A p D,
        ∀ σ : Gal(Ω F / F), (∀ c, σ • c ∈ T ↔ c ∈ T) → Y.Lifts σ.toRingEquiv) ∧
      iSupIndep I ∧ (∀ σ c, I (σ • c) = (I c).map (ψ σ).toLinearMap) ∧
      (∀ σ (n : N), (ρ ⟨σ * n * σ⁻¹, hN.conj_mem _ n.2 σ⟩).toAdd = ψ σ (ρ n).toAdd) ∧
      0 < m ∧ (∀ τ ∈ inertiaSubgroup F W, (τ : Gal(Ω F / F)) ^ m ∈ N) ∧
      (∀ τ ∈ inertiaSubgroup F W, ∀ h : (τ : Gal(Ω F / F)) ∈ N,
        (ρ ⟨τ, h⟩).toAdd ∈ ⨆ c ∈ S, I c) ∧
      (∀ n : N, res k F n ∈ Ik → res k F n ≠ 1 →
        (∀ U : OpenNormalSubgroup (GK k F), ∃ j : ℕ,
          orderOf (QuotientGroup.mk' U.toSubgroup (res k F n)) = ℓ ^ j) →
        (ρ n).toAdd ≠ 0) ∧
      ∀ t : GaloisSection k F, ∃ v : V, ∀ (n : N) (g h : GK k F), h ∈ Ik →
        ((n : Gal(Ω F / F)) : Pi1 k F) = t.toHom (g * h * g⁻¹) → (ρ n).toAdd ∈ ℚ_[ℓ] ∙ v := by
  intro A Ik
  -- The fixed valuation yields a chart for any finite family on E.
  clear hgal
  let R := W.comap (algebraMap (Kbar k F) (Ω F))
  have hpR : (p : Kbar k F)⁻¹ ∉ R := by
    change algebraMap (Kbar k F) (Ω F) (p : Kbar k F)⁻¹ ∉ W
    simpa only [map_inv₀, map_natCast] using hp
  obtain ⟨χ, hχ, hc⟩ := exists_inertia_padic_character p k (Kbar k F) R hpR ℓ hℓ
  obtain ⟨C, _, _, S, H, N, hN, hr, ω, ρ, hH, hfix, hS, hval, hcl, hρ, hker, hconj,
    hIN, hoff, hsum⟩ := exists_sturdy_specialization_coordinates p k F hF hg E het
      ℓ hℓ W hA hp χ hχ
  have htree (T : Finset C) (hT : T.Nonempty) (hTS : T ⊆ S) :
      ∃ Y : CenterTree A p D, ∀ σ : Gal(Ω F / F),
        (∀ c, σ • c ∈ T ↔ c ∈ T) → Y.Lifts σ.toRingEquiv := by
    obtain ⟨V, hAV, hpV, hσV⟩ := hval T hT hTS
    have hconst : A ⊆ (V.toLocalSubring.map (algebraMap E (Ω F))).toSubring := by
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨_, hAV a ha, ?_⟩
      rw [← IsScalarTower.algebraMap_apply F E (Ω F),
        ← IsScalarTower.algebraMap_apply k F (Ω F)]
    obtain ⟨Y, hY⟩ := exists_centerTree_of_valuation p A D hne h0 hD V hconst hpV
    exact ⟨Y, fun σ hσ => hY σ (hσV σ hσ)⟩
  refine ⟨C, inferInstance, inferInstance, S, C → ℚ_[ℓ], inferInstance, inferInstance,
    componentTwist ω, (fun c => ℚ_[ℓ] ∙ Pi.basisFun ℚ_[ℓ] C c), N, hN, ρ, H.toSubgroup.index,
    fun σ hσ => hfix σ (hH hσ), hS, htree,
    (Pi.basisFun ℚ_[ℓ] C).linearIndependent.iSupIndep_span_singleton, map_component_axis ω,
    ?_, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, ?_, ?_, ?_,
    exists_section_inertia_line χ hχ hc hcl hr ρ hρ hker⟩
  · intro σ n
    ext c
    have h := hconj σ n (σ⁻¹ • c)
    rw [smul_inv_smul] at h
    exact h
  · intro τ hτ
    apply hIN (τ ^ H.toSubgroup.index) (pow_mem hτ _)
    exact H.toSubgroup.pow_index_mem _
  · intro τ hτ h
    exact mem_component_sum S _ (hoff τ hτ h)
  · intro n _ hne hpro hz
    apply ne_zero_of_tame_character χ hc ⟨res k F n, hr n⟩ hne hpro
    rw [← hsum, hz]
    simp


open _root_.ValuationSubring in
/-- The model and inertia data in the proof of Pop–Stix, arXiv:1111.1354v1,
Theorem 27, §5.2, pp. 18–20, from a valuation `w̃` as in Theorem 25. As there,
`W` prolongs `w̃` to `Ω`, `P` is an `ℓ`-Sylow subgroup of `G_k`, and `s` sends
`P` into the decomposition group and `P ∩ I_k` into the inertia group of `W`.

Refine the finite Galois étale cover equivariantly, dominating the graph of
the projective map. Lemmas 11 and 28 give a sturdy stable model whose distinct
components meet at most once. Take the components through the image `y` of
the center of `W`.

In the logarithmic specialization kernel, use one inertia summand for each
positive-genus component, grouping the prolongations of that component. The
proof of Proposition 4, p. 8, gives independence since the relations project
injectively to the rational-component part. The image of `s(P ∩ I_k)` in tame
base inertia and Lemma 30 give a common nonzero line. Corollary 10 and
Proposition 17 put a nonzero multiple in each translated sum.

A singleton selects the generic point of its component. A pair selects the
unique common node. The stabilizer acts on the fiber over that point in the
refinement, as in Lemma 32. The extended projective map gives the local
charts at every center. This needs further decomposition. -/
theorem exists_sturdy_centers_of_detecting_valuation (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F]
    [Algebra k F] (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F)
    (s : GaloisSection k F)
    (E : IntermediateField F (Ω F)) [FiniteDimensional F E] [IsGalois F E]
    (het : E ≤ IntermediateField.fixedField (inertiaKernel k F))
    (D : Finset (Ω F)) (hne : D.Nonempty) (h0 : 0 ∉ D) (hD : ∀ d ∈ D, d ∈ E)
    (hgal : ∀ (σ : Gal(Ω F / F)) d, σ d ∈ D ↔ d ∈ D)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (W : ValuationSubring (Ω F))
    (hA : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (P : Subgroup (GK k F)) (hPc : IsClosed (P : Set (GK k F)))
    (hPs : ∀ U : OpenNormalSubgroup (GK k F), ∃ Q : Sylow ℓ (GK k F ⧸ U.toSubgroup),
      P.map (QuotientGroup.mk' U.toSubgroup) = Q)
    (hPD : ∀ g ∈ P, ∃ τ ∈ decompositionSubgroup F W, (τ : Pi1 k F) = s.toHom g)
    (hPI : ∀ g ∈ P, g ∈ (inertiaSubgroup k (W.comap (algebraMap (Kbar k F) (Ω F)))).map
        (Subgroup.subtype _) →
      ∃ τ ∈ inertiaSubgroup F W, ((τ : Gal(Ω F / F)) : Pi1 k F) = s.toHom g) :
    let A := {x : Ω F | ∃ a : ℚ_[p], ‖a‖ ≤ 1 ∧ x = algebraMap k (Ω F) (algebraMap ℚ_[p] k a)}
    ∃ (C : Type) (_ : Finite C) (_ : MulAction (GK k F) C) (S : Finset C),
      S.card ≤ 2 ∧ SupportsTameInertia (G := GK k F) p S ∧
        ∀ T : Finset C, T.Nonempty → T ⊆ S →
          ∃ Y : CenterTree A p D, ∀ (g : GK k F) (σ : Gal(Ω F / F)),
            (σ : Pi1 k F) = s.toHom g → (∀ i, g • i ∈ T ↔ i ∈ T) → Y.Lifts σ.toRingEquiv := by
  intro A
  obtain ⟨C, _, _, S, V, _, _, ψ, I, N, hN, ρ, m, hker, hS, htree, hi, hI, hρ, hm, hmN, hcor,
    htame, hline⟩ := exists_sturdy_model_inertia p k F hF hg E het D hne h0 hD hgal ℓ hℓ W hA hp
  -- `G_k` acts on the components through `s`.
  let φ : Pi1 k F →* Equiv.Perm C := QuotientGroup.lift (inertiaKernel k F)
    (MulAction.toPermHom Gal(Ω F / F) C)
    fun σ hσ => MonoidHom.mem_ker.mpr (Equiv.ext fun c => hker σ hσ c)
  let _ : MulAction (GK k F) C := MulAction.compHom C (φ.comp s.toHom.toMonoidHom)
  have hsmul (g : GK k F) (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 k F) = s.toHom g) (c : C) :
      g • c = σ • c := by
    change φ (s.toHom g) c = σ • c
    rw [← hσ]
    rfl
  refine ⟨C, inferInstance, inferInstance, S, hS, ?_, fun T hT hTS => ?_⟩
  swap
  · obtain ⟨Y, hY⟩ := htree T hT hTS
    exact ⟨Y, fun g σ hσ hgT => hY σ fun c => hsmul g σ hσ c ▸ hgT c⟩
  -- The tame inertia line: `Θ_ℓ ∩ I_W`, raised into the kernel of specialisation.
  let R := W.comap (algebraMap (Kbar k F) (Ω F))
  have hR (a : ℚ_[p]) (ha : ‖a‖ ≤ 1) :
      algebraMap k (Kbar k F) (algebraMap ℚ_[p] k a) ∈ R := hA a ha
  have hpR : (p : Kbar k F)⁻¹ ∉ R := by
    change algebraMap (Kbar k F) (Ω F) (p : Kbar k F)⁻¹ ∉ W
    simpa only [map_inv₀, map_natCast] using hp
  obtain ⟨g₀, hg₀P, hg₀I, hg₀⟩ :=
    exists_mem_sylow_inertia_not_isOfFinOrder p k (Kbar k F) R hR hpR ℓ hℓ P hPc hPs
  obtain ⟨τ, hτ, hτs⟩ := hPI g₀ hg₀P hg₀I
  have hres : res k F τ = g₀ := s.isSection g₀ τ hτs
  let x : N := ⟨(τ : Gal(Ω F / F)) ^ m, hmN τ hτ⟩
  have hxres : res k F x = g₀ ^ m := by
    change res k F ((τ : Gal(Ω F / F)) ^ m) = _
    rw [map_pow, hres]
  have hx0 : (ρ x).toAdd ≠ 0 := by
    refine htame x (hxres ▸ pow_mem hg₀I m) ?_ fun U => ?_
    · rw [hxres]
      exact fun h => hg₀ (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, h⟩)
    · obtain ⟨Q, hQ⟩ := hPs U
      have hmem : QuotientGroup.mk' U.toSubgroup (res k F x) ∈ (Q : Subgroup _) := by
        rw [← hQ, hxres]
        exact Subgroup.mem_map_of_mem _ (pow_mem hg₀P m)
      obtain ⟨j, hj⟩ := IsPGroup.iff_orderOf.mp Q.isPGroup' ⟨_, hmem⟩
      exact ⟨j, by rw [← hj, Subgroup.orderOf_mk]⟩
  have hxS : (ρ x).toAdd ∈ ⨆ c ∈ S, I c := by
    have h := hcor (τ ^ m) (pow_mem hτ m) (by simpa only [SubgroupClass.coe_pow] using x.2)
    have hx : (⟨((τ ^ m : decompositionSubgroup F W) : Gal(Ω F / F)), by
        simpa only [SubgroupClass.coe_pow] using x.2⟩ : N) = x :=
      Subtype.ext (SubgroupClass.coe_pow τ m)
    rwa [hx] at h
  obtain ⟨v, hv⟩ := hline s
  have hxv : (ρ x).toAdd ∈ ℚ_[ℓ] ∙ v := by
    refine hv x 1 (g₀ ^ m) (pow_mem hg₀I m) ?_
    change ((τ : Gal(Ω F / F)) ^ m : Pi1 k F) = _
    rw [hτs, one_mul, inv_one, mul_one, map_pow]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxv
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [← ha, zero_smul])
  refine ⟨ℓ, inferInstance, hℓ, V, inferInstance, inferInstance, I,
    LinearMap.toSpanSingleton ℚ_[ℓ] V (ρ x).toAdd, hi, fun h => hx0 ?_, fun g => ?_⟩
  · simpa using LinearMap.congr_fun h 1
  -- Conjugating by a lift of `s(g)` moves the line into the translated sum.
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s.toHom g)
  let y : N := ⟨σ * x * σ⁻¹, hN.conj_mem _ x.2 σ⟩
  have hy : (ρ y).toAdd = ψ σ (ρ x).toAdd := hρ σ x
  have hyv : (ρ y).toAdd ∈ ℚ_[ℓ] ∙ v := by
    refine hv y g (g₀ ^ m) (pow_mem hg₀I m) ?_
    change ((σ * (τ : Gal(Ω F / F)) ^ m * σ⁻¹ : Gal(Ω F / F)) : Pi1 k F) = _
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow,
      hσ, hτs, map_mul, map_mul, map_inv, map_pow]
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hyv
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, hy] at hb
    exact hx0 ((ψ σ).map_eq_zero_iff.mp hb.symm)
  refine ⟨b / a, div_ne_zero hb0 ha0, ?_⟩
  have hf : LinearMap.toSpanSingleton ℚ_[ℓ] V (ρ x).toAdd (b / a) = ψ σ (ρ x).toAdd := by
    rw [LinearMap.toSpanSingleton_apply, ← hy, ← hb, ← ha, smul_smul, div_mul_cancel₀ _ ha0]
  have hmap : (⨆ c ∈ S, I c).map (ψ σ).toLinearMap = ⨆ c ∈ S, I (g • c) := by
    simp only [Submodule.map_iSup, hsmul g σ hσ, hI]
  rw [hf, ← hmap]
  exact Submodule.mem_map_of_mem hxS

/-- The model and inertia data in the proof of Pop–Stix, *Arithmetic in the
fundamental group of a p-adic curve*, arXiv:1111.1354v1, Theorem 27, §5.2.
Refine the finite Galois étale cover equivariantly, dominating the graph of
the projective map. Lemmas 11 and 28 give a sturdy stable model whose distinct
components meet at most once. Take the components through the image of the
center from Theorem 25.

In the logarithmic specialization kernel, use one inertia summand for each
positive-genus component, grouping the prolongations of that component. The
proof of Proposition 4, p. 8, gives independence since the relations project
injectively to the rational-component part. Projection to tame base inertia
and Lemma 30 give a common nonzero line. Corollary 10 and Proposition 17
put a nonzero multiple in each translated sum.

A singleton selects the generic point of its component. A pair selects the
unique common node. The stabilizer acts on the fiber over that point in the
refinement, as in Lemma 32. The extended projective map gives the local
charts at every center. This needs further decomposition. -/
theorem exists_sturdy_centers (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (hg : 2 ≤ genus k F) (s : GaloisSection k F)
    (E : IntermediateField F (Ω F)) [FiniteDimensional F E] [IsGalois F E]
    (het : E ≤ IntermediateField.fixedField (inertiaKernel k F))
    (D : Finset (Ω F)) (hne : D.Nonempty) (h0 : 0 ∉ D) (hD : ∀ d ∈ D, d ∈ E)
    (hgal : ∀ (σ : Gal(Ω F / F)) d, σ d ∈ D ↔ d ∈ D) :
    let A := {x : Ω F | ∃ a : ℚ_[p], ‖a‖ ≤ 1 ∧ x = algebraMap k (Ω F) (algebraMap ℚ_[p] k a)}
    ∃ (C : Type) (_ : Finite C) (_ : MulAction (GK k F) C) (S : Finset C),
      S.card ≤ 2 ∧ SupportsTameInertia (G := GK k F) p S ∧
        ∀ T : Finset C, T.Nonempty → T ⊆ S →
          ∃ Y : CenterTree A p D, ∀ (g : GK k F) (σ : Gal(Ω F / F)),
            (σ : Pi1 k F) = s.toHom g → (∀ i, g • i ∈ T ↔ i ∈ T) → Y.Lifts σ.toRingEquiv := by
  obtain ⟨ℓ, hℓp, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨W, hAW, hpW, P, hPc, hPs, hPD, hPI⟩ :=
    pop_stix_detecting_valuation p k F hF hg s ℓ (by omega)
  exact exists_sturdy_centers_of_detecting_valuation p k F hF hg s E het D hne h0 hD hgal ℓ
    (by omega) W (fun a ha => hAW ⟨a, ha, rfl⟩) hpW P hPc hPs hPD hPI

end SectionConjecture.Standard
