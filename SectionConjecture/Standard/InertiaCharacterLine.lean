import SectionConjecture.Standard.CyclicNorm
import SectionConjecture.Standard.PadicSylow
import SectionConjecture.Standard.SpecializationKernel
import SectionConjecture.Standard.ValuationInertia

/-!
# The line of `ℓ`-adic characters of local inertia

Pop and Stix, arXiv:1111.1354v1, §5.2, Lemma 30 (p. 19). Let `k` be a finite extension of `ℚ_p`
and `ℓ ≠ p` a prime. The continuous characters of the inertia group of `k` with values in `ℚ_ℓ`
all factor through the tame `ℓ`-adic coordinate, so they form a line:
`exists_eq_mul_of_ne_zero`.

The local inputs were moved here from `StableCenters.lean`, unchanged, so that
`SturdyCoordinates.lean` can use them.
-/

namespace SectionConjecture.Standard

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

/-- **The continuous `ℓ`-adic characters of the inertia group of `k` form a line** (Pop–Stix,
arXiv:1111.1354v1, §5.2, Lemma 30, p. 19). Let `ℓ ≠ p` be prime, and `θ`, `χ` continuous characters
of the inertia group of `k` with values in `ℚ_ℓ`. If `θ` is not zero, `χ` is a multiple of `θ`.
Both are trivial on the kernel of the tame `ℓ`-adic coordinate, whose elements have order prime
to `ℓ` in every finite quotient, so the pair `(θ, χ)` takes its values on a line. -/
theorem exists_eq_mul_of_ne_zero {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] {F : Type} [Field F] [Algebra k F]
    {W : ValuationSubring (Ω F)} (hW : LiesOverPadic p k W) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (θ χ : baseInertia k W →* Multiplicative ℚ_[ℓ]) (hθ : Continuous fun x => (θ x).toAdd)
    (hχ : Continuous fun x => (χ x).toAdd) {x₀ : baseInertia k W} (hx₀ : (θ x₀).toAdd ≠ 0) :
    ∃ c : ℚ_[ℓ], ∀ x, (χ x).toAdd = c * (θ x).toAdd := by
  have hcl : IsClosed (baseInertia k W : Set (GK k F)) := isClosed_inertiaIn _
  have : CompactSpace (baseInertia k W) := isCompact_iff_compactSpace.mp hcl.isCompact
  have hpR : (p : Kbar k F)⁻¹ ∉ W.comap (algebraMap (Kbar k F) (Ω F)) := by
    change algebraMap (Kbar k F) (Ω F) (p : Kbar k F)⁻¹ ∉ W
    simpa only [map_inv₀, map_natCast] using hW.2
  obtain ⟨χ₀, hχ₀, hc⟩ := exists_inertia_padic_character p k (Kbar k F) _ hpR ℓ hℓ
  let ρ : baseInertia k W →* Multiplicative (ℚ_[ℓ] × ℚ_[ℓ]) :=
    { toFun := fun x => .ofAdd ((θ x).toAdd, (χ x).toAdd)
      map_one' := by simp only [map_one, toAdd_one]; rfl
      map_mul' := fun x y => by simp only [map_mul, toAdd_mul]; rfl }
  have hρ : Continuous fun x => (ρ x).toAdd := hθ.prodMk hχ
  obtain ⟨v, hv⟩ := exists_line_of_padic_character χ₀ hχ₀ ρ hρ fun x hx =>
    eq_zero_of_coprime_powers (baseInertia k W).subtype continuous_subtype_val ρ hρ
      (fun y hy => by rw [(Subtype.ext hy : y = 1), map_one, toAdd_one]) x (hc x hx)
  have hv' (x) : ∃ a : ℚ_[ℓ], a * v.1 = (θ x).toAdd ∧ a * v.2 = (χ x).toAdd := by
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

end SectionConjecture.Standard
