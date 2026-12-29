import SectionConjecture.PartI.CentreAbel
import SectionConjecture.PartI.DivisorReduction
import SectionConjecture.PartI.EtaleCoverCentre

/-!
# Residue disks and sections of a good model over `𝒪_{ℂ_p}`

Let `𝒳` be a good model over `𝒪_{ℂ_p}` of a curve with function field `F`, and `O_Y` the
valuation of its special fibre, with residue field `F_0` (`IsSpecialFibreMap`). The residue disk
`]x[` of a closed point `x` of the special fibre is the set of places `Q` of `F` with a valuation
ring `W ⊆ 𝒪_Q` over `𝒪_{ℂ_p}` containing `𝒪_{𝒳,x}` (`InDisk`).

* `exists_inDisk`, `eq_of_inDisk`: the residue disks cover the places of `F` and are disjoint;
* `exists_isCentre_of_inDisk`: a point with a nonempty disk is the centre of a place of `F_0`;
* `exists_section_of_inDisk`: the centre of a place `Q ∈ ]x[` extends to a section
  `Spec 𝒪_{ℂ_p} → 𝒳` through `x`;
* `eq_of_apply_eq_of_isClosed`: a `κ`-point of `𝒳` is determined by its closed image point;
* `exists_principal_residue_eq_smul`: if `div u = p D` for a unit `u` of `O_Y`, then
  `div ū = p D₀`;
* `sum_disk_eq_zero`: if moreover `ū = 1`, the coefficients of `D` add up to `0` on every disk;
* `abelSum_eq_zero_of_forall_disk`: Abel sums of such divisors vanish for values that depend only
  on the residue disk.

These are the steps of `SplitPieces.exists_specialDivisor_of_reduction_ne_zero`
(`SpecialKummerReduction.lean`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace SectionConjecture.DivisorReduction

open SmoothProjCurve.GoodModel

section KPoint

variable {p : ℕ} [Fact p.Prime] {X : SmoothProjCurve ℂ_[p]}

/-- On an affine chart `j : Spec S → 𝒳` over `𝒪_{ℂ_p}`, a `κ`-point of `𝒳` over `𝒪_{ℂ_p}` through
`j(y)` is the point of the `𝒪_{ℂ_p}`-algebra map `ψ : S → κ` with kernel `y`. -/
theorem eq_specMap_comp_of_isClosed (𝒳 : X.GoodModel (PadicComplexInt p)) {S : Type}
    [CommRing S] [Algebra (PadicComplexInt p) S] (j : Spec (.of S) ⟶ 𝒳.sch.left)
    [IsOpenImmersion j]
    (hj : j ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) S)))
    (y : Spec (.of S)) (ψ : S →ₐ[PadicComplexInt p] κ p) (hψ : ∀ s, ψ s = 0 ↔ s ∈ y.asIdeal)
    (f : Spec (.of (κ p)) ⟶ 𝒳.sch.left)
    (hf : f ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (residue (PadicComplexInt p))))
    (hfy : f (closedPoint (κ p)) = j y) :
    f = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j := by
  have hrange : Set.range f.base ⊆ Set.range j.base := by
    rintro _ ⟨z, rfl⟩
    have hz : z = closedPoint (κ p) := Subsingleton.elim _ _
    exact ⟨y, by rw [hz, hfy]⟩
  set f' := IsOpenImmersion.lift j f hrange
  have hfac : f' ≫ j = f := IsOpenImmersion.lift_fac j f hrange
  set a := Spec.preimage f'
  have ha : Spec.map a = f' := Spec.map_preimage f'
  -- `a` is a map over `𝒪_{ℂ_p}`
  have hao : CommRingCat.ofHom (algebraMap (PadicComplexInt p) S) ≫ a =
      CommRingCat.ofHom (residue (PadicComplexInt p)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ha, ← hj, ← Category.assoc, hfac, hf]
  -- the kernel of `a` contains `y`
  have hpt : f' (closedPoint (κ p)) = y := j.isOpenEmbedding.injective
    ((congrArg (fun h ↦ h.base (closedPoint (κ p))) hfac).trans hfy)
  have hker (s : S) (hs : s ∈ y.asIdeal) : a.hom s = 0 := by
    have h1 : PrimeSpectrum.comap a.hom (closedPoint (κ p)) = y := by
      rw [← hpt, ← ha]
      rfl
    have hs' : s ∈ (PrimeSpectrum.comap a.hom (closedPoint (κ p))).asIdeal := h1 ▸ hs
    rw [PrimeSpectrum.comap_asIdeal] at hs'
    have hs'' : a.hom s ∈ maximalIdeal (κ p) := hs'
    rwa [maximalIdeal_eq_bot, Ideal.mem_bot] at hs''
  have hae : a.hom = ψ.toRingHom := by
    ext s
    obtain ⟨c, hc⟩ := residue_surjective (ψ s)
    have h1 : s - algebraMap (PadicComplexInt p) S c ∈ y.asIdeal := by
      rw [← hψ, map_sub, AlgHom.commutes, ← hc, IsLocalRing.ResidueField.algebraMap_eq,
        sub_self]
    have h2 := hker _ h1
    rw [map_sub, sub_eq_zero] at h2
    have h3 : a.hom (algebraMap (PadicComplexInt p) S c) = residue (PadicComplexInt p) c :=
      congrArg (fun g ↦ g.hom c) hao
    change a.hom s = ψ s
    rw [h2, h3, hc]
  rw [← hfac, ← ha, show a = CommRingCat.ofHom ψ.toRingHom from CommRingCat.hom_ext hae]

/-- **A `κ`-point of the model is determined by its image**, if that is a closed point: two
morphisms `Spec κ → 𝒳` over `𝒪_{ℂ_p}` with the same closed image point are equal, as `κ(x) = κ`
(`exists_algHom_of_isClosed`). -/
theorem eq_of_apply_eq_of_isClosed (𝒳 : X.GoodModel (PadicComplexInt p))
    {f g : Spec (.of (κ p)) ⟶ 𝒳.sch.left}
    (hf : f ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (residue (PadicComplexInt p))))
    (hg : g ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (residue (PadicComplexInt p))))
    (hfg : f (closedPoint (κ p)) = g (closedPoint (κ p)))
    (hc : IsClosed ({f (closedPoint (κ p))} : Set 𝒳.sch.left)) : f = g := by
  obtain ⟨S, _, _, j, _, n, _, _, _, hj, y, hy⟩ :=
    exists_openImmersion_isStandardEtale p X 𝒳 (f (closedPoint (κ p)))
  have : Algebra.FiniteType (PadicComplexInt p) S :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin n) (PadicComplexInt p)) inferInstance
      inferInstance
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_isClosed p X 𝒳 j hj _ hc y hy
  rw [eq_specMap_comp_of_isClosed 𝒳 j hj y ψ hψ f hf hy.symm,
    eq_specMap_comp_of_isClosed 𝒳 j hj y ψ hψ g hg (hy.trans hfg).symm]

end KPoint

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra ℂ_[p] F]

/-- A valuation subring `W ⊆ 𝒪_Q` over `𝒪_{ℂ_p}` consists of the elements of `𝒪_Q` whose residue
`r(f) ∈ ℂ_p` is integral: the maximal ideal of `𝒪_Q` lies in `W`. -/
theorem mem_iff_residue_mem (W : OverInt p F) (Q : TauCeti.Place ℂ_[p] F)
    (hWQ : W.1 ≤ Q.integers) (r : Q.integers →ₐ[ℂ_[p]] ℂ_[p]) (f : Q.integers) :
    (f : F) ∈ W.1 ↔ r f ∈ PadicComplexInt p := by
  -- the kernel of `r` lies in `W`
  have hker (g : Q.integers) (hg : r g = 0) : (g : F) ∈ W.1 := by
    by_contra hgW
    have hinv := (W.1.mem_or_inv_mem (g : F)).resolve_left hgW
    have hg0 : (g : F) ≠ 0 := fun h ↦ hgW (h ▸ W.1.zero_mem)
    have hu : IsUnit g := by
      exact IsUnit.of_mul_eq_one ⟨(g : F)⁻¹, hWQ hinv⟩ (Subtype.ext (mul_inv_cancel₀ hg0))
    have := hu.map r
    rw [hg] at this
    exact not_isUnit_zero this
  have hcoe (c : ℂ_[p]) : ((algebraMap ℂ_[p] Q.integers c : Q.integers) : F) =
      algebraMap ℂ_[p] F c := rfl
  have hsub : r (f - algebraMap ℂ_[p] Q.integers (r f)) = 0 := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hmem : ((f - algebraMap ℂ_[p] Q.integers (r f) : Q.integers) : F) ∈ W.1 := hker _ hsub
  push_cast [hcoe] at hmem
  constructor
  · intro hf
    have h1 : algebraMap ℂ_[p] F (r f) ∈ W.1 := by
      have := sub_mem hf hmem
      rwa [sub_sub_cancel] at this
    have h2 : r f ∈ W.1.comap (algebraMap ℂ_[p] F) := h1
    rwa [W.2] at h2
  · intro hf
    have h1 : algebraMap ℂ_[p] F (r f) ∈ W.1 := by
      have h2 : r f ∈ W.1.comap (algebraMap ℂ_[p] F) := by rwa [W.2]
      exact h2
    have := add_mem hmem h1
    rwa [sub_add_cancel] at this

/-- Two valuation subrings of `𝒪_Q` over `𝒪_{ℂ_p}` are equal. -/
theorem eq_of_le_integers (hF : TauCeti.IsFunctionField ℂ_[p] F) {W W' : OverInt p F}
    {Q : TauCeti.Place ℂ_[p] F} (hW : W.1 ≤ Q.integers) (hW' : W'.1 ≤ Q.integers) : W = W' := by
  obtain ⟨r, -⟩ := ConstantExtension.exists_isLocalHom_residue hF Q
  refine Subtype.ext (ValuationSubring.ext _ _ fun f ↦ ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩)
  · have h := (mem_iff_residue_mem W Q hW r ⟨f, hW hf⟩).mp hf
    exact (mem_iff_residue_mem W' Q hW' r ⟨f, hW hf⟩).mpr h
  · have h := (mem_iff_residue_mem W' Q hW' r ⟨f, hW' hf⟩).mp hf
    exact (mem_iff_residue_mem W Q hW r ⟨f, hW' hf⟩).mpr h

variable (OY : OverInt p F) (X : SmoothProjCurve ℂ_[p]) (𝒳 : X.GoodModel (PadicComplexInt p))
  (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
  (φ : Spec (.of OY.1) ⟶ 𝒳.sch.left) (hφ : 𝒳.IsSpecialFibreMap η OY φ)

/-- If `l : Spec W → 𝒳` extends the generic point and maps the closed point to `x`, then
`𝒪_{𝒳,x} ⊆ W`. -/
theorem localSubring_le_of_extends {W : OverInt p F} {l : Spec (.of W.1) ⟶ 𝒳.sch.left}
    (hφ : 𝒳.IsSpecialFibreMap η OY φ)
    (hl : Spec.map (CommRingCat.ofHom (algebraMap W.1 F)) ≫ l = 𝒳.genericPoint η)
    (hx : φ (closedPoint OY.1) ⤳ l (closedPoint W.1)) :
    localSubring φ (l (closedPoint W.1)) ≤ W.1.toSubring := by
  intro g hg
  obtain ⟨t, rfl⟩ := (mem_localSubring_iff hx).mp hg
  have e := Scheme.stalkTo_comp_eq_of_comp_eq (g := algebraMap W.1 F) (g' := algebraMap OY.1 F)
    (hl.trans hφ.1.symm) specializes_rfl hx
  have e' : ((Scheme.stalkTo l specializes_rfl).hom t : F) = (Scheme.stalkTo φ hx).hom t :=
    congrArg (fun f ↦ f.hom t) e
  rw [← e']
  exact ((Scheme.stalkTo l specializes_rfl).hom t).2

/-- The order of a unit `u` of `O_Y` with `div u = p D` at a place `Q` is `p D(Q)`. -/
theorem ord_eq_mul_of_principal_eq (hF : TauCeti.IsFunctionField ℂ_[p] F) {u : OY.1ˣ}
    {D : TauCeti.Divisor ℂ_[p] F} (hD : TauCeti.Divisor.principal hF (unitToField OY u) =
      (p : ℤ) • D) (Q : TauCeti.Place ℂ_[p] F) : Q.ord ((u : OY.1) : F) = p * D Q := by
  have h := congrArg (fun E : TauCeti.Divisor ℂ_[p] F ↦ E Q) hD
  simp only [Finsupp.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact (TauCeti.Divisor.coeff_principal hF (unitToField OY u) Q).symm

include hη hφ

/-- **Every place lies in a residue disk**: a place `Q` of `F` lies in the disk `]x[` of a closed
point `x` of the special fibre. -/
theorem exists_inDisk (Q : TauCeti.Place ℂ_[p] F) :
    ∃ x : 𝒳.sch.left, φ (closedPoint OY.1) ⤳ x ∧ IsClosed ({x} : Set 𝒳.sch.left) ∧
      InDisk φ x Q := by
  -- a valuation subring `W ⊆ 𝒪_Q` over `𝒪_{ℂ_p}`
  let A : Subring F := (PadicComplexInt p).toSubring.map (algebraMap ℂ_[p] F)
  let i : PadicComplexInt p →+* A :=
    ((algebraMap ℂ_[p] F).comp (PadicComplexInt p).subtype).codRestrict A
      fun a ↦ ⟨a, a.2, rfl⟩
  have hi_surj : Function.Surjective i := by
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  have : Nontrivial A := ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  have : IsLocalRing A := IsLocalRing.of_surjective' i hi_surj
  have : IsLocalHom i := by
    refine ⟨fun a ha ↦ ?_⟩
    obtain ⟨b, hb⟩ := ha.exists_left_inv
    obtain ⟨c, rfl⟩ := hi_surj b
    have h1 : (c : ℂ_[p]) * a = 1 := (algebraMap ℂ_[p] F).injective (by
      rw [map_mul, map_one]
      exact congrArg Subtype.val hb)
    exact IsUnit.of_mul_eq_one c (Subtype.ext (by rw [mul_comm]; exact h1))
  have hAQ : A ≤ Q.integers.toSubring := by
    rintro _ ⟨a, -, rfl⟩
    exact Q.algebraMap_mem_integers a
  obtain ⟨W, -, hWQ⟩ := exists_overInt_le_of_localSubring A i (fun _ ↦ rfl) Q.integers hAQ
  by_cases hW : W = OY
  · subst hW
    obtain ⟨y, hy, hyc, hle⟩ := exists_closed_specialization_localSubring_le (φ := φ)
      (φ (closedPoint W.1)) specializes_rfl
    exact ⟨y, hy, hyc, W, hWQ, hle.trans (localSubring_le φ _)⟩
  · obtain ⟨l, hl, hlc⟩ := exists_extends_isClosed_of_ne hη
      ((𝒳.isSpecialFibreValuation_iff η OY).mpr ⟨φ, hφ⟩) hW
    have hx : φ (closedPoint OY.1) ⤳ l (closedPoint W.1) :=
      hφ.2.1 _ (apply_closedPoint_of_extends hl)
    exact ⟨_, hx, hlc, W, hWQ, localSubring_le_of_extends OY X 𝒳 η φ hφ hl hx⟩

/-- **Residue disks are disjoint**: a place lies in the disk of at most one point of the special
fibre. -/
theorem eq_of_inDisk (hF : TauCeti.IsFunctionField ℂ_[p] F) {x x' : 𝒳.sch.left}
    (hx : φ (closedPoint OY.1) ⤳ x) (hx' : φ (closedPoint OY.1) ⤳ x')
    {Q : TauCeti.Place ℂ_[p] F} (h : InDisk φ x Q) (h' : InDisk φ x' Q) : x = x' := by
  by_contra hne
  obtain ⟨W, hWQ, hW⟩ := h
  obtain ⟨W', hW'Q, hW'⟩ := h'
  obtain rfl := eq_of_le_integers hF hWQ hW'Q
  have hWY : W = OY := eq_of_le_localSubring p OY X 𝒳 η hη φ hφ x x' hx hx' hne W hW hW'
  obtain ⟨π, hπY, hπQ, -⟩ :=
    exists_ord_eq_one_of_le_localSubring p OY X 𝒳 η hη φ hφ x hx Q ⟨W, hWQ, hW⟩
  -- `π⁻¹ ∈ O_Y = W ⊆ 𝒪_Q`, against `ord_Q π = 1`
  have hinv : ((π : F))⁻¹ ∈ OY.1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hπY, inv_one]
  have := Q.mem_integers_iff_ord_nonneg.mp (hWQ (hWY ▸ hinv))
  rw [TauCeti.Place.ord_inv, hπQ] at this
  omega

/-- **A point with a nonempty residue disk is the centre of a place of `F_0`.** If a place `Q` of
`F` lies in the disk of a point `x ≠ ξ` of the special fibre, then some place `P` of `F_0` is
centred at `x`: a valuation ring of `F_0` dominating the residues of `𝒪_{𝒳,x}` is not `F_0`,
since the residue of the equation `π_Q` of the section through `Q` is a nonzero nonunit. -/
theorem exists_isCentre_of_inDisk (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1))
    {x : 𝒳.sch.left} (hx : φ (closedPoint OY.1) ⤳ x) {Q : TauCeti.Place ℂ_[p] F}
    (hQ : InDisk φ x Q) : ∃ P : TauCeti.Place (κ p) (ResidueField OY.1), IsCentre φ x P := by
  let f : 𝒳.sch.left.presheaf.stalk x →+* ResidueField OY.1 :=
    (residue OY.1).comp (Scheme.stalkTo φ hx).hom
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  -- the elements of `𝒪_{𝒳,x}` have residues in `V`
  have hres (g : F) (hg : g ∈ localSubring φ x) :
      residue OY.1 ⟨g, localSubring_le φ x hg⟩ ∈ V := by
    obtain ⟨t, rfl⟩ := (mem_localSubring_iff hx).mp hg
    exact hV t
  -- the equation `π` of the section through `Q`
  obtain ⟨π, hπY, hπQ, hπ⟩ :=
    exists_ord_eq_one_of_le_localSubring p OY X 𝒳 η hη φ hφ x hx Q hQ
  have hπOY : (π : F) ∈ OY.1 := by
    rw [← ValuationSubring.valuation_le_one_iff, hπY]
  have hπx : (π : F) ∈ localSubring φ x := by
    refine mem_localSubring_of_forall_ord_nonneg p OY X 𝒳 η hη φ hφ x hx _ hπOY fun Q' hQ' ↦ ?_
    by_cases h : Q' = Q
    · rw [h, hπQ]; exact zero_le_one
    · rw [hπ Q' hQ' h]
  obtain ⟨t, ht⟩ := (mem_localSubring_iff hx).mp hπx
  have hV_ne : V ≠ ⊤ := by
    intro hVtop
    -- `f t` is a unit of `V = F_0`, hence `t` is a unit of `𝒪_{𝒳,x}`
    have hft : f t ≠ 0 := by
      have hu : IsUnit ((Scheme.stalkTo φ hx).hom t) := by
        refine (ValuationSubring.valuation_eq_one_iff OY.1 _).mpr ?_
        rw [ht, hπY]
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu
    have hu : IsUnit (f.codRestrict V.toSubring hV t) := by
      refine IsUnit.of_mul_eq_one ⟨(f t)⁻¹, hVtop ▸ trivial⟩ (Subtype.ext ?_)
      exact mul_inv_cancel₀ hft
    have htu : IsUnit t := hloc.map_nonunit t hu
    -- so `π⁻¹ ∈ 𝒪_{𝒳,x} ⊆ W ⊆ 𝒪_Q`, against `ord_Q π = 1`
    obtain ⟨W, hWQ, hW⟩ := hQ
    have hinv : (π : F)⁻¹ ∈ localSubring φ x := by
      refine (mem_localSubring_iff hx).mpr ⟨htu.unit⁻¹.1, ?_⟩
      have h1 : ((Scheme.stalkTo φ hx).hom (htu.unit⁻¹.1) : F) * π = 1 := by
        rw [← ht, ← Subring.coe_mul, ← map_mul, IsUnit.val_inv_mul, map_one, Subring.coe_one]
      exact eq_inv_of_mul_eq_one_left h1
    have := Q.mem_integers_iff_ord_nonneg.mp (hWQ (hW hinv))
    rw [TauCeti.Place.ord_inv, hπQ] at this
    omega
  -- the constants lie in `V`
  have hk (c : κ p) : algebraMap (κ p) (ResidueField OY.1) c ∈ V := by
    obtain ⟨a, rfl⟩ := residue_surjective c
    have haY : algebraMap ℂ_[p] F a ∈ OY.1 := by
      have : (a : ℂ_[p]) ∈ OY.1.comap (algebraMap ℂ_[p] F) := by rw [OY.2]; exact a.2
      exact this
    rw [← residue_algebraMap_eq OY a haY]
    refine hres _ (mem_localSubring_of_forall_ord_nonneg p OY X 𝒳 η hη φ hφ x hx _ haY
      fun Q' _ ↦ ?_)
    rw [TauCeti.Place.ord_algebraMap]
  obtain ⟨P, hP, -⟩ := TauCeti.Place.existsUnique_integers_eq hF0 hk hV_ne
  refine ⟨P, fun g hg ↦ ?_⟩
  rw [← TauCeti.Place.mem_integers_iff_ord_nonneg, hP]
  exact hres g hg

/-- **The section through a place.** If a place `Q` of `F` lies in the disk `]x[` of a point `x`
of the special fibre, the centre of `Q` extends to a section `s : Spec 𝒪_{ℂ_p} → 𝒳` through `x`:
the extension `Spec W → 𝒳` of the generic point to a valuation ring `W ⊆ 𝒪_Q` over `𝒪_{ℂ_p}`,
composed with the residue map `W → 𝒪_{ℂ_p}` of `Q`. -/
theorem exists_section_of_inDisk (hF : TauCeti.IsFunctionField ℂ_[p] F) {x : 𝒳.sch.left}
    (hx : φ (closedPoint OY.1) ⤳ x) {Q : TauCeti.Place ℂ_[p] F} (hQ : InDisk φ x Q) :
    ∃ s : Spec (.of (PadicComplexInt p)) ⟶ 𝒳.sch.left, s ≫ 𝒳.sch.hom = 𝟙 _ ∧
      s (closedPoint (PadicComplexInt p)) = x ∧
      Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p])) ≫ s =
        (placeCentre hF η Q).left ≫ 𝒳.generic.inv.left ≫ Limits.pullback.fst _ _ := by
  obtain ⟨W, hWQ, hW⟩ := hQ
  obtain ⟨l, hl, -⟩ := exists_extends_of_localSubring_le hφ.1 hx hW
  have hz : φ (closedPoint OY.1) ⤳ l (closedPoint W.1) :=
    hφ.2.1 _ (apply_closedPoint_of_extends hl)
  have hlx : l (closedPoint W.1) = x :=
    (eq_of_inDisk OY X 𝒳 η hη φ hφ hF hx hz ⟨W, hWQ, hW⟩
      ⟨W, hWQ, localSubring_le_of_extends OY X 𝒳 η φ hφ hl hz⟩).symm
  -- the residue map `r` of `Q`, restricted to `W`
  let r := (ConstantExtension.exists_isLocalHom_residue hF Q).choose
  have hr : IsLocalHom r.toRingHom :=
    (ConstantExtension.exists_isLocalHom_residue hF Q).choose_spec
  let i := ValuationSubring.inclusion W.1 Q.integers hWQ
  let rW : W.1 →+* PadicComplexInt p :=
    (r.toRingHom.comp i).codRestrict (PadicComplexInt p) fun w ↦
      (mem_iff_residue_mem W Q hWQ r (i w)).mp w.2
  have hrW : IsLocalHom rW := by
    refine ⟨fun w hw ↦ ?_⟩
    obtain ⟨v, hv⟩ := hw.exists_right_inv
    have hv' : r (i w) * v = 1 := congrArg Subtype.val hv
    have hu : IsUnit (i w) := hr.map_nonunit _ (IsUnit.of_mul_eq_one v hv')
    have hinv : r ↑hu.unit⁻¹ = v := by
      calc r ↑hu.unit⁻¹ = r ↑hu.unit⁻¹ * (r (i w) * v) := by rw [hv', mul_one]
        _ = r (↑hu.unit⁻¹ * ↑hu.unit) * v := by rw [map_mul, mul_assoc]; rfl
        _ = v := by rw [Units.inv_mul, map_one, one_mul]
    have hmem : ((↑hu.unit⁻¹ : Q.integers) : F) ∈ W.1 :=
      (mem_iff_residue_mem W Q hWQ r _).mpr (hinv ▸ v.2)
    refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_)
    show ((i w * ↑hu.unit⁻¹ : Q.integers) : F) = 1
    rw [IsUnit.mul_val_inv]
    rfl
  have hsec : rW.comp (integralMap W.2) = RingHom.id _ := by
    ext a
    exact (congrArg r (Subtype.ext rfl)).trans (r.commutes (a : ℂ_[p]))
  -- `Spec 𝒪_Q → 𝒳` through `W` is the lift of the generic point to `𝒪_Q`
  let l₀ := (exists_valuativeLift Q.integers η).choose
  have hl₀ : Spec.map (CommRingCat.ofHom (algebraMap Q.integers F)) ≫ l₀.left = η.left :=
    congrArg (fun f ↦ f.left) (exists_valuativeLift Q.integers η).choose_spec
  have key : Spec.map (CommRingCat.ofHom i) ≫ l =
      l₀.left ≫ 𝒳.generic.inv.left ≫ Limits.pullback.fst _ _ := by
    have := isDominant_specMap_algebraMap Q.integers
    refine ext_of_isDominant_of_isSeparated 𝒳.sch.hom ?_
      (Spec.map (CommRingCat.ofHom (algebraMap Q.integers F))) ?_
    · have h1 : 𝒳.generic.inv.left ≫ Limits.pullback.snd 𝒳.sch.hom
          (Spec.map (CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p]))) =
          X.toOver.hom :=
        Over.w 𝒳.generic.inv
      have h2 : l₀.left ≫ X.toOver.hom =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ_[p] Q.integers)) := Over.w l₀
      rw [Category.assoc, comp_hom_of_extends hl, Category.assoc, Category.assoc,
        Limits.pullback.condition, reassoc_of% h1, reassoc_of% h2, ← Spec.map_comp,
        ← Spec.map_comp]
      rfl
    · rw [← Category.assoc, ← Spec.map_comp]
      have e1 : CommRingCat.ofHom i ≫ CommRingCat.ofHom (algebraMap Q.integers F) =
          CommRingCat.ofHom (algebraMap W.1 F) := rfl
      rw [e1, hl, SmoothProjCurve.GoodModel.genericPoint, reassoc_of% hl₀]
  refine ⟨Spec.map (CommRingCat.ofHom rW) ≫ l, ?_, ?_, ?_⟩
  · rw [Category.assoc, comp_hom_of_extends hl, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      hsec, CommRingCat.ofHom_id, Spec.map_id]
  · have : IsLocalHom (CommRingCat.ofHom rW).hom := hrW
    show l (Spec.map (CommRingCat.ofHom rW) (closedPoint (PadicComplexInt p))) = x
    rw [Spec_closedPoint, hlx]
  · have e2 : CommRingCat.ofHom rW ≫ CommRingCat.ofHom (algebraMap (PadicComplexInt p) ℂ_[p]) =
        CommRingCat.ofHom i ≫ CommRingCat.ofHom r.toRingHom := rfl
    rw [← Category.assoc, ← Spec.map_comp, e2, Spec.map_comp, Category.assoc, key]
    rfl

/-- **The divisor of the residue is the reduction of the divisor**, in the case `div u = p D`:
`div ū = p D₀` for a divisor `D₀` of `F_0`. At the place `P` centred at `x`, `ord_P ū` is the sum
of the orders `p D(Q)` of `u` over the disk `]x[` (`ord_residue_eq_sum`). -/
theorem exists_principal_residue_eq_smul (hF : TauCeti.IsFunctionField ℂ_[p] F)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) {u : OY.1ˣ}
    {D : TauCeti.Divisor ℂ_[p] F}
    (hD : TauCeti.Divisor.principal hF (unitToField OY u) = (p : ℤ) • D) :
    ∃ D₀ : TauCeti.Divisor (κ p) (ResidueField OY.1),
      TauCeti.Divisor.principal hF0 (Units.map (residue OY.1 : OY.1 →* ResidueField OY.1) u) =
        (p : ℤ) • D₀ := by
  classical
  set f := Units.map (residue OY.1 : OY.1 →* ResidueField OY.1) u
  refine ⟨Finsupp.mapRange (· / (p : ℤ)) (Int.zero_ediv _) (TauCeti.Divisor.principal hF0 f),
    Finsupp.ext fun P ↦ ?_⟩
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  have hc : (TauCeti.Divisor.principal hF0 f) P = P.ord (residue OY.1 (u : OY.1)) :=
    TauCeti.Divisor.coeff_principal hF0 f P
  rw [hc]
  refine (Int.mul_ediv_cancel' ?_).symm
  obtain ⟨x, hx, hxc, hP⟩ := exists_isCentre p OY X 𝒳 η hη φ hφ hF0 P
  rw [ord_residue_eq_sum OY X 𝒳 η hη φ hφ hF hF0 x hx hxc P hP u
    (D.support.filter (InDisk φ x)) (fun Q hQ ↦ (Finset.mem_filter.mp hQ).2) fun Q hQ hQS ↦ ?_]
  · simp only [ord_eq_mul_of_principal_eq OY hF hD]
    rw [← Finset.mul_sum]
    exact dvd_mul_right _ _
  · have hDQ : D Q = 0 := by
      by_contra h
      exact hQS (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, hQ⟩)
    rw [ord_eq_mul_of_principal_eq OY hF hD, hDQ, mul_zero]

open Classical in
/-- **A divisor `E` with `p E = div u`, `ū = 1`, has degree zero on every residue disk**: at the
place `P` centred at `x`, `0 = ord_P ū = p Σ_{Q ∈ ]x[} E(Q)` (`ord_residue_eq_sum`). -/
theorem sum_disk_eq_zero (hF : TauCeti.IsFunctionField ℂ_[p] F)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) {x : 𝒳.sch.left}
    (hx : φ (closedPoint OY.1) ⤳ x) (hxc : IsClosed ({x} : Set 𝒳.sch.left))
    {Q₀ : TauCeti.Place ℂ_[p] F} (hQ₀ : InDisk φ x Q₀) {u : OY.1ˣ}
    (hu : residue OY.1 (u : OY.1) = 1) {E : TauCeti.Divisor ℂ_[p] F}
    (hE : TauCeti.Divisor.principal hF (unitToField OY u) = (p : ℤ) • E) :
    ∑ Q ∈ E.support.filter (InDisk φ x), E Q = 0 := by
  classical
  obtain ⟨P, hP⟩ := exists_isCentre_of_inDisk OY X 𝒳 η hη φ hφ hF0 hx hQ₀
  have h := ord_residue_eq_sum OY X 𝒳 η hη φ hφ hF hF0 x hx hxc P hP u
    (E.support.filter (InDisk φ x)) (fun Q hQ ↦ (Finset.mem_filter.mp hQ).2) fun Q hQ hQS ↦ by
      have hEQ : E Q = 0 := by
        by_contra h
        exact hQS (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, hQ⟩)
      rw [ord_eq_mul_of_principal_eq OY hF hE, hEQ, mul_zero]
  simp only [ord_eq_mul_of_principal_eq OY hF hE, hu, TauCeti.Place.ord_one,
    ← Finset.mul_sum] at h
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact (mul_eq_zero.mp h.symm).resolve_left hp

open Classical in
/-- **Abel sums of divisors of degree zero on every residue disk**: if `R(Q)` depends only on the
residue disk of `Q`, and the coefficients of `E` add up to `0` on every residue disk, then
`Σ_Q E(Q) R(Q) = 0`: group the places by their disks, which are disjoint and cover all places. -/
theorem abelSum_eq_zero_of_forall_disk (hF : TauCeti.IsFunctionField ℂ_[p] F) {A : Type*}
    [AddCommGroup A] (R : TauCeti.Place ℂ_[p] F → A)
    (hR : ∀ x : 𝒳.sch.left, φ (closedPoint OY.1) ⤳ x → IsClosed ({x} : Set 𝒳.sch.left) →
      ∀ Q Q', InDisk φ x Q → InDisk φ x Q' → R Q = R Q')
    (E : TauCeti.Divisor ℂ_[p] F)
    (hE : ∀ x : 𝒳.sch.left, φ (closedPoint OY.1) ⤳ x → IsClosed ({x} : Set 𝒳.sch.left) →
      ∀ Q₀, InDisk φ x Q₀ → ∑ Q ∈ E.support.filter (InDisk φ x), E Q = 0) :
    AbelKummer.abelSum R E = 0 := by
  classical
  choose g hg using exists_inDisk OY X 𝒳 η hη φ hφ
  have hfib (x : 𝒳.sch.left) (hx : φ (closedPoint OY.1) ⤳ x) (Q : TauCeti.Place ℂ_[p] F) :
      g Q = x ↔ InDisk φ x Q :=
    ⟨fun h ↦ h ▸ (hg Q).2.2, fun h ↦ eq_of_inDisk OY X 𝒳 η hη φ hφ hF (hg Q).1 hx (hg Q).2.2 h⟩
  have hsum : AbelKummer.abelSum R E = ∑ Q ∈ E.support, E Q • R Q := by
    simp only [AbelKummer.abelSum, Finsupp.liftAddHom_apply, Finsupp.sum, zmultiplesHom_apply]
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (g := g) (t := E.support.image g)
    fun Q hQ ↦ Finset.mem_image_of_mem g hQ]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨Q₀, hQ₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hx₀, hxc₀, hdisk₀⟩ := hg Q₀
  have hfilter : E.support.filter (fun Q ↦ g Q = g Q₀) = E.support.filter (InDisk φ (g Q₀)) :=
    Finset.filter_congr fun Q _ ↦ hfib (g Q₀) hx₀ Q
  rw [hfilter, Finset.sum_congr rfl fun Q hQ ↦ by
    rw [hR (g Q₀) hx₀ hxc₀ Q Q₀ (Finset.mem_filter.mp hQ).2 hdisk₀], ← Finset.sum_smul,
    hE (g Q₀) hx₀ hxc₀ Q₀ hdisk₀, zero_smul]

end SectionConjecture.DivisorReduction
