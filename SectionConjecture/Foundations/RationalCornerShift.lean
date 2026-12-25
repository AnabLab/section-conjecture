import SectionConjecture.Foundations.CochainShift
import SectionConjecture.Foundations.RationalCupShift
import SectionConjecture.Standard.HochschildSerreEdgeRational.Comparison
import SectionConjecture.Standard.InflationRestrictionTwo
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero

/-!
# The Hochschild–Serre corner, rationally

This file proves `cup_inflation_ne_zero_of_finiteDimensional`: for an extension
`1 → N → G → Q → 1` of profinite groups with `cd_p N ≤ 2`, a nonzero class `w ∈ H²(Q, B₀)` of a
line `B₀` and a class `a ∈ H²(G, A)` whose restriction spans the line `H²(N, A)` have nonzero cup
product `infl(w) ⌣ a` in `H⁴(G, C)`, when the pairing `μ : B × A → C` is perfect on the image of
`B₀`. It is the statement of `Standard.rat_cup_inflation_ne_zero_of_restriction_ne_zero`.

The argument shifts `a` twice along `A → C(G, A) → C(G, A) ⧸ A`, to a vector `v` of
`A₂ = C(G, A₁) ⧸ A₁`, `A₁ = C(G, A) ⧸ A`, fixed by `G`, and correspondingly `C` to `C₂`; then
`infl(w) ⌣ a = 0` gives, on cochains, `infl(ψ_* w) = 0` in `H²(G, C₂)` for the map
`ψ : B₀ → C₂^N`, `b ↦ μ (φ b) v` (`exists_d_eq_cupCochain`). Inflation `H²(Q, C₂^N) → H²(G, C₂)`
is injective, as `H¹(N, C₂) ≅ H³(N, C) = 0` (`Standard.injective_inflation_two_of_subsingleton`),
so `ψ_* w = 0`. On the other hand, on `N` the map `μ (φ b₀) : A → C` is an isomorphism, so the
image of `ψ b₀` spans the cokernel of `C(G, C₁)^N → C₂^N`, a line since `H²(N, A)` is one: by the
open mapping theorem, `ψ` has a continuous equivariant retraction (`exists_comp_eq_id_invQ`), and
`w = 0`. This is the argument suggested by roed-math on issue #1939.
-/

namespace SectionConjecture.Foundations.ContinuousCoinduction

open CategoryTheory TauCeti ContinuousCohomology

/-- For a `ℚ_p`-Banach representation `E` of a compact group `G`, a map `ψ : B₀ → (C(G, E) ⧸ E)^N`
from a representation of `Q` spanned by `b₀` has a continuous equivariant retraction when the
image of `ψ b₀` spans the cokernel of `C(G, E)^N → (C(G, E) ⧸ E)^N`, a line. The invariants are
Banach spaces, so this is `exists_comp_eq_id_of_banach`. -/
theorem exists_comp_eq_id_invQ {G Q : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (f : G →ₜ* Q) (hf : Function.Surjective f) {p : ℕ} [Fact p.Prime] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [CompleteSpace E]
    (ρE : ContRepresentation ℚ_[p] G E) {B₀ : TopRep.{0} ℚ_[p] Q}
    (ψ : B₀ ⟶ invQ f hf (coindQuot (TopRep.of ρE))) (b₀ : B₀.V)
    (hb₀ : ∀ b : B₀.V, ∃ c : ℚ_[p], c • b₀ = b)
    (hm₀ : ∀ v, (invQMap f hf (coindπ (TopRep.of ρE))).hom v ≠ ψ.hom b₀)
    (hT : ∀ m, ∃ (c : ℚ_[p]) (v : (invQ f hf (TopRep.of ρE).coind₁).V),
      (invQMap f hf (coindπ (TopRep.of ρE))).hom v = m - c • ψ.hom b₀) :
    ∃ r : invQ f hf (coindQuot (TopRep.of ρE)) ⟶ B₀, ψ ≫ r = 𝟙 B₀ := by
  have : IsClosed (LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)) :
      Set C(G, E)) := isClosed_range_coind₁ι ρE
  -- the invariants of `ker f` are closed, hence complete
  have hS : IsClosed
      (((coindQuot (TopRep.of ρE)).ρ.restrict (f : G →* Q).ker.subtype).invariants :
        Set (C(G, E) ⧸
          LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)))) := by
    have : (((coindQuot (TopRep.of ρE)).ρ.restrict (f : G →* Q).ker.subtype).invariants :
        Set (C(G, E) ⧸ LinearMap.range
          (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)))) =
        ⋂ s : (f : G →* Q).ker, {v | (coindQuot (TopRep.of ρE)).ρ s v = v} := by
      ext v
      simp only [SetLike.mem_coe, ContRepresentation.mem_invariants, Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_iInter fun s ↦
      isClosed_eq ((coindQuot (TopRep.of ρE)).ρ s).continuous continuous_id
  have : CompleteSpace (invQ f hf (coindQuot (TopRep.of ρE))).V := hS.completeSpace_coe
  have hS' : IsClosed
      ((((TopRep.of ρE).coind₁).ρ.restrict (f : G →* Q).ker.subtype).invariants :
        Set C(G, E)) := by
    have : ((((TopRep.of ρE).coind₁).ρ.restrict (f : G →* Q).ker.subtype).invariants :
        Set C(G, E)) = ⋂ s : (f : G →* Q).ker, {v | ((TopRep.of ρE).coind₁).ρ s v = v} := by
      ext v
      simp only [SetLike.mem_coe, ContRepresentation.mem_invariants, Set.mem_iInter]
      rfl
    rw [this]
    exact isClosed_iInter fun s ↦
      isClosed_eq (((TopRep.of ρE).coind₁).ρ s).continuous continuous_id
  have : CompleteSpace (invQ f hf (TopRep.of ρE).coind₁).V := hS'.completeSpace_coe
  exact exists_comp_eq_id_of_banach (𝕜 := ℚ_[p]) (V := (invQ f hf (TopRep.of ρE).coind₁).V)
    (M := (invQ f hf (coindQuot (TopRep.of ρE))).V) (ρV := invRep f hf (TopRep.of ρE).coind₁)
    (ρM := invRep f hf (coindQuot (TopRep.of ρE))) (invQMap f hf (coindπ (TopRep.of ρE))) ψ b₀
    hb₀ hm₀ hT

/-- `cup_inflation_ne_zero_of_finiteDimensional` when the coefficients of the product are a
`ℚ_p`-Banach representation `E` with ultrametric norm, on which `G` acts continuously (`hE`). -/
theorem cup_inflation_ne_zero_of_banach
    {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
    (hjf : (j : N →* G).range = (f : G →* Q).ker)
    (p : ℕ) [Fact p.Prime] (hcdN : CohomologicalDimensionLE.{0} p N 2)
    {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] [NormedSpace ℚ_[p] E]
    [CompleteSpace E] {A B : TopRep.{0} ℚ_[p] G} [FiniteDimensional ℚ_[p] A.V]
    (ρE : ContRepresentation ℚ_[p] G E)
    (hAc : Continuous fun x : G × A.V ↦ A.ρ x.1 x.2) (hE : Continuous fun x : G × E ↦ ρE x.1 x.2)
    (B₀ : TopRep.{0} ℚ_[p] Q) (hB₀ : Module.finrank ℚ_[p] B₀.V = 1)
    (φ : TopRep.res (f : G →* Q) B₀ ⟶ B) (μ : TopPairing B A (TopRep.of ρE))
    (hμ : ∀ b : B₀.V, b ≠ 0 → Function.Bijective (μ.bil (φ.hom b)))
    (hA : Module.finrank ℚ_[p] (continuousCohomology 2 (TopRep.res (j : N →* G) A)) = 1)
    (w : continuousCohomology 2 B₀) (hw : w ≠ 0) (a : continuousCohomology 2 A)
    (ha : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2).hom a ≠ 0) :
    μ.cup 2 2 ((ContinuousCohomology.map f φ 2).hom w) a ≠ 0 := by
  intro hcup
  have hA₁ := continuous_coindQuot_action A hAc
  have hC₁ := continuous_coindQuot_action (TopRep.of ρE) hE
  have hC₂ := continuous_coindQuot_action (coindQuot (TopRep.of ρE)) hC₁
  -- representatives of `a` and `w`
  obtain ⟨z, rfl⟩ := (TopRep.homogeneousCochains A).homologyπ_surjective 2 a
  obtain ⟨ω₀, rfl⟩ := (TopRep.homogeneousCochains B₀).homologyπ_surjective 2 w
  have hω : ((TopRep.homogeneousCochains B).d 2 (2 + 1)).hom ((cochainsMap f φ).f 2
      ((TopRep.homogeneousCochains B₀).iCycles 2 ω₀)) = 0 := by
    rw [← TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply]
    exact HomologicalComplex.d_iCycles_apply _ _ _
  -- vanishing for the coinduced modules over `G`
  have hIA : Subsingleton (continuousCohomology 2 A.coind₁) :=
    Standard.subsingleton_continuousCohomology_res_coind₁ (ContinuousMonoidHom.id G)
      Function.injective_id A hAc 1
  have hIA₁ : Subsingleton (continuousCohomology 1 (coindQuot A).coind₁) :=
    Standard.subsingleton_continuousCohomology_res_coind₁ (ContinuousMonoidHom.id G)
      Function.injective_id (coindQuot A) hA₁ 0
  have hIC : Subsingleton (continuousCohomology (2 + 1) (TopRep.of ρE).coind₁) :=
    Standard.subsingleton_continuousCohomology_res_coind₁ (ContinuousMonoidHom.id G)
      Function.injective_id (TopRep.of ρE) hE 2
  have hIC₁ : Subsingleton (continuousCohomology (2 + 0) (coindQuot (TopRep.of ρE)).coind₁) :=
    Standard.subsingleton_continuousCohomology_res_coind₁ (ContinuousMonoidHom.id G)
      Function.injective_id (coindQuot (TopRep.of ρE)) hC₁ 1
  -- shift `z` twice: `ι z = d ℓ₁`, `ι (π ℓ₁) = d ℓ₂`
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_d_eq_of_subsingleton (m := 1) rfl hIA
    ((cochainsMap (X := A) (ContinuousMonoidHom.id G) (coindι A)).f 2
      ((TopRep.homogeneousCochains A).iCycles 2 z)) (by
        rw [d_cochainsMap_id_apply, HomologicalComplex.d_iCycles_apply, _root_.map_zero])
  have hz₁ : ((TopRep.homogeneousCochains (coindQuot A)).d 1 (1 + 1)).hom
      ((cochainsMap (X := A.coind₁) (ContinuousMonoidHom.id G) (coindπ A)).f 1 ℓ₁) = 0 := by
    rw [d_cochainsMap_id_apply]
    erw [hℓ₁]
    exact cochainsMap_id_apply_eq_zero_of_comp_eq_zero _ _ (coindι_comp_coindπ A) 2 _
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_d_eq_of_subsingleton (m := 0) rfl hIA₁
    ((cochainsMap (X := coindQuot A) (ContinuousMonoidHom.id G) (coindι (coindQuot A))).f 1
      ((cochainsMap (X := A.coind₁) (ContinuousMonoidHom.id G) (coindπ A)).f 1 ℓ₁)) (by
        rw [d_cochainsMap_id_apply, hz₁, _root_.map_zero])
  -- the cup product bounds, and so does its double shift
  rw [TauCeti.ContinuousCohomology.map_π_apply, TopPairing.cup_π] at hcup
  obtain ⟨κ, hκ⟩ := exists_d_eq_of_π_eq_zero (m := 2 + 1) (n := 2 + 2) rfl _ hcup
  rw [TopPairing.iCycles_cupCocycles, TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply] at hκ
  obtain ⟨η₁, hη₁⟩ := exists_d_eq_cupCochain μ (coindPairing μ) (quotPairing μ) (coindι A)
    (coindπ A) (coindι (TopRep.of ρE)) (coindπ (TopRep.of ρE)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (coindι_comp_coindπ (TopRep.of ρE)) (m := 1) hIC _ hω ℓ₁ _ hℓ₁ κ hκ
  obtain ⟨η₂, hη₂⟩ := exists_d_eq_cupCochain (quotPairing μ) (coindPairing (quotPairing μ))
    (quotPairing (quotPairing μ)) (coindι (coindQuot A)) (coindπ (coindQuot A))
    (coindι (coindQuot (TopRep.of ρE))) (coindπ (coindQuot (TopRep.of ρE))) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (coindι_comp_coindπ (coindQuot (TopRep.of ρE))) (m := 0) hIC₁ _ hω ℓ₂ _
    hℓ₂ η₁ hη₁
  -- `v₂ = π ℓ₂` is a `0`-cocycle: the constant map to a `G`-invariant vector `v₂ 1`
  have hv₂ : ((TopRep.homogeneousCochains (coindQuot (coindQuot A))).d 0 1).hom
      ((cochainsMap (X := (coindQuot A).coind₁) (ContinuousMonoidHom.id G)
        (coindπ (coindQuot A))).f 0 ℓ₂) = 0 := by
    rw [d_cochainsMap_id_apply]
    erw [hℓ₂]
    exact cochainsMap_id_apply_eq_zero_of_comp_eq_zero _ _ (coindι_comp_coindπ (coindQuot A)) 1 _
  set v₂ := (cochainsMap (X := (coindQuot A).coind₁) (ContinuousMonoidHom.id G)
    (coindπ (coindQuot A))).f 0 ℓ₂ with hv₂_def
  have hv₂c (g : G) : v₂.val g = v₂.val 1 := by
    have h := TopRep.homogeneousCochains.eq_d_zero_apply_of_d_eq_zero hv₂
    exact congr($h g)
  have hvG (g : G) : (coindQuot (coindQuot A)).ρ g (v₂.val 1) = v₂.val 1 := by
    have h := congr($(v₂.property g) g)
    change (coindQuot (coindQuot A)).ρ g (v₂.val (g⁻¹ * g)) = v₂.val g at h
    rw [inv_mul_cancel, hv₂c g] at h
    exact h
  -- the map `ψ : B₀ → C₂^N`, `b ↦ μ₂ (φ b) (v₂ 1)`
  obtain ⟨b₀, hb₀ne, hb₀⟩ := finrank_eq_one_iff'.1 hB₀
  let vN : (invQ f hf (coindQuot (coindQuot A))).V := ⟨v₂.val 1, fun s ↦ hvG s⟩
  have hvN (q : Q) : (invQ f hf (coindQuot (coindQuot A))).ρ q vN = vN := by
    obtain ⟨g, rfl⟩ := hf q
    exact Subtype.ext ((invRep_apply f hf _ g vN).trans (hvG g))
  let P₀ := invPairing f hf B₀ φ (quotPairing (quotPairing μ))
  have hcont : Continuous fun b : B₀.V ↦ P₀.bil b vN :=
    Continuous.comp (g := fun x : B₀.V × (invQ f hf (coindQuot (coindQuot A))).V ↦ P₀.bil x.1 x.2)
      (f := fun b : B₀.V ↦ (b, vN)) P₀.cont (continuous_id.prodMk continuous_const)
  let ψ : B₀ ⟶ invQ f hf (coindQuot (coindQuot (TopRep.of ρE))) := TopRep.ofHom
    { toFun := fun b ↦ P₀.bil b vN
      map_add' := fun b b' ↦ LinearMap.map_add₂ P₀.bil b b' vN
      map_smul' := fun c b ↦ LinearMap.map_smul₂ P₀.bil c b vN
      cont := hcont
      isIntertwining' := fun q ↦ by
        refine ContinuousLinearMap.ext fun b ↦ ?_
        change P₀.bil (B₀.ρ q b) vN = (invQ f hf _).ρ q (P₀.bil b vN)
        rw [← P₀.equivariant, hvN] }
  have hψ (b : B₀.V) : ((ψ.hom b : (invQ f hf (coindQuot (coindQuot (TopRep.of ρE)))).V) :
      (coindQuot (coindQuot (TopRep.of ρE))).V) =
        (quotPairing (quotPairing μ)).bil (φ.hom b) (v₂.val 1) :=
    rfl
  -- `H¹(N, C₂) = 0`
  have : T2Space N := T2Space.of_injective_continuous hj j.continuous
  have : TotallyDisconnectedSpace N :=
    (j.continuous.isClosedEmbedding hj).isEmbedding.isTotallyDisconnected_range.1
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have h₁ := cochainExact_res_coind j (TopRep.of ρE) hE
  have h₂ := cochainExact_res_coind j (coindQuot (TopRep.of ρE)) hC₁
  have hN₀ : Subsingleton (continuousCohomology (1 + 1 + 1)
      (TopRep.res (j : N →* G) (TopRep.of ρE))) :=
    Standard.subsingleton_continuousCohomology_of_banach p hcdN (ρE.restrict (j : N →* G))
      (hE.comp ((j.continuous.comp continuous_fst).prodMk continuous_snd)) (by norm_num)
  have hN₁ : Subsingleton (continuousCohomology (1 + 1)
      (TopRep.res (j : N →* G) (coindQuot (TopRep.of ρE)))) :=
    h₁.subsingleton (m := 1) hN₀
      (Standard.subsingleton_continuousCohomology_res_coind₁ j hj (TopRep.of ρE) hE 1)
  have hN₂ : Subsingleton (continuousCohomology 1
      (TopRep.res (j : N →* G) (coindQuot (coindQuot (TopRep.of ρE))))) :=
    h₂.subsingleton (m := 0) hN₁
      (Standard.subsingleton_continuousCohomology_res_coind₁ j hj (coindQuot (TopRep.of ρE)) hC₁ 0)
  -- so `ψ_* w = 0`: its inflation is `infl(w) ⌣ v₂`, which bounds
  have hψw : TauCeti.ContinuousCohomology.coeffMap ψ 2
      ((TopRep.homogeneousCochains B₀).homologyπ 2 ω₀) = 0 := by
    rw [TauCeti.ContinuousCohomology.coeffMap_def,
      TauCeti.ContinuousCohomology.map_π_apply (ContinuousMonoidHom.id Q) ψ 2 ω₀]
    apply Standard.injective_inflation_two_of_subsingleton f hf j hjf _ hC₂ hN₂
    rw [_root_.map_zero, TauCeti.ContinuousCohomology.map_π_apply]
    refine π_eq_zero_of_d_eq (m := 1) (n := 2) rfl _ η₂ ?_
    rw [TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply]
    erw [TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply (ContinuousMonoidHom.id Q) ψ 2 ω₀]
    refine hη₂.trans (Subtype.ext (ContinuousMap.ext fun g₀ ↦ ContinuousMap.ext fun g₁ ↦
      ContinuousMap.ext fun g₂ ↦ ?_))
    rw [TopPairing.coe_cupCochain, TopPairing.resolutionCupPairing_two_zero_apply, hv₂c g₂]
    rfl
  -- on `N`, pairing with `φ b₀` is an isomorphism `A ≅ C`
  have hjK (n : N) : f (j n) = 1 := by
    have h : j n ∈ (f : G →* Q).ker := hjf ▸ MonoidHom.mem_range.2 ⟨n, rfl⟩
    exact h
  have hφb (n : N) : B.ρ ((j : N →* G) n) (φ.hom b₀) = φ.hom b₀ := by
    change B.ρ (j n) (φ.hom b₀) = φ.hom b₀
    rw [← TopRep.hom_comm_apply φ (j n) b₀]
    change φ.hom (B₀.ρ (f (j n)) b₀) = φ.hom b₀
    rw [hjK, map_one, one_apply_eq_self]
  let eA := pairingHom (j : N →* G) μ (φ.hom b₀) hφb
  let eIA := pairingHom (j : N →* G) (coindPairing μ) (φ.hom b₀) hφb
  let eA₁ := pairingHom (j : N →* G) (quotPairing μ) (φ.hom b₀) hφb
  let eIA₁ := pairingHom (j : N →* G) (coindPairing (quotPairing μ)) (φ.hom b₀) hφb
  let eA₂ := pairingHom (j : N →* G) (quotPairing (quotPairing μ)) (φ.hom b₀) hφb
  let eL : A.V ≃ₗ[ℚ_[p]] E := LinearEquiv.ofBijective (μ.bil (φ.hom b₀)) (hμ b₀ hb₀ne)
  have : FiniteDimensional ℚ_[p] E := eL.finiteDimensional
  let eAinv : TopRep.res (j : N →* G) (TopRep.of ρE) ⟶ TopRep.res (j : N →* G) A := TopRep.ofHom
    { toContinuousLinearMap := ⟨eL.symm.toLinearMap, LinearMap.continuous_of_finiteDimensional _⟩
      isIntertwining' := fun n ↦ by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        obtain ⟨y, rfl⟩ := eL.surjective x
        have h : ρE (j n) (μ.bil (φ.hom b₀) y) = μ.bil (φ.hom b₀) (A.ρ (j n) y) := by
          have h' := μ.equivariant (j n) (φ.hom b₀) y
          rw [show B.ρ (j n) (φ.hom b₀) = φ.hom b₀ from hφb n] at h'
          exact h'.symm
        change eL.symm (ρE (j n) (μ.bil (φ.hom b₀) y)) = A.ρ (j n) (eL.symm (eL y))
        rw [h, LinearEquiv.symm_apply_apply]
        exact eL.symm_apply_apply (A.ρ (j n) y) }
  have heA : eA ≫ eAinv = 𝟙 _ := by
    ext y
    exact eL.symm_apply_apply y
  have heA' : eAinv ≫ eA = 𝟙 _ := by
    ext x
    exact eL.apply_symm_apply x
  -- the double shift over `N`, carried to `C` by `μ (φ b₀)`
  have hℓ₁' : ((TopRep.homogeneousCochains A.coind₁).d 1 2).hom ℓ₁ =
      (cochainsMap (X := A) (ContinuousMonoidHom.id G) (coindι A)).f 2
        ((TopRep.homogeneousCochains A).iCycles 2 z) := hℓ₁
  have hℓ₂' : ((TopRep.homogeneousCochains (coindQuot A).coind₁).d 0 1).hom ℓ₂ =
      (cochainsMap (X := coindQuot A) (ContinuousMonoidHom.id G) (coindι (coindQuot A))).f 1
        ((cochainsMap (X := A.coind₁) (ContinuousMonoidHom.id G) (coindπ A)).f 1 ℓ₁) := hℓ₂
  have h₀₄ : ((TopRep.homogeneousCochains
      (TopRep.res (j : N →* G) (TopRep.of ρE).coind₁)).d 1 2).hom ((cochainsMap j eIA).f 1 ℓ₁) =
      (cochainsMap (X := TopRep.res (j : N →* G) (TopRep.of ρE)) (ContinuousMonoidHom.id N)
        ((TopRep.resFunctor (j : N →* G)).map (coindι (TopRep.of ρE)))).f 2
        ((cochainsMap j eA).f 2 ((TopRep.homogeneousCochains A).iCycles 2 z)) := by
    rw [d_cochainsMap_apply, hℓ₁']
    exact cochainsMap_comm j (coindι A) _ eA eIA (fun _ ↦ rfl) 2 _
  have h₀₃ : (cochainsMap (X := TopRep.res (j : N →* G) (TopRep.of ρE).coind₁)
      (ContinuousMonoidHom.id N) ((TopRep.resFunctor (j : N →* G)).map
        (coindπ (TopRep.of ρE)))).f 1 ((cochainsMap j eIA).f 1 ℓ₁) =
      (cochainsMap j eA₁).f 1
        ((cochainsMap (X := A.coind₁) (ContinuousMonoidHom.id G) (coindπ A)).f 1 ℓ₁) :=
    (cochainsMap_comm j (coindπ A) _ eIA eA₁ (fun _ ↦ rfl) 1 ℓ₁).symm
  have h₀₂ : ((TopRep.homogeneousCochains
      (TopRep.res (j : N →* G) (coindQuot (TopRep.of ρE)).coind₁)).d 0 1).hom
        ((cochainsMap j eIA₁).f 0 ℓ₂) =
      (cochainsMap (X := TopRep.res (j : N →* G) (coindQuot (TopRep.of ρE)))
        (ContinuousMonoidHom.id N) ((TopRep.resFunctor (j : N →* G)).map
          (coindι (coindQuot (TopRep.of ρE))))).f 1 ((cochainsMap j eA₁).f 1
            ((cochainsMap (X := A.coind₁) (ContinuousMonoidHom.id G) (coindπ A)).f 1 ℓ₁)) := by
    rw [d_cochainsMap_apply, hℓ₂']
    exact cochainsMap_comm j (coindι (coindQuot A)) _ eA₁ eIA₁ (fun _ ↦ rfl) 1 _
  -- `x₀ = μ (φ b₀) z` does not bound over `N`, as `res a ≠ 0`
  have hx₀ (t : (TopRep.homogeneousCochains (TopRep.res (j : N →* G) (TopRep.of ρE))).X 1) :
      ((TopRep.homogeneousCochains (TopRep.res (j : N →* G) (TopRep.of ρE))).d 1 2).hom t ≠
        (cochainsMap j eA).f 2 ((TopRep.homogeneousCochains A).iCycles 2 z) := by
    intro ht
    apply ha
    rw [TauCeti.ContinuousCohomology.map_π_apply]
    refine π_eq_zero_of_d_eq (m := 1) (n := 2) rfl _ ((cochainsMap
      (X := TopRep.res (j : N →* G) (TopRep.of ρE)) (ContinuousMonoidHom.id N) eAinv).f 1 t) ?_
    rw [d_cochainsMap_id_apply, ht, TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply]
    exact Subtype.ext (ContinuousMap.ext fun n₀ ↦ ContinuousMap.ext fun n₁ ↦
      ContinuousMap.ext fun n₂ ↦ eL.symm_apply_apply _)
  -- so the image of `ψ b₀` is not in the image of `C(G, C₁)^N`
  have hm₀ : ∀ v, (invQMap f hf (coindπ (coindQuot (TopRep.of ρE)))).hom v ≠ ψ.hom b₀ := by
    intro v hv
    have hvj (n : N) : (TopRep.res (j : N →* G) (coindQuot (TopRep.of ρE)).coind₁).ρ n
        (v : C(G, (coindQuot (TopRep.of ρE)).V)) = v :=
      v.2 ⟨j n, hjK n⟩
    let F := (TopRep.homogeneousCochains
      (TopRep.res (j : N →* G) (coindQuot (TopRep.of ρE)).coind₁)).iCycles 0
        (TauCeti.ContinuousCohomology.degreeZeroCocycle _ _ hvj)
    have hFπ : (cochainsMap (X := TopRep.res (j : N →* G) (coindQuot (TopRep.of ρE)).coind₁)
        (ContinuousMonoidHom.id N) ((TopRep.resFunctor (j : N →* G)).map
          (coindπ (coindQuot (TopRep.of ρE))))).f 0 F =
        (cochainsMap (X := TopRep.res (j : N →* G) (coindQuot (TopRep.of ρE)).coind₁)
          (ContinuousMonoidHom.id N) ((TopRep.resFunctor (j : N →* G)).map
            (coindπ (coindQuot (TopRep.of ρE))))).f 0 ((cochainsMap j eIA₁).f 0 ℓ₂) := by
      refine Subtype.ext (ContinuousMap.ext fun n ↦ ?_)
      have hF1 : (F.val n : C(G, (coindQuot (TopRep.of ρE)).V)) = v := by
        rw [TauCeti.ContinuousCohomology.coe_iCycles_degreeZeroCocycle]
        rfl
      change (coindπ (coindQuot (TopRep.of ρE))).hom (F.val n) =
        (quotPairing (quotPairing μ)).bil (φ.hom b₀) (v₂.val (j n))
      rw [hF1, hv₂c]
      exact congrArg Subtype.val hv
    obtain ⟨t, ht⟩ := CochainExact.exists_d_eq_of_eq_π₂ h₁ h₂ h₀₂ h₀₃ h₀₄ F
      (HomologicalComplex.d_iCycles_apply _ _ _) hFπ
    exact hx₀ t ht
  -- every `2`-cocycle of `C` over `N` is a multiple of `x₀` up to a coboundary
  have hspan : ∀ x : (TopRep.homogeneousCochains (TopRep.res (j : N →* G) (TopRep.of ρE))).X 2,
      ((TopRep.homogeneousCochains (TopRep.res (j : N →* G) (TopRep.of ρE))).d 2 3).hom x = 0 →
        ∃ (c : ℚ_[p])
          (t : (TopRep.homogeneousCochains (TopRep.res (j : N →* G) (TopRep.of ρE))).X 1),
          ((TopRep.homogeneousCochains (TopRep.res (j : N →* G) (TopRep.of ρE))).d 1 2).hom t =
            x - c • (cochainsMap j eA).f 2 ((TopRep.homogeneousCochains A).iCycles 2 z) := by
    intro x hx
    set x' := (cochainsMap (X := TopRep.res (j : N →* G) (TopRep.of ρE))
      (ContinuousMonoidHom.id N) eAinv).f 2 x with hx'_def
    have hx' : ((TopRep.homogeneousCochains (TopRep.res (j : N →* G) A)).d 2 3).hom x' = 0 := by
      rw [hx'_def, d_cochainsMap_id_apply, hx, _root_.map_zero]
    let xc := (TopRep.homogeneousCochains (TopRep.res (j : N →* G) A)).cyclesMkOfEq x' 3
      (CochainComplex.next ℕ 2) hx'
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ ha).1 hA
      ((TopRep.homogeneousCochains (TopRep.res (j : N →* G) A)).homologyπ 2 xc)
    rw [TauCeti.ContinuousCohomology.map_π_apply, ← _root_.map_smul, eq_comm, ← sub_eq_zero,
      ← _root_.map_sub] at hc
    obtain ⟨t', ht'⟩ := exists_d_eq_of_π_eq_zero (m := 1) (n := 2) rfl _ hc
    rw [_root_.map_sub, _root_.map_smul, HomologicalComplex.iCycles_cyclesMkOfEq,
      TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply] at ht'
    refine ⟨c, (cochainsMap (X := TopRep.res (j : N →* G) A) (ContinuousMonoidHom.id N) eA).f 1 t',
      ?_⟩
    have e₁ : (cochainsMap (X := TopRep.res (j : N →* G) A) (ContinuousMonoidHom.id N) eA).f 2 x' =
        x :=
      Subtype.ext (ContinuousMap.ext fun n₀ ↦ ContinuousMap.ext fun n₁ ↦
        ContinuousMap.ext fun n₂ ↦ eL.apply_symm_apply _)
    have e₂ : (cochainsMap (X := TopRep.res (j : N →* G) A) (ContinuousMonoidHom.id N) eA).f 2
        ((cochainsMap j (𝟙 (TopRep.res (j : N →* G) A))).f 2
          ((TopRep.homogeneousCochains A).iCycles 2 z)) =
        (cochainsMap j eA).f 2 ((TopRep.homogeneousCochains A).iCycles 2 z) :=
      rfl
    rw [d_cochainsMap_id_apply, ht', _root_.map_sub, _root_.map_smul, e₁, e₂]
  -- so the image of `ψ b₀` spans the cokernel of `C(G, C₁)^N → C₂^N`
  have hT : ∀ m, ∃ (c : ℚ_[p]) (v : (invQ f hf (coindQuot (TopRep.of ρE)).coind₁).V),
      (invQMap f hf (coindπ (coindQuot (TopRep.of ρE)))).hom v = m - c • ψ.hom b₀ := by
    intro m
    have hmj (n : N) : (TopRep.res (j : N →* G) (coindQuot (coindQuot (TopRep.of ρE)))).ρ n
        (m : (coindQuot (coindQuot (TopRep.of ρE))).V) = m :=
      m.2 ⟨j n, hjK n⟩
    let y := (TopRep.homogeneousCochains
      (TopRep.res (j : N →* G) (coindQuot (coindQuot (TopRep.of ρE))))).iCycles 0
        (TauCeti.ContinuousCohomology.degreeZeroCocycle _ _ hmj)
    obtain ⟨c, F, hF, hFπ⟩ := CochainExact.exists_sub_smul_eq_π h₁ h₂
      (Standard.subsingleton_continuousCohomology_res_coind₁ j hj (TopRep.of ρE) hE 0)
      h₀₂ h₀₃ h₀₄ hspan y (HomologicalComplex.d_iCycles_apply _ _ _)
    have hFc (n : N) : F.val n = F.val 1 := by
      have h := TopRep.homogeneousCochains.eq_d_zero_apply_of_d_eq_zero hF
      exact congr($h n)
    have hFN (n : N) : (coindQuot (TopRep.of ρE)).coind₁.ρ (j n) (F.val 1) = F.val 1 := by
      have h := congr($(F.property n) n)
      change (coindQuot (TopRep.of ρE)).coind₁.ρ (j n) (F.val (n⁻¹ * n)) = F.val n at h
      rw [inv_mul_cancel, hFc n] at h
      exact h
    refine ⟨c, ⟨F.val 1, fun s ↦ ?_⟩, ?_⟩
    · obtain ⟨n, hn⟩ : (s : G) ∈ (j : N →* G).range := hjf.symm ▸ s.2
      change (coindQuot (TopRep.of ρE)).coind₁.ρ s (F.val 1) = F.val 1
      rw [← hn]
      exact hFN n
    · apply Subtype.ext
      have hy1 : (y.val 1 : (coindQuot (coindQuot (TopRep.of ρE))).V) = m := by
        rw [TauCeti.ContinuousCohomology.coe_iCycles_degreeZeroCocycle]
        rfl
      have hw1 : (((cochainsMap (X := TopRep.res (j : N →* G) (coindQuot (TopRep.of ρE)).coind₁)
          (ContinuousMonoidHom.id N) ((TopRep.resFunctor (j : N →* G)).map
            (coindπ (coindQuot (TopRep.of ρE))))).f 0 ((cochainsMap j eIA₁).f 0 ℓ₂)).val 1 :
              (coindQuot (coindQuot (TopRep.of ρE))).V) = ψ.hom b₀ := by
        change (quotPairing (quotPairing μ)).bil (φ.hom b₀) (v₂.val (j 1)) = _
        rw [hv₂c]
        rfl
      have h : (coindπ (coindQuot (TopRep.of ρE))).hom (F.val 1) =
          (y.val 1 : (coindQuot (coindQuot (TopRep.of ρE))).V) - c •
            (((cochainsMap (X := TopRep.res (j : N →* G) (coindQuot (TopRep.of ρE)).coind₁)
              (ContinuousMonoidHom.id N) ((TopRep.resFunctor (j : N →* G)).map
                (coindπ (coindQuot (TopRep.of ρE))))).f 0 ((cochainsMap j eIA₁).f 0 ℓ₂)).val 1 :
                  (coindQuot (coindQuot (TopRep.of ρE))).V) :=
        congrArg (fun u ↦ (u.val : C(N, (coindQuot (coindQuot (TopRep.of ρE))).V)) 1) hFπ
      rw [hy1, hw1] at h
      exact h
  -- so `ψ` has a retraction `r`, and `w = r_* (ψ_* w) = 0`
  have : IsClosed (LinearMap.range (ρE.coind₁ι.toContinuousLinearMap : E →ₗ[ℚ_[p]] C(G, E)) :
      Set C(G, E)) := isClosed_range_coind₁ι ρE
  have hr₀ := exists_comp_eq_id_invQ f hf (E := (coindQuot (TopRep.of ρE)).V)
    (coindQuot (TopRep.of ρE)).ρ (B₀ := B₀)
  obtain ⟨r, hr⟩ := hr₀ ψ b₀ hb₀ hm₀ hT
  have h₂ : TauCeti.ContinuousCohomology.coeffMap ψ 2 ≫
      TauCeti.ContinuousCohomology.coeffMap r 2 = 𝟙 _ := by
    rw [← TauCeti.ContinuousCohomology.coeffMap_comp, hr, TauCeti.ContinuousCohomology.coeffMap_id]
  have h₃ := ConcreteCategory.congr_hom h₂ ((TopRep.homogeneousCochains B₀).homologyπ 2 ω₀)
  rw [ConcreteCategory.comp_apply, hψw, _root_.map_zero, ConcreteCategory.id_apply] at h₃
  exact hw h₃.symm

/-- **The Hochschild–Serre corner, rationally.** Let `1 → N → G → Q → 1` be an extension of
profinite groups, given by `f` and `j`, with `cd_p N ≤ 2`. Let `μ : B × A → C` be a pairing of
`ℚ_p`-representations of `G` with `A` and `C` finite dimensional, `C` Hausdorff and `G` acting
continuously on `A` and `C` (`hAc`, `hCc`), and `φ : B₀ → B` a map from a one-dimensional
representation of `Q` such that `μ (φ b)` is bijective for `b ≠ 0`. If `H²(N, A)` is a line,
`w ∈ H²(Q, B₀)` is nonzero and `a ∈ H²(G, A)` restricts to a nonzero class on `N`, then
`infl(w) ⌣ a ≠ 0` in `H⁴(G, C)`.

`C` is identified with `ℚ_p^d` with the sup norm, and `cup_inflation_ne_zero_of_banach` applies
there. -/
theorem cup_inflation_ne_zero_of_finiteDimensional
    {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) (hj : Function.Injective j)
    (hjf : (j : N →* G).range = (f : G →* Q).ker)
    (p : ℕ) [Fact p.Prime] (hcdN : CohomologicalDimensionLE.{0} p N 2)
    {A B C : TopRep.{0} ℚ_[p] G} [FiniteDimensional ℚ_[p] A.V]
    [FiniteDimensional ℚ_[p] C.V] [T2Space C.V]
    (hAc : Continuous fun x : G × A.V ↦ A.ρ x.1 x.2)
    (hCc : Continuous fun x : G × C.V ↦ C.ρ x.1 x.2)
    (B₀ : TopRep.{0} ℚ_[p] Q) (hB₀ : Module.finrank ℚ_[p] B₀.V = 1)
    (φ : TopRep.res (f : G →* Q) B₀ ⟶ B) (μ : TopPairing B A C)
    (hμ : ∀ b : B₀.V, b ≠ 0 → Function.Bijective (μ.bil (φ.hom b)))
    (hA : Module.finrank ℚ_[p] (continuousCohomology 2 (TopRep.res (j : N →* G) A)) = 1)
    (w : continuousCohomology 2 B₀) (hw : w ≠ 0) (a : continuousCohomology 2 A)
    (ha : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2).hom a ≠ 0) :
    μ.cup 2 2 ((ContinuousCohomology.map f φ 2).hom w) a ≠ 0 := by
  intro hcup₀
  -- identify `C` with `ℚ_p^d`
  let e : C.V ≃L[ℚ_[p]] (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let ρE : ContRepresentation ℚ_[p] G (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]) := .ofMonoidHom
    { toFun := fun g ↦ (e : C.V →L[ℚ_[p]] _).comp ((C.ρ g).comp (e.symm : _ →L[ℚ_[p]] C.V))
      map_one' := by
        ext v
        simp
      map_mul' := fun g h ↦ by
        ext v
        simp [map_mul] }
  have hρE (g : G) (v : C.V) : ρE g (e v) = e (C.ρ g v) := by
    change e (C.ρ g (e.symm (e v))) = e (C.ρ g v)
    rw [ContinuousLinearEquiv.symm_apply_apply]
  let eh : C ⟶ TopRep.of ρE := TopRep.ofHom
    { toContinuousLinearMap := (e : C.V →L[ℚ_[p]] _)
      isIntertwining' g := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        exact (hρE g v).symm }
  have hE : Continuous fun x : G × (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]) ↦ ρE x.1 x.2 :=
    e.continuous.comp (hCc.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  -- the pairing with values in `ℚ_p^d`
  let μE : TopPairing B A (TopRep.of ρE) :=
    { bil := μ.bil.compr₂ (e : C.V →ₗ[ℚ_[p]] (Fin (Module.finrank ℚ_[p] C.V) → ℚ_[p]))
      cont := e.continuous.comp μ.cont
      equivariant g x y := by
        change e (μ.bil (B.ρ g x) (A.ρ g y)) = ρE g (e (μ.bil x y))
        rw [μ.equivariant, hρE] }
  have hμE (b : B₀.V) (hb : b ≠ 0) : Function.Bijective (μE.bil (φ.hom b)) :=
    e.bijective.comp (hμ b hb)
  have hcup := μ.cup_coeffMap μE (𝟙 B) (𝟙 A) eh (fun _ _ ↦ rfl) 2 2
    ((ContinuousCohomology.map f φ 2).hom w) a
  rw [TauCeti.ContinuousCohomology.coeffMap_id, TauCeti.ContinuousCohomology.coeffMap_id,
    ConcreteCategory.id_apply, ConcreteCategory.id_apply, hcup₀, _root_.map_zero] at hcup
  exact cup_inflation_ne_zero_of_banach f hf j hj hjf p hcdN ρE hAc hE B₀ hB₀ φ μE hμE hA w hw
    a ha hcup.symm

end SectionConjecture.Foundations.ContinuousCoinduction
