import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import SectionConjecture.Ported.TauCeti.Euler.KernelCokernel
import TauCeti.RepresentationTheory.Continuous.Invariants
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains

/-!
# Dimension shifting with the coinduced module `C(G, X)`

For a topological representation `X` of a topological group `G`, Mathlib's coinduced module
`X.coind₁ = C(G, X)` receives `X` through the constant maps `coindι X`. Its cokernel
`coindQuot X = C(G, X) ⧸ X` gives the sequence `0 → X → C(G, X) → C(G, X) ⧸ X → 0`, which is split
as a sequence of topological modules by evaluation at `1`. When `G` acts jointly continuously on
`X`, the splitting can be twisted into a continuous equivariant section over `G × (C(G, X) ⧸ X)`,
so that the sequence stays exact on homogeneous cochains (`cochainsMap_coindπ_surjective`).

This file builds what the dimension shift of
`Standard.cup_inflation_eq_zero_of_restriction_eq_zero` (`Standard/HochschildSerreCup.lean`)
needs for non-discrete coefficients, and carries it out on cochains:

* `coindPairing μ` and `quotPairing μ`: a pairing `μ : B × A → C` induces pairings
  `B × C(G, A) → C(G, C)` and `B × (C(G, A) ⧸ A) → C(G, C) ⧸ C`.
* For a continuous surjection `f : G → Q`, `invQ f hf X` is the representation of `Q` on the
  invariants of `ker f` in `X`, `invQι` its inclusion into `X`, and `invPairing` the pairing
  induced on invariants by a pairing whose first factor comes from `Q`.
* `cup_eq_zero_of_coind`: the dimension shift. Let `1 → N → G → Q → 1` be given by `f` and `j`,
  let `a ∈ H²(G, A)` restrict to zero on `N` and `w ∈ H²(Q, B₀)`. If `H²(G, C(G, A)) = 0`,
  `H¹(N, C(G, A)) = 0`, classes of `H¹(G, C(G, A) ⧸ A)` that restrict to zero on `N` are inflated
  from `Q`, and `H³(Q, (C(G, C) ⧸ C)^N) = 0`, then `infl(w) ⌣ a = 0` in `H⁴(G, C)`. The argument
  writes the image of a cocycle of `a` in `C(G, A)` as `d ℓ`, so that `π ℓ` is a cocycle of
  `C(G, A) ⧸ A` restricting to zero on `N`, and shows on cochains that its cup product with
  `infl(w)` bounds; the class of `infl(w) ⌣ a` is the image of that cup product under the
  connecting map, which is computed here directly on cochains.
-/

namespace SectionConjecture.Foundations.ContinuousCoinduction

open CategoryTheory TauCeti ContinuousCohomology

section Coind

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The unit `X → C(G, X)` of coinduction, by constant maps. -/
abbrev coindι (X : TopRep.{0} k G) : X ⟶ X.coind₁ := TopRep.ofHom X.ρ.coind₁ι

/-- The cokernel `C(G, X) ⧸ X` of the unit of coinduction. -/
abbrev coindQuot (X : TopRep.{0} k G) : TopRep.{0} k G := TopRep.coker (coindι X)

/-- The projection `C(G, X) → C(G, X) ⧸ X`. -/
abbrev coindπ (X : TopRep.{0} k G) : X.coind₁ ⟶ coindQuot X := TopRep.cokerπ (coindι X)

/-- The unit of coinduction is a topological embedding: evaluation at `1` is a left inverse. -/
theorem isEmbedding_coindι (X : TopRep.{0} k G) : Topology.IsEmbedding (coindι X).hom :=
  Function.LeftInverse.isEmbedding (f := fun F : C(G, X.V) ↦ F 1) (fun _ ↦ rfl)
    (continuous_eval_const 1) (coindι X).hom.continuous

/-- The sequence `X → C(G, X) → C(G, X) ⧸ X` is exact. -/
theorem exact_coindι (X : TopRep.{0} k G) :
    Function.Exact (coindι X).hom (coindπ X).hom :=
  TopRep.exact_cokerπ (coindι X)

/-- The composite `X → C(G, X) → C(G, X) ⧸ X` vanishes. -/
theorem coindι_comp_coindπ (X : TopRep.{0} k G) : coindι X ≫ coindπ X = 0 := by
  ext v
  exact (exact_coindι X).apply_apply_eq_zero v

/-- The splitting `C(G, X) ⧸ X → C(G, X)`, `[F] ↦ F - F 1`, of the projection. -/
noncomputable def coindSection (X : TopRep.{0} k G) : (coindQuot X).V →L[k] C(G, X.V) :=
  Submodule.liftQL _ (ContinuousLinearMap.id k C(G, X.V) -
      X.ρ.coind₁ι.toContinuousLinearMap.comp (ContinuousMap.evalCLM k (1 : G))) (by
    rintro _ ⟨x, rfl⟩
    simp only [LinearMap.mem_ker]
    ext y
    exact sub_self _)

/-- `coindSection X` sends the class of `F` to `F - F 1`, the representative vanishing at `1`. -/
theorem coindSection_mk (X : TopRep.{0} k G) (F : C(G, X.V)) :
    coindSection X (Submodule.Quotient.mk F) = F - ContinuousMap.const G (F 1) :=
  rfl

/-- `coindSection` is a section of the projection `C(G, X) → C(G, X) ⧸ X`. -/
theorem coindπ_coindSection (X : TopRep.{0} k G) (z : (coindQuot X).V) :
    (coindπ X).hom (coindSection X z) = z := by
  obtain ⟨F, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [Submodule.mkQ_apply, coindSection_mk]
  change Submodule.Quotient.mk (F - ContinuousMap.const G (F 1)) = Submodule.Quotient.mk F
  rw [Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff]
  exact ⟨F 1, rfl⟩

section LocallyCompact

variable [LocallyCompactSpace G]

/-- A jointly continuous action on `X` gives a jointly continuous action on `C(G, X)`. -/
theorem continuous_coind₁_action (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) :
    Continuous fun x : G × C(G, X.V) ↦ X.ρ.coind₁ x.1 x.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have : Continuous fun q : (G × C(G, X.V)) × G ↦ X.ρ q.1.1 (q.1.2 (q.1.1⁻¹ * q.2)) :=
    hX.comp (continuous_fst.fst.prodMk (continuous_eval.comp
      (continuous_fst.snd.prodMk (continuous_fst.fst.inv.mul continuous_snd))))
  exact this

/-- A jointly continuous action on `X` gives a jointly continuous action on `C(G, X) ⧸ X`. -/
theorem continuous_coindQuot_action (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) :
    Continuous fun x : G × (coindQuot X).V ↦ (coindQuot X).ρ x.1 x.2 := by
  have hq := (IsOpenQuotientMap.id (X := G)).prodMap
    (Submodule.isOpenQuotientMap_mkQ
      (LinearMap.range (X.ρ.coind₁ι.toContinuousLinearMap : X.V →ₗ[k] C(G, X.V))))
  refine hq.isQuotientMap.continuous_iff.2 ?_
  exact continuous_quot_mk.comp (continuous_coind₁_action X hX)

/-- The equivariant twist `(h, z) ↦ h • s (h⁻¹ • z)` of the splitting `s = coindSection X`. -/
noncomputable def coindTwistedSection (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) :
    C(G × (coindQuot X).V, (X.coind₁).V) :=
  ⟨fun p ↦ X.ρ.coind₁ p.1 (coindSection X ((coindQuot X).ρ p.1⁻¹ p.2)),
    (continuous_coind₁_action X hX).comp (continuous_fst.prodMk
      ((coindSection X).continuous.comp
        ((continuous_coindQuot_action X hX).comp (continuous_fst.inv.prodMk continuous_snd))))⟩

/-- When `G` acts jointly continuously on `X`, the projection `C(G, X) → C(G, X) ⧸ X` is onto on
homogeneous cochains of every degree. -/
theorem cochainsMap_coindπ_surjective (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) (n : ℕ) :
    Function.Surjective
      ((cochainsMap (X := X.coind₁) (ContinuousMonoidHom.id G) (coindπ X)).f n).hom := by
  refine TauCeti.ContinuousCohomology.cochainsMap_id_f_surjective_of_section (coindπ X)
    (coindTwistedSection X hX) (fun h z ↦ ?_) (fun g h z ↦ ?_) n
  · change (coindπ X).hom (X.coind₁.ρ h (coindSection X ((coindQuot X).ρ h⁻¹ z))) = z
    rw [TopRep.hom_comm_apply, coindπ_coindSection, ← mul_apply_eq_comp,
      ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  · change X.coind₁.ρ g (X.coind₁.ρ h (coindSection X ((coindQuot X).ρ h⁻¹ z))) =
      X.coind₁.ρ (g * h) (coindSection X ((coindQuot X).ρ (g * h)⁻¹ ((coindQuot X).ρ g z)))
    rw [← mul_apply_eq_comp ((coindQuot X).ρ (g * h)⁻¹), ← map_mul,
      mul_inv_rev, inv_mul_cancel_right, map_mul, mul_apply_eq_comp]

end LocallyCompact

end Coind

section Pairing

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {X Y Z : TopRep.{0} k G}

/-- The pairing `Y × C(G, X) → C(G, Z)`, `(y, F) ↦ (g ↦ μ y (F g))`. -/
noncomputable def coindPairing (μ : TopPairing Y X Z) : TopPairing Y X.coind₁ Z.coind₁ where
  bil := LinearMap.mk₂ k
    (fun y (F : C(G, X.V)) ↦ (⟨fun x ↦ μ.bil y (F x),
      μ.cont.comp (continuous_const.prodMk F.continuous)⟩ : C(G, Z.V)))
    (fun y y' F ↦ by ext x; simp) (fun c y F ↦ by ext x; simp)
    (fun y F F' ↦ by ext x; simp) (fun c y F ↦ by ext x; simp)
  cont := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact μ.cont.comp (continuous_fst.fst.prodMk
      (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)))
  equivariant g y F := by
    ext x
    change μ.bil (Y.ρ g y) (X.ρ g (F (g⁻¹ * x))) = Z.ρ g (μ.bil y (F (g⁻¹ * x)))
    exact μ.equivariant g y (F (g⁻¹ * x))

/-- `coindPairing μ` pairs `y` and `F` pointwise: `(y, F) ↦ (x ↦ μ y (F x))`. -/
theorem coindPairing_apply (μ : TopPairing Y X Z) (y : Y.V) (F : C(G, X.V)) (x : G) :
    ((coindPairing μ).bil y F : C(G, Z.V)) x = μ.bil y (F x) :=
  rfl

/-- `coindPairing μ` takes `X ⊆ C(G, X)` to `Z ⊆ C(G, Z)`. -/
theorem coindPairing_range (μ : TopPairing Y X Z) (y : Y.V) :
    LinearMap.range (X.ρ.coind₁ι.toContinuousLinearMap : X.V →ₗ[k] C(G, X.V)) ≤
      (LinearMap.range (Z.ρ.coind₁ι.toContinuousLinearMap : Z.V →ₗ[k] C(G, Z.V))).comap
        ((coindPairing μ).bil y) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨μ.bil y x, rfl⟩

/-- The pairing `Y × (C(G, X) ⧸ X) → C(G, Z) ⧸ Z` induced by `coindPairing μ`. -/
noncomputable def quotPairing (μ : TopPairing Y X Z) :
    TopPairing Y (coindQuot X) (coindQuot Z) where
  bil := LinearMap.mk₂ k
    (fun y ↦ Submodule.mapQ _ _ ((coindPairing μ).bil y) (coindPairing_range μ y))
    (fun y y' z ↦ by
      obtain ⟨F, rfl⟩ := Submodule.mkQ_surjective _ z
      simp [Submodule.mapQ_apply])
    (fun c y z ↦ by
      obtain ⟨F, rfl⟩ := Submodule.mkQ_surjective _ z
      simp [Submodule.mapQ_apply])
    (fun y z z' ↦ map_add _ z z')
    (fun c y z ↦ map_smul _ c z)
  cont := by
    have hq := (IsOpenQuotientMap.id (X := Y.V)).prodMap
      (Submodule.isOpenQuotientMap_mkQ
        (LinearMap.range (X.ρ.coind₁ι.toContinuousLinearMap : X.V →ₗ[k] C(G, X.V))))
    refine hq.isQuotientMap.continuous_iff.2 ?_
    exact continuous_quot_mk.comp (coindPairing μ).cont
  equivariant g y z := by
    obtain ⟨F, rfl⟩ := Submodule.mkQ_surjective _ z
    change Submodule.Quotient.mk ((coindPairing μ).bil (Y.ρ g y) (X.ρ.coind₁ g F)) =
      Submodule.Quotient.mk (Z.ρ.coind₁ g ((coindPairing μ).bil y F))
    rw [← (coindPairing μ).equivariant g y F]

end Pairing

section Invariants

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (f : G →ₜ* Q) (hf : Function.Surjective f)

/-- The action of `Q` on the invariants of `ker f`, through `G ⧸ ker f ≃* Q`. -/
noncomputable def invRep (X : TopRep.{0} k G) :
    ContRepresentation k Q (X.ρ.restrict (f : G →* Q).ker.subtype).invariants :=
  .ofMonoidHom ((ContRepresentation.quotientToInvariants X.ρ (f : G →* Q).ker).toMonoidHom.comp
    (QuotientGroup.quotientKerEquivOfSurjective (f : G →* Q) hf).symm.toMonoidHom)

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
/-- `f g` acts on the invariants of `ker f` as `g` does. -/
theorem invRep_apply (X : TopRep.{0} k G) (g : G)
    (v : (X.ρ.restrict (f : G →* Q).ker.subtype).invariants) :
    ((invRep f hf X (f g) v : (X.ρ.restrict (f : G →* Q).ker.subtype).invariants) : X.V) =
      X.ρ g v := by
  have : (QuotientGroup.quotientKerEquivOfSurjective (f : G →* Q) hf).symm (f g) =
      (g : G ⧸ (f : G →* Q).ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  change ((ContRepresentation.quotientToInvariants X.ρ (f : G →* Q).ker
    ((QuotientGroup.quotientKerEquivOfSurjective (f : G →* Q) hf).symm (f g)) v :
      (X.ρ.restrict (f : G →* Q).ker.subtype).invariants) : X.V) = X.ρ g v
  rw [this]
  exact ContRepresentation.coe_quotientToInvariants_mk_apply X.ρ _ g v

/-- The invariants `X^N` of `N = ker f`, as a topological representation of `Q`. -/
noncomputable abbrev invQ (X : TopRep.{0} k G) : TopRep.{0} k Q := TopRep.of (invRep f hf X)

/-- The inclusion `X^N → X`, as a morphism over `f`. -/
noncomputable def invQι (X : TopRep.{0} k G) : TopRep.res (f : G →* Q) (invQ f hf X) ⟶ X :=
  TopRep.ofHom
    { toContinuousLinearMap := (X.ρ.restrict (f : G →* Q).ker.subtype).invariants.subtypeL
      isIntertwining' g := by
        ext v
        exact invRep_apply f hf X g v }

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
/-- `invQι f hf X` is the inclusion of the invariants of `ker f`. -/
theorem invQι_apply (X : TopRep.{0} k G) (v : (invQ f hf X).V) :
    (invQι f hf X).hom v = (v : X.V) :=
  rfl

omit [IsTopologicalGroup Q] in
/-- `Q` acts jointly continuously on `X^N` when `G` acts jointly continuously on `X`, `G` is
compact and `Q` is Hausdorff. -/
theorem continuous_invQ_action [CompactSpace G] [T2Space Q] (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) :
    Continuous fun x : Q × (invQ f hf X).V ↦ (invQ f hf X).ρ x.1 x.2 := by
  have hfq : IsOpenQuotientMap f := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (f.continuous.isClosedMap.isQuotientMap f.continuous hf)
  refine (hfq.prodMap (IsOpenQuotientMap.id (X := (invQ f hf X).V))).isQuotientMap.continuous_iff.2
    ?_
  have : (fun x : G × (invQ f hf X).V ↦ (invQ f hf X).ρ (f x.1) x.2) =
      fun x ↦ ⟨X.ρ x.1 x.2, fun s ↦ by
        change X.ρ s (X.ρ x.1 x.2) = X.ρ x.1 x.2
        rw [← invRep_apply f hf X x.1 x.2]
        exact ((invRep f hf X (f x.1)) x.2).2 s⟩ := by
    ext x
    exact invRep_apply f hf X x.1 x.2
  change Continuous fun x : G × (invQ f hf X).V ↦ (invQ f hf X).ρ (f x.1) x.2
  rw [this]
  exact continuous_induced_rng.2 (hX.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)))

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
/-- The product of a vector pulled back from a representation of `Q` and an invariant of `ker f`
is invariant under `ker f`. -/
theorem invPairing_mem (B₀ : TopRep.{0} k Q) {B X Z : TopRep.{0} k G}
    (φ : TopRep.res (f : G →* Q) B₀ ⟶ B) (μ : TopPairing B X Z) (b : B₀.V)
    (m : (invQ f hf X).V) :
    μ.bil (φ.hom b) (m : X.V) ∈ (Z.ρ.restrict (f : G →* Q).ker.subtype).invariants := by
  intro s
  change Z.ρ s (μ.bil (φ.hom b) m) = μ.bil (φ.hom b) m
  have hs : f (s : G) = 1 := s.2
  have hb : B.ρ s (φ.hom b) = φ.hom b := by
    rw [← TopRep.hom_comm_apply φ (s : G) b]
    change φ.hom (B₀.ρ (f s) b) = φ.hom b
    rw [hs, map_one, one_apply_eq_self]
  rw [← μ.equivariant, hb, show X.ρ s m = m from m.2 s]

/-- The pairing `B₀ × X^N → Z^N`, `(b, m) ↦ μ (φ b) m`, of representations of `Q`. -/
noncomputable def invPairing (B₀ : TopRep.{0} k Q) {B X Z : TopRep.{0} k G}
    (φ : TopRep.res (f : G →* Q) B₀ ⟶ B) (μ : TopPairing B X Z) :
    TopPairing B₀ (invQ f hf X) (invQ f hf Z) where
  bil := LinearMap.mk₂ k (fun b m ↦ ⟨μ.bil (φ.hom b) m, invPairing_mem f hf B₀ φ μ b m⟩)
    (fun b b' m ↦ Subtype.ext (by simp)) (fun c b m ↦ Subtype.ext (by simp))
    (fun b m m' ↦ Subtype.ext (by simp)) (fun c b m ↦ Subtype.ext (by simp))
  cont := continuous_induced_rng.2 (μ.cont.comp ((φ.hom.continuous.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)))
  equivariant q b m := by
    obtain ⟨g, rfl⟩ := hf q
    apply Subtype.ext
    change μ.bil (φ.hom (B₀.ρ (f g) b)) ((invRep f hf X (f g) m : _) : X.V) =
      ((invRep f hf Z (f g) _ : _) : Z.V)
    rw [invRep_apply, invRep_apply]
    change μ.bil (φ.hom ((TopRep.res (f : G →* Q) B₀).ρ g b)) (X.ρ g m) = _
    rw [TopRep.hom_comm_apply, μ.equivariant]
    rfl

end Invariants

section Cochains

variable {k : Type} [Ring k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A cocycle of degree `m + 1` with vanishing cohomology is a coboundary. -/
theorem exists_d_eq_of_subsingleton {X : TopRep.{0} k G} {m n : ℕ} (hmn : m + 1 = n)
    (hX : Subsingleton (continuousCohomology n X))
    (x : (TopRep.homogeneousCochains X).X n)
    (hx : ((TopRep.homogeneousCochains X).d n (n + 1)).hom x = 0) :
    ∃ y, ((TopRep.homogeneousCochains X).d m n).hom y = x := by
  subst hmn
  let z := (TopRep.homogeneousCochains X).cyclesMkOfEq x (m + 2) (CochainComplex.next ℕ (m + 1))
    hx
  have hz : (TopRep.homogeneousCochains X).homologyπ (m + 1) z = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := ((TopRep.homogeneousCochains X).homologyπ_eq_zero_iff (m + 1)
    (CochainComplex.prev_nat_succ m)).1 hz
  refine ⟨y, ?_⟩
  have := congrArg (fun c ↦ (TopRep.homogeneousCochains X).iCycles (m + 1) c) hy
  simp only [HomologicalComplex.iCycles_toCycles_apply, z,
    HomologicalComplex.iCycles_cyclesMkOfEq] at this
  exact this

/-- A cocycle with zero class is a coboundary. -/
theorem exists_d_eq_of_π_eq_zero {X : TopRep.{0} k G} {m n : ℕ} (hmn : m + 1 = n)
    (x : cocycles X n) (hx : π X n x = 0) :
    ∃ y, ((TopRep.homogeneousCochains X).d m n).hom y =
      (TopRep.homogeneousCochains X).iCycles n x := by
  subst hmn
  obtain ⟨y, hy⟩ := ((TopRep.homogeneousCochains X).homologyπ_eq_zero_iff (m + 1)
    (CochainComplex.prev_nat_succ m)).1 hx
  refine ⟨y, ?_⟩
  rw [← hy, HomologicalComplex.iCycles_toCycles_apply]

/-- A coboundary has zero class. -/
theorem π_eq_zero_of_d_eq {X : TopRep.{0} k G} {m n : ℕ} (hmn : m + 1 = n)
    (x : cocycles X n) (y : (TopRep.homogeneousCochains X).X m)
    (hy : ((TopRep.homogeneousCochains X).d m n).hom y =
      (TopRep.homogeneousCochains X).iCycles n x) :
    π X n x = 0 := by
  subst hmn
  refine ((TopRep.homogeneousCochains X).homologyπ_eq_zero_iff (m + 1)
    (CochainComplex.prev_nat_succ m)).2 ⟨y, ?_⟩
  apply (TopRep.homogeneousCochains X).iCycles_injective (m + 1)
  rw [HomologicalComplex.iCycles_toCycles_apply, hy]

/-- `d ∘ d = 0` on homogeneous cochains, elementwise. This is `Standard.CohomologyLimit.d_d_apply`
for the complex `TopRep.homogeneousCochains X`, stated here because this file does not import
`Standard/ContinuousCohomologyTower.lean`. -/
theorem d_d_apply (X : TopRep.{0} k G) (i j l : ℕ)
    (x : (TopRep.homogeneousCochains X).X i) :
    ((TopRep.homogeneousCochains X).d j l).hom
      (((TopRep.homogeneousCochains X).d i j).hom x) = 0 := by
  have := ConcreteCategory.congr_hom ((TopRep.homogeneousCochains X).d_comp_d i j l) x
  simpa only [ConcreteCategory.comp_apply, TopModuleCat.hom_zero_apply] using this

/-- The cochain map induced by a compatible pair commutes with the differentials, elementwise. -/
theorem d_cochainsMap_apply {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X : TopRep.{0} k G} {Y : TopRep.{0} k H}
    (g : TopRep.res (φ : H →* G) X ⟶ Y) (i j : ℕ) (x : (TopRep.homogeneousCochains X).X i) :
    ((TopRep.homogeneousCochains Y).d i j).hom ((cochainsMap φ g).f i x) =
      (cochainsMap φ g).f j (((TopRep.homogeneousCochains X).d i j).hom x) := by
  have := ConcreteCategory.congr_hom ((cochainsMap φ g).comm i j) x
  simpa only [ConcreteCategory.comp_apply] using this

/-- `d_cochainsMap_apply` for a coefficient map over the identity of `G`. -/
theorem d_cochainsMap_id_apply {X Y : TopRep.{0} k G} (g : X ⟶ Y) (i j : ℕ)
    (x : (TopRep.homogeneousCochains X).X i) :
    ((TopRep.homogeneousCochains Y).d i j).hom
        ((cochainsMap (X := X) (ContinuousMonoidHom.id G) g).f i x) =
      (cochainsMap (X := X) (ContinuousMonoidHom.id G) g).f j
        (((TopRep.homogeneousCochains X).d i j).hom x) :=
  d_cochainsMap_apply (ContinuousMonoidHom.id G) g i j x

/-- The identity of the coefficients induces the identity on homogeneous cochains. -/
theorem cochainsMap_id_id_apply (X : TopRep.{0} k G) (n : ℕ)
    (x : (TopRep.homogeneousCochains X).X n) :
    (cochainsMap (ContinuousMonoidHom.id G) (𝟙 X)).f n x = x := by
  rw [ContinuousCohomology.cochainsMap_id]
  rfl

/-- If `a ≫ b = 0`, the composite of the maps induced on homogeneous cochains vanishes. -/
theorem cochainsMap_id_apply_eq_zero_of_comp_eq_zero {X Y Z : TopRep.{0} k G}
    (a : X ⟶ Y) (b : Y ⟶ Z) (h : a ≫ b = 0) (n : ℕ)
    (x : (TopRep.homogeneousCochains X).X n) :
    (cochainsMap (ContinuousMonoidHom.id G) b).f n
      ((cochainsMap (ContinuousMonoidHom.id G) a).f n x) = 0 := by
  rw [TauCeti.ContinuousCohomology.cochainsMap_id_apply_of_comp_eq a b h n x]
  exact congrArg (fun F ↦ (F.f n).hom x)
    (ContinuousCohomology.cochainsMap_zero (X := X) (Y := Z) (ContinuousMonoidHom.id G))

/-- Restriction along `j` commutes with a coefficient map, on the coinduced resolution. -/
private theorem resolutionMap_res_comm {N : Type} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] (j : N →ₜ* G) {X Y : TopRep.{0} k G} (ι : X ⟶ Y) :
    ∀ (i : ℕ) (F : (TopRep.resolutionX X i).V),
      (resolutionMap j (𝟙 (TopRep.res (j : N →* G) Y)) i).hom
          ((resolutionMap (ContinuousMonoidHom.id G) ι i).hom F) =
        (resolutionMap (ContinuousMonoidHom.id N)
            ((TopRep.resFunctor (j : N →* G)).map ι) i).hom
          ((resolutionMap j (𝟙 (TopRep.res (j : N →* G) X)) i).hom F)
  | 0, _ => rfl
  | i + 1, F => ContinuousMap.ext fun h ↦ resolutionMap_res_comm j ι i (F (j h))

/-- Restriction along `j` commutes with a coefficient map, on homogeneous cochains. -/
private theorem cochainsMap_res_comm {N : Type} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] (j : N →ₜ* G) {X Y : TopRep.{0} k G} (ι : X ⟶ Y) (n : ℕ)
    (x : (TopRep.homogeneousCochains X).X n) :
    (cochainsMap j (𝟙 (TopRep.res (j : N →* G) Y))).f n
        ((cochainsMap (ContinuousMonoidHom.id G) ι).f n x) =
      (cochainsMap (ContinuousMonoidHom.id N) ((TopRep.resFunctor (j : N →* G)).map ι)).f n
        ((cochainsMap j (𝟙 (TopRep.res (j : N →* G) X))).f n x) :=
  Subtype.ext (resolutionMap_res_comm j ι (n + 1) x.1)

end Cochains

section Shift

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Let `z` be a two-cocycle of `X` whose class restricts to zero along `j : N → G`, and let `ℓ`
be a one-cochain of `C(G, X)` with `d ℓ = ι z`. If `H¹(N, C(G, X)) = 0`, the one-cocycle
`z' = π ℓ` of `C(G, X) ⧸ X` restricts to zero along `j` as well. -/
theorem map_π_coindπ_eq_zero {N : Type} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] (j : N →ₜ* G) (X : TopRep.{0} k G)
    (hN : Subsingleton (continuousCohomology 1 (TopRep.res (j : N →* G) X.coind₁)))
    (z : cocycles X 2)
    (hz : ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) X)) 2 (π X 2 z) = 0)
    (ℓ : (TopRep.homogeneousCochains X.coind₁).X 1)
    (hℓ : ((TopRep.homogeneousCochains X.coind₁).d 1 2).hom ℓ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id G) (coindι X)).f 2
        ((TopRep.homogeneousCochains X).iCycles 2 z))
    (z' : cocycles (coindQuot X) 1)
    (hz' : (TopRep.homogeneousCochains (coindQuot X)).iCycles 1 z' =
      (cochainsMap (X := X.coind₁) (ContinuousMonoidHom.id G) (coindπ X)).f 1 ℓ) :
    ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) (coindQuot X))) 1
      (π (coindQuot X) 1 z') = 0 := by
  rw [TauCeti.ContinuousCohomology.map_π_apply] at hz ⊢
  obtain ⟨u, hu⟩ := exists_d_eq_of_π_eq_zero (m := 1) rfl _ hz
  rw [TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply] at hu
  have hιπ : (TopRep.resFunctor (j : N →* G)).map (coindι X) ≫
      (TopRep.resFunctor (j : N →* G)).map (coindπ X) = 0 := by
    ext v
    exact (exact_coindι X).apply_apply_eq_zero v
  -- `j^* ℓ - ι u` is a one-cocycle of `C(G, X)` over `N`, hence a coboundary `d v`
  have hc : ((TopRep.homogeneousCochains (TopRep.res (j : N →* G) X.coind₁)).d 1 2).hom
      ((cochainsMap j (𝟙 (TopRep.res (j : N →* G) X.coind₁))).f 1 ℓ -
        (cochainsMap (ContinuousMonoidHom.id N)
          ((TopRep.resFunctor (j : N →* G)).map (coindι X))).f 1 u) = 0 := by
    rw [map_sub, d_cochainsMap_apply, d_cochainsMap_id_apply, hℓ, hu, cochainsMap_res_comm,
      sub_self]
  obtain ⟨v, hv⟩ := exists_d_eq_of_subsingleton (m := 0) rfl hN _ hc
  -- so `j^* z' = π (j^* ℓ) = π (ι u + d v) = d (π v)`
  refine π_eq_zero_of_d_eq (m := 0) rfl _ ((cochainsMap (ContinuousMonoidHom.id N)
    ((TopRep.resFunctor (j : N →* G)).map (coindπ X))).f 0 v) ?_
  rw [TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply, hz', cochainsMap_res_comm,
    d_cochainsMap_id_apply, hv, map_sub, cochainsMap_id_apply_eq_zero_of_comp_eq_zero _ _ hιπ,
    sub_zero]

/-- **Dimension shift for the cup product with an inflated class.** Let `f : G → Q` be onto and
`j : N → G`, and let `μ : B × A → C` be a pairing, `φ : B₀ → B` a map from a representation of
`Q`, `w ∈ H²(Q, B₀)` and `a ∈ H²(G, A)` with zero restriction to `N`. Suppose that
`H²(G, C(G, A)) = 0` and `H¹(N, C(G, A)) = 0`, that every class of `H¹(G, C(G, A) ⧸ A)`
restricting to zero on `N` is inflated from `H¹(Q, (C(G, A) ⧸ A)^N)`, that
`H³(Q, (C(G, C) ⧸ C)^N) = 0`, and that `G` acts jointly continuously on `C`. Then
`infl(w) ⌣ a = 0` in `H⁴(G, C)`.

This is the argument of `Standard.cup_inflation_eq_zero_of_restriction_eq_zero` with the
coinduced module `C(G, A)` in place of the discrete one, carried out on cochains since there is no
long exact sequence for non-discrete coefficients. -/
theorem cup_eq_zero_of_coind [LocallyCompactSpace G]
    {Q N : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group N]
    [TopologicalSpace N] [IsTopologicalGroup N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G) {A B C : TopRep.{0} k G}
    (hC : Continuous fun x : G × C.V ↦ C.ρ x.1 x.2)
    (hAG : Subsingleton (continuousCohomology 2 A.coind₁))
    (hAN : Subsingleton (continuousCohomology 1 (TopRep.res (j : N →* G) A.coind₁)))
    (hinf : ∀ x : continuousCohomology 1 (coindQuot A),
      (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) (coindQuot A))) 1).hom x = 0 →
        ∃ y, (ContinuousCohomology.map f (invQι f hf (coindQuot A)) 1).hom y = x)
    (hQ : Subsingleton (continuousCohomology 3 (invQ f hf (coindQuot C))))
    (B₀ : TopRep.{0} k Q) (φ : TopRep.res (f : G →* Q) B₀ ⟶ B) (μ : TopPairing B A C)
    (w : continuousCohomology 2 B₀) (a : continuousCohomology 2 A)
    (ha : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) A)) 2).hom a = 0) :
    μ.cup 2 2 ((ContinuousCohomology.map f φ 2).hom w) a = 0 := by
  obtain ⟨z, rfl⟩ := (TopRep.homogeneousCochains A).homologyπ_surjective 2 a
  -- `ι z = d ℓ` in `C(G, A)`, since `H²(G, C(G, A)) = 0`
  obtain ⟨ℓ, hℓ⟩ := exists_d_eq_of_subsingleton (m := 1) rfl hAG
    ((cochainsMap (X := A) (ContinuousMonoidHom.id G) (coindι A)).f 2
      ((TopRep.homogeneousCochains A).iCycles 2 z)) (by
        rw [d_cochainsMap_id_apply, HomologicalComplex.d_iCycles_apply, _root_.map_zero])
  -- `π ℓ` is a one-cocycle `z'` of `C(G, A) ⧸ A`
  have hdz' : ((TopRep.homogeneousCochains (coindQuot A)).d 1 2).hom
      ((cochainsMap (X := A.coind₁) (ContinuousMonoidHom.id G) (coindπ A)).f 1 ℓ) = 0 := by
    rw [d_cochainsMap_id_apply, hℓ]
    exact cochainsMap_id_apply_eq_zero_of_comp_eq_zero _ _ (coindι_comp_coindπ A) 2 _
  let z' := (TopRep.homogeneousCochains (coindQuot A)).cyclesMkOfEq _ 2
    (CochainComplex.next ℕ 1) hdz'
  have hz' : (TopRep.homogeneousCochains (coindQuot A)).iCycles 1 z' =
      (cochainsMap (X := A.coind₁) (ContinuousMonoidHom.id G) (coindπ A)).f 1 ℓ :=
    HomologicalComplex.iCycles_cyclesMkOfEq _ _ _ _ _
  -- `z'` restricts to zero on `N`, so it is inflated from `Q`
  obtain ⟨y, hy⟩ := hinf _ (map_π_coindπ_eq_zero j A hAN z ha ℓ hℓ z' hz')
  -- so its cup product with `infl(w)` vanishes, as `H³(Q, (C(G, C) ⧸ C)^N) = 0`
  have hcup : (quotPairing μ).cup 2 1 ((ContinuousCohomology.map f φ 2).hom w)
      (π (coindQuot A) 1 z') = 0 := by
    rw [← hy, ← (invPairing f hf B₀ φ (quotPairing μ)).cup_map (quotPairing μ) f φ
      (invQι f hf (coindQuot A)) (invQι f hf (coindQuot C)) (fun _ _ ↦ rfl) 2 1 w y,
      @Subsingleton.elim _ hQ ((invPairing f hf B₀ φ (quotPairing μ)).cup 2 1 w y) 0,
      _root_.map_zero]
  obtain ⟨ω₀, rfl⟩ := (TopRep.homogeneousCochains B₀).homologyπ_surjective 2 w
  rw [TauCeti.ContinuousCohomology.map_π_apply, TopPairing.cup_π] at hcup ⊢
  -- on cochains, `ω ⌣ π ℓ = d η` for the cocycle `ω` of `infl(w)`; lift `η` to `l₂`
  obtain ⟨η, hη⟩ := exists_d_eq_of_π_eq_zero (m := 2) rfl _ hcup
  rw [TopPairing.iCycles_cupCocycles, hz'] at hη
  obtain ⟨l₂, hl₂⟩ := cochainsMap_coindπ_surjective C hC 2 η
  have hdω : ((TopRep.homogeneousCochains B).d 2 (2 + 1)).hom
      ((TopRep.homogeneousCochains B).iCycles 2 (cocyclesMap f φ 2 ω₀)) = 0 :=
    HomologicalComplex.d_iCycles_apply _ _ _
  -- `θ = ω ⌣ ℓ - d l₂` maps to zero in `C(G, C) ⧸ C`, so it is the image `ι κ` of a cochain of `C`
  have hθ : (cochainsMap (X := C.coind₁) (ContinuousMonoidHom.id G) (coindπ C)).f (2 + 1)
      ((coindPairing μ).cupCochain 2 1
          ((TopRep.homogeneousCochains B).iCycles 2 (cocyclesMap f φ 2 ω₀)) ℓ -
        ((TopRep.homogeneousCochains C.coind₁).d 2 (2 + 1)).hom l₂) = 0 := by
    rw [map_sub, ← d_cochainsMap_id_apply, hl₂, hη, (coindPairing μ).cupCochain_cochainsMap
      (quotPairing μ) (ContinuousMonoidHom.id G) (𝟙 B) (coindπ A) (coindπ C) (fun _ _ ↦ rfl) 2 1,
      cochainsMap_id_id_apply, sub_self]
  obtain ⟨κ, hκ⟩ := (TauCeti.ContinuousCohomology.cochainsMap_id_f_exact (isEmbedding_coindι C)
    (exact_coindι C) (2 + 1) _).1 hθ
  -- and `ι (d κ) = d θ = d (ω ⌣ ℓ) = ω ⌣ d ℓ = ι (ω ⌣ z)`, so `ω ⌣ z = d κ`
  refine π_eq_zero_of_d_eq (m := 2 + 1) (n := 2 + 2) rfl _ κ ?_
  apply TauCeti.ContinuousCohomology.cochainsMap_f_injective (ContinuousMonoidHom.id G) (coindι C)
    Function.surjective_id (isEmbedding_coindι C).injective (2 + 2)
  rw [← d_cochainsMap_id_apply, hκ, map_sub, d_d_apply, sub_zero, TopPairing.iCycles_cupCocycles,
    μ.cupCochain_cochainsMap (coindPairing μ) (ContinuousMonoidHom.id G) (𝟙 B) (coindι A)
      (coindι C) (fun _ _ ↦ rfl) 2 2, cochainsMap_id_id_apply, ← hℓ]
  have hl := (coindPairing μ).cupCochain_leibniz 2 1
    ((TopRep.homogeneousCochains B).iCycles 2 (cocyclesMap f φ 2 ω₀)) ℓ
  rw [hdω, LinearMap.map_zero₂, _root_.map_zero, zero_add, neg_one_sq, one_smul] at hl
  exact hl

end Shift

end SectionConjecture.Foundations.ContinuousCoinduction
