import SectionConjecture.Standard.CocycleRepresentatives
import SectionConjecture.Standard.UnitCocycle

/-!
# Local duality for explicit cocycles over an arbitrary algebraic closure

Let `k` be a finite extension of `ℚ_p`, `K̄` an algebraic closure and `G = Gal(K̄/k)`. Let `M` be a
finite discrete `G`-module with an equivariant nondegenerate pairing `e : M × M → μ_n(K̄)`, and `S`
a group of continuous one-cocycles `G → M` containing the coboundaries, such that
`(σ, τ) ↦ e(a σ, σ b τ)` is the coboundary of a cochain in `K̄ˣ` for `a, b ∈ S`. If
`|M^G|² p^{[k : ℚ_p] v_p(|M|)}`, which is the order of `H¹(G, M)`, is at most the square of
the number of classes of `S`, then a cocycle orthogonal to `S` lies in `S`
(`mem_of_forall_isUnitCoboundary_cup`). This is Tate's local duality for `M` in degrees `(1, 1)` and
`(2, 0)`, his formula for the Euler characteristic, and a count.
-/

namespace SectionConjecture.Standard

noncomputable section

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology CategoryTheory

variable {k Kb : Type} [Field k] [Field Kb] [Algebra k Kb] [IsAlgClosure k Kb]

/-- A biadditive map, as a `ℤ`-bilinear map. -/
def intBilinear {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module ℤ A]
    [Module ℤ B] [Module ℤ C] (f : A →+ B →+ C) :=
  LinearMap.mk₂ ℤ (fun x y ↦ f x y) (fun x y z ↦ by rw [map_add, AddMonoidHom.add_apply])
    (fun c x y ↦ by simpa using map_intCast_smul (f.flip y) ℤ ℤ c x)
    (fun x y z ↦ map_add _ _ _) (fun c x y ↦ by simpa using map_intCast_smul (f x) ℤ ℤ c y)

section Rep

variable (k Kb) (M : Type) [AddCommGroup M] [DistribMulAction Gal(Kb/k) M]

/-- A `Gal(K̄/k)`-module as a discrete representation of the absolute Galois group of `k`. -/
def galRep : TopRep.{0} ℤ (Field.absoluteGaloisGroup k) :=
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  let : DistribMulAction (Field.absoluteGaloisGroup k) M :=
    DistribMulAction.compHom M (galClosureEquiv k Kb).toMonoidHom
  ofDiscreteModule ℤ (Field.absoluteGaloisGroup k) M

variable {M}

/-- An element of `M`, in `galRep`. -/
def toGalRep : M ≃+ galRep k Kb M := AddEquiv.refl M

theorem galRep_ρ (σ : Field.absoluteGaloisGroup k) (x : M) :
    (galRep k Kb M).ρ σ (toGalRep k Kb x) = toGalRep k Kb (galClosureEquiv k Kb σ • x) := rfl

instance : DiscreteTopology (galRep k Kb M) := ⟨rfl⟩

instance [Finite M] : Finite (galRep k Kb M) := inferInstanceAs (Finite M)

variable (hM : ∀ x : M, IsLocallyConstant fun σ : Gal(Kb/k) ↦ σ • x)

include hM in
theorem isSmoothDiscrete_galRep : IsSmoothDiscrete ℤ (galRep k Kb M) where
  discreteTopology := inferInstance
  stabilizer_isOpen x :=
    ((hM ((toGalRep k Kb).symm x)).comp_continuous continuous_galClosureEquiv).isOpen_fiber
      ((toGalRep k Kb).symm x)

include hM in
theorem continuous_galRep : Continuous fun p : Field.absoluteGaloisGroup k × galRep k Kb M ↦
    (galRep k Kb M).ρ p.1 p.2 := by
  let := TopRep.distribMulAction (galRep k Kb M)
  have := (isSmoothDiscrete_galRep k Kb hM).continuousSMul
  exact continuous_smul (M := Field.absoluteGaloisGroup k) (X := galRep k Kb M)

/-- A locally constant cocycle of `Gal(K̄/k)`, as a cocycle of the absolute Galois group. -/
def toContZ1 (a : Gal(Kb/k) → M) (ha : IsLocallyConstant a)
    (hc : ∀ σ τ, a (σ * τ) = a σ + σ • a τ) : contZ1 (galRep k Kb M) :=
  ⟨fun σ ↦ toGalRep k Kb (a (galClosureEquiv k Kb σ)),
    ((ha.comp_continuous continuous_galClosureEquiv).comp (toGalRep k Kb)).continuous, fun σ τ ↦ by
      change toGalRep k Kb (a (galClosureEquiv k Kb (σ * τ))) = _
      rw [galRep_ρ, ← map_add, ← hc, map_mul]⟩

/-- A cocycle of the absolute Galois group, as a function on `Gal(K̄/k)`. -/
def ofContZ1 : contZ1 (galRep k Kb M) →+ (Gal(Kb/k) → M) where
  toFun c σ := (toGalRep k Kb).symm ((c : _ → galRep k Kb M) ((galClosureEquiv k Kb).symm σ))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ofContZ1_toContZ1 (a : Gal(Kb/k) → M) (ha : IsLocallyConstant a)
    (hc : ∀ σ τ, a (σ * τ) = a σ + σ • a τ) : ofContZ1 k Kb (toContZ1 k Kb a ha hc) = a := by
  funext σ
  change a (galClosureEquiv k Kb ((galClosureEquiv k Kb).symm σ)) = a σ
  rw [MulEquiv.apply_symm_apply]

theorem isLocallyConstant_ofContZ1 (c : contZ1 (galRep k Kb M)) :
    IsLocallyConstant (ofContZ1 k Kb c) :=
  ((IsLocallyConstant.iff_continuous _).mpr (c.2.1.comp continuous_galClosureEquiv_symm)).comp
    (toGalRep k Kb).symm

theorem ofContZ1_mul (c : contZ1 (galRep k Kb M)) (σ τ : Gal(Kb/k)) :
    ofContZ1 k Kb c (σ * τ) = ofContZ1 k Kb c σ + σ • ofContZ1 k Kb c τ := by
  have h := congrArg (toGalRep k Kb).symm
    (c.2.2 ((galClosureEquiv k Kb).symm σ) ((galClosureEquiv k Kb).symm τ))
  rw [← map_mul, map_add] at h
  have h1 : galClosureEquiv k Kb ((galClosureEquiv k Kb).symm σ) • ofContZ1 k Kb c τ =
      σ • ofContZ1 k Kb c τ := by rw [MulEquiv.apply_symm_apply]
  exact h.trans (congrArg (HAdd.hAdd (ofContZ1 k Kb c σ)) h1)

theorem toContZ1_ofContZ1 (c : contZ1 (galRep k Kb M)) :
    toContZ1 k Kb (ofContZ1 k Kb c) (isLocallyConstant_ofContZ1 k Kb c) (ofContZ1_mul k Kb c) =
      c := by
  refine Subtype.ext (funext fun σ ↦ ?_)
  change (c : _ → galRep k Kb M) ((galClosureEquiv k Kb).symm (galClosureEquiv k Kb σ)) = _
  rw [MulEquiv.symm_apply_apply]

end Rep

section Duality

variable {M : Type} [AddCommGroup M] [DistribMulAction Gal(Kb/k) M]
  (hM : ∀ x : M, IsLocallyConstant fun σ : Gal(Kb/k) ↦ σ • x)
  {n : ℕ} (e : M →+ M →+ Additive (rootsOfUnity n Kb))

/-- The cup product `(σ, τ) ↦ e(a σ, σ b τ)` of two one-cochains, with values in `K̄ˣ`. -/
def unitCup (a b : Gal(Kb/k) → M) (p : Gal(Kb/k) × Gal(Kb/k)) : Kbˣ :=
  (Additive.toMul (e (a p.1) (p.1 • b p.2)) : rootsOfUnity n Kb)

variable [CharZero k] [NeZero n]
  (he : ∀ (σ : Gal(Kb/k)) (x y : M),
    ((Additive.toMul (e (σ • x) (σ • y)) : rootsOfUnity n Kb) : Kbˣ) =
      unitsAct σ (Additive.toMul (e x y) : rootsOfUnity n Kb))

instance neZero_natCast_of_charZero : NeZero (n : k) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩

variable (k n) in
/-- `μ_n(K̄)` in `muRep k n`. -/
def rootsToMuRep : Additive (rootsOfUnity n Kb) →+ muRep k n :=
  (restrictRootsOfUnity (IsAlgClosure.equiv k Kb (AlgebraicClosure k)) n).toAdditive

omit [NeZero n] [CharZero k] in
theorem rootsToMuRep_injective : Function.Injective (rootsToMuRep (Kb := Kb) k n) := by
  intro ζ ξ h
  apply Additive.toMul.injective
  refine Subtype.ext (Units.ext ((IsAlgClosure.equiv k Kb (AlgebraicClosure k)).injective ?_))
  exact congrArg (fun z : MuCoeff k n ↦ (((Additive.toMul z : rootsOfUnity n (AlgebraicClosure k)) :
    (AlgebraicClosure k)ˣ) : AlgebraicClosure k)) h

theorem muToUnits_rootsToMuRep (ζ : Additive (rootsOfUnity n Kb)) :
    (muToUnits k n).hom (rootsToMuRep k n ζ) =
      toRep ((Additive.toMul ζ : rootsOfUnity n Kb) : Kbˣ) := rfl

include he in
/-- `e`, as a pairing of topological representations. -/
theorem rootsToMuRep_equivariant (σ : Field.absoluteGaloisGroup k) (x y : M) :
    rootsToMuRep k n (e (galClosureEquiv k Kb σ • x) (galClosureEquiv k Kb σ • y)) =
      (muRep k n).ρ σ (rootsToMuRep k n (e x y)) := by
  apply muToUnits_injective k n
  have h1 : (muToUnits k n).hom ((muRep k n).ρ σ (rootsToMuRep k n (e x y))) =
      (unitsRep k).ρ σ ((muToUnits k n).hom (rootsToMuRep k n (e x y))) :=
    congr($((muToUnits k n).hom.isIntertwining' σ) (rootsToMuRep k n (e x y)))
  refine Eq.trans ?_ h1.symm
  rw [muToUnits_rootsToMuRep, muToUnits_rootsToMuRep, ← toRep_unitsAct, ← he]

/-- `e`, as a pairing of topological representations with values in `μ_n`. -/
def galPairing : TopPairing (galRep k Kb M) (galRep k Kb M) (muRep k n) where
  bil := intBilinear (((AddMonoidHom.compHom (rootsToMuRep k n)).comp e :
    M →+ M →+ muRep k n) : galRep k Kb M →+ galRep k Kb M →+ muRep k n)
  cont := continuous_of_discreteTopology
  equivariant σ x y := rootsToMuRep_equivariant e he σ ((toGalRep k Kb).symm x)
    ((toGalRep k Kb).symm y)

/-- `e`, as a pairing of topological representations with values in the coefficients of the Brauer
group. -/
def galPairingUnits : TopPairing (galRep k Kb M) (galRep k Kb M) (unitsRep k) where
  bil := intBilinear (((AddMonoidHom.compHom (((muToUnits k n).hom.toLinearMap.toAddMonoidHom).comp
    (rootsToMuRep k n))).comp e : M →+ M →+ unitsRep k) :
      galRep k Kb M →+ galRep k Kb M →+ unitsRep k)
  cont := continuous_of_discreteTopology
  equivariant σ x y := by
    change (muToUnits k n).hom ((galPairing e he).bil _ _) = _
    rw [(galPairing e he).equivariant]
    exact congr($((muToUnits k n).hom.isIntertwining' σ) ((galPairing e he).bil x y))

/-- If the cup product of two cocycles is a coboundary in `K̄ˣ`, the invariant of the cup product
of their classes is zero. -/
theorem inv_cup_eq_zero_of_isUnitCoboundary [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {a b : Gal(Kb/k) → M} (ha : IsLocallyConstant a)
    (hac : ∀ σ τ, a (σ * τ) = a σ + σ • a τ) (hb : IsLocallyConstant b)
    (hbc : ∀ σ τ, b (σ * τ) = b σ + σ • b τ) (h : IsUnitCoboundary (unitCup e a b)) :
    inv k n ((galPairing e he).cup 1 1
      (cocycleClass (continuous_galRep k Kb hM) (toContZ1 k Kb a ha hac))
      (cocycleClass (continuous_galRep k Kb hM) (toContZ1 k Kb b hb hbc))) = 0 := by
  obtain ⟨c, hc, hcab⟩ := (isUnitCoboundary_iff _).mp h
  have hz : brInv k 0 = 0 := by
    have h := brInv_add k 0 0
    rwa [add_zero, left_eq_add] at h
  refine (congrArg (brInv k) ?_).trans hz
  have h2 := (galPairing e he).cup_coeffMap (galPairingUnits e he) (𝟙 _) (𝟙 _) (muToUnits k n)
    (fun x y ↦ rfl) 1 1 (cocycleClass (continuous_galRep k Kb hM) (toContZ1 k Kb a ha hac))
      (cocycleClass (continuous_galRep k Kb hM) (toContZ1 k Kb b hb hbc))
  rw [ContinuousCohomology.coeffMap_id] at h2
  exact h2.trans (cup_cocycleClass_eq_zero (galPairingUnits e he) _ _ continuous_unitsRep _ _
    c hc hcab)

include hM he in
/-- **Maximal isotropic groups of cocycles.** Let `M` be a finite discrete `Gal(K̄/k)`-module with
an equivariant pairing `e : M × M → μ_n(K̄)` nondegenerate on both sides, and `S` a group of
cocycles containing the coboundaries, isotropic for the cup product with values in the Brauer
group of `k`. If the order `|M^G|² p^{[k : ℚ_p] v_p(|M|)}` of `H¹(G, M)` is at most the square of
the number of classes in `S`, then a cocycle orthogonal to `S` lies in `S`. -/
theorem mem_of_forall_isUnitCoboundary_cup (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Finite M]
    (hl : ∀ x, (∀ y, e x y = 0) → x = 0) (hr : ∀ y, (∀ x, e x y = 0) → y = 0)
    (S : AddSubgroup (Gal(Kb/k) → M))
    (hSc : ∀ s ∈ S, IsLocallyConstant s ∧ ∀ σ τ, s (σ * τ) = s σ + σ • s τ)
    (hS0 : ∀ t : M, (fun σ : Gal(Kb/k) ↦ σ • t - t) ∈ S)
    (hSiso : ∀ s ∈ S, ∀ t ∈ S, IsUnitCoboundary (unitCup e s t))
    {ι : Type*} [Finite ι] (s : ι → Gal(Kb/k) → M) (hs : ∀ i, s i ∈ S)
    (hsinj : ∀ i j, (∃ t : M, ∀ σ : Gal(Kb/k), s i σ - s j σ = σ • t - t) → i = j)
    (hcard : Nat.card {x : M // ∀ σ : Gal(Kb/k), σ • x = x} ^ 2 *
      p ^ (Module.finrank ℚ_[p] k * padicValNat p (Nat.card M)) ≤ Nat.card ι ^ 2)
    {a : Gal(Kb/k) → M} (ha : IsLocallyConstant a) (hac : ∀ σ τ, a (σ * τ) = a σ + σ • a τ)
    (h : ∀ s ∈ S, IsUnitCoboundary (unitCup e a s)) : a ∈ S := by
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  let X := galRep k Kb M
  have hX := continuous_galRep k Kb hM
  have hsd := isSmoothDiscrete_galRep k Kb hM
  have hfd : IsFiniteDiscrete k X := ⟨inferInstance, inferInstance, hX⟩
  let β := galPairing (k := k) e he
  have hβ (x y : M) : β.bil (toGalRep k Kb x) (toGalRep k Kb y) = rootsToMuRep k n (e x y) := rfl
  have hl' : ∀ x, (∀ y, β.bil x y = 0) → x = 0 := fun x hx ↦
    hl x fun y ↦ rootsToMuRep_injective ((hx y).trans (map_zero _).symm)
  have hr' : ∀ y, (∀ x, β.bil x y = 0) → y = 0 := fun y hy ↦
    hr y fun x ↦ rootsToMuRep_injective ((hy x).trans (map_zero _).symm)
  have hinv0 : inv k n 0 = 0 := by
    have := inv_add (K := k) (n := n) 0 0
    rwa [add_zero, left_eq_add] at this
  -- the pairing on `H¹`
  let ν : continuousCohomology 2 (muRep k n) →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (inv k n) inv_add
  let P : continuousCohomology 1 X →+ continuousCohomology 1 X →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun x ↦ ν.comp (β.cup 1 1 x).toAddMonoidHom) fun x y ↦
      AddMonoidHom.ext fun z ↦ by
        change ν (β.cup 1 1 (x + y) z) = ν (β.cup 1 1 x z) + ν (β.cup 1 1 y z)
        rw [map_add, LinearMap.add_apply, map_add]
  have hP : ∀ x, (∀ y, P x y = 0) → x = 0 := fun x hx ↦
    eq_zero_of_forall_inv_cup_eq_zero_of_finite hsd hsd β hl' hr' x hx
  have hfin : Finite (continuousCohomology 1 X) := finite_continuousCohomology_padic p k X hfd 1
  -- the order of `H¹`
  have e₀ : continuousCohomology 0 X ≃+ X.ρ.invariants :=
    AddEquiv.ofBijective (ContinuousCohomology.zeroIso X).hom.hom.toLinearMap.toAddMonoidHom
      (ConcreteCategory.bijective_of_isIso (ContinuousCohomology.zeroIso X).hom)
  have h0 : Nat.card (continuousCohomology 0 X) =
      Nat.card {x : M // ∀ σ : Gal(Kb/k), σ • x = x} := by
    refine Nat.card_congr (e₀.toEquiv.trans ((toGalRep k Kb).symm.toEquiv.subtypeEquiv fun x ↦ ?_))
    refine ⟨fun hx σ ↦ ?_, fun hx σ ↦ hx (galClosureEquiv k Kb σ)⟩
    obtain ⟨σ, rfl⟩ := (galClosureEquiv k Kb).surjective σ
    exact hx σ
  have hfin0 : Finite (continuousCohomology 0 X) := finite_continuousCohomology_padic p k X hfd 0
  have h2 : Nat.card (continuousCohomology 2 X) = Nat.card (continuousCohomology 0 X) := by
    obtain ⟨E⟩ := nonempty_continuousCohomology_two_addEquiv hsd hsd β hl' hr'
    exact (Nat.card_congr E.toEquiv).trans (TauCeti.natCard_characterModule _)
  have h1 : Nat.card (continuousCohomology 1 X) ≤ Nat.card ι ^ 2 := by
    rw [card_continuousCohomology_one_padic p k X hfd, h2, h0, ← sq]
    exact hcard
  -- the classes of `S`
  let K : AddSubgroup (continuousCohomology 1 X) :=
    (S.comap (ofContZ1 k Kb)).map (cocycleClass hX)
  have hmem (b) (hb : b ∈ S) :
      cocycleClass hX (toContZ1 k Kb b (hSc b hb).1 (hSc b hb).2) ∈ K :=
    ⟨_, by
      change ofContZ1 k Kb _ ∈ S
      rwa [ofContZ1_toContZ1], rfl⟩
  have hK (y) (hy : y ∈ K) : ∃ b, ∃ hb : b ∈ S,
      cocycleClass hX (toContZ1 k Kb b (hSc b hb).1 (hSc b hb).2) = y := by
    obtain ⟨c, hc, rfl⟩ := hy
    exact ⟨_, hc, congrArg _ (toContZ1_ofContZ1 k Kb c)⟩
  have hdiff {b c : Gal(Kb/k) → M} (hb hb' hc hc')
      (hbc : cocycleClass hX (toContZ1 k Kb b hb hb') = cocycleClass hX (toContZ1 k Kb c hc hc')) :
      ∃ t : M, ∀ σ : Gal(Kb/k), b σ - c σ = σ • t - t := by
    rw [← sub_eq_zero, ← map_sub] at hbc
    obtain ⟨t, ht⟩ := coboundary_of_cocycleClass_eq_zero hX _ hbc
    refine ⟨(toGalRep k Kb).symm t, fun σ ↦ ?_⟩
    obtain ⟨σ, rfl⟩ := (galClosureEquiv k Kb).surjective σ
    exact ht σ
  have hcardK : Nat.card ι ≤ Nat.card K :=
    Nat.card_le_card_of_injective (fun i ↦ (⟨_, hmem _ (hs i)⟩ : K)) fun i j hij ↦
      hsinj i j (hdiff _ _ _ _ (congrArg Subtype.val hij))
  have key : cocycleClass hX (toContZ1 k Kb a ha hac) ∈ K := by
    refine mem_of_forall_pairing_eq_zero P hP K ?_ (h1.trans (Nat.pow_le_pow_left hcardK 2)) ?_
    · intro x hx y hy
      obtain ⟨b, hb, rfl⟩ := hK x hx
      obtain ⟨c, hc, rfl⟩ := hK y hy
      exact inv_cup_eq_zero_of_isUnitCoboundary hM e he _ _ _ _ (hSiso b hb c hc)
    · intro y hy
      obtain ⟨c, hc, rfl⟩ := hK y hy
      exact inv_cup_eq_zero_of_isUnitCoboundary hM e he _ _ _ _ (h c hc)
  obtain ⟨b, hb, hab⟩ := hK _ key
  obtain ⟨t, ht⟩ := hdiff _ _ _ _ hab.symm
  have : a = b + fun σ ↦ σ • t - t := funext fun σ ↦ by
    rw [Pi.add_apply, ← ht, add_sub_cancel]
  rw [this]
  exact S.add_mem hb (hS0 t)

end Duality

end

end SectionConjecture.Standard
