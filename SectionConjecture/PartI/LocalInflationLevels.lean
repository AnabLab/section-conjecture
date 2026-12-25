import SectionConjecture.PartI.LocalLevelEdge
import SectionConjecture.Standard.ContinuousCohomologyLimit
import SectionConjecture.Standard.LocalGaloisCohomology
import SectionConjecture.Standard.PadicReduction
import SectionConjecture.Standard.TwistCohomologyFinite

/-!
# Finite levels for the bottom graded piece of the local filtration

Draft §5, splitglobal.tex l.338–346: a class `Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` of geometric degree zero
whose edge class at level `m` vanishes is congruent modulo `p^m` to a class inflated from `G_k`.
This file holds the steps of that argument that do not involve `PT`.

* `BaseLevelMod p φ ψ Q m`: functions `Γ/Q → ℤ/p^m`, as a discrete module over a group `E` that
  acts on `Γ/Q` through `φ : E →* Γ`, twisted by `ψ`. For `E = G_k` and `Q = PT` it is the
  module `ℤ/p^m[Γ/PT](1)` of `Δ`-invariants (l.338–344). `baseLevelReduce` is the reduction from
  `ℤ_p[Γ/Q](ψ)` and `baseLevelCast` the transitions in `m`.
* `exists_reduceCohomology_baseLevelReduce_eq`: for `E = G_k`, with `k` a finite extension of
  `ℚ_ℓ`, every class of `H²(G_k, ℤ/p^m[Γ/Q](ψ))` is the reduction of a class of
  `H²(G_k, ℤ_p[Γ/Q](ψ))`: as `cd G_k = 2`, the transitions in `m` are onto in degree two.
* `localReduceH_mem_restrictionKernel`: the reduction of a class of geometric degree zero lies in
  `H²(Π_v, M)₁`, the kernel of restriction to `incl(Δ)`.
* `exists_eq_pow_smul_of_localReduceH_eq_zero`: a class of `Hⁿ(Π_v, ℤ_p[Γ/P](1))` whose
  reduction modulo `p^m` vanishes is divisible by `p^m`.
* `exists_map_ofDiscreteModulePair_eq_inflation`: inflation from `G ⧸ N` factors through any
  quotient `G → E` that maps onto `G ⧸ N`, given an identification of `M^N` with an `E`-module.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre
open TauCeti.ContinuousCohomology (coeffMap)

open scoped Semidirect

section BaseLevel

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D} (p : ℕ) [Fact p.Prime]
  {E : Type} [Group E] (φ : E →* Gamma ρ) (ψ : E →* ℤ_[p]ˣ) (Q : Subgroup (Gamma ρ)) (m : ℕ)

/-- **`ℤ/p^m[Γ/Q](ψ)`**: functions `Γ/Q → ℤ/p^m`, for a group `E` acting on `Γ/Q` through
`φ : E →* Γ`, twisted by `ψ` (`BaseLevelMod.instDistribMulAction`). For `E = G_k`, acting through
its image in `G ≤ Γ`, the cyclotomic twist and `Q = PT`, this is the module `ℤ/p^m[Γ/PT](1)` of
`Δ`-invariants of draft §5, splitglobal.tex l.338–344. The topology is discrete. -/
@[nolint unusedArguments]
def BaseLevelMod (_φ : E →* Gamma ρ) (_ψ : E →* ℤ_[p]ˣ) (Q : Subgroup (Gamma ρ)) (m : ℕ) : Type :=
  Gamma ρ ⧸ Q → ZMod (p ^ m)

namespace BaseLevelMod

instance : AddCommGroup (BaseLevelMod p φ ψ Q m) :=
  inferInstanceAs (AddCommGroup (Gamma ρ ⧸ Q → ZMod (p ^ m)))

instance : TopologicalSpace (BaseLevelMod p φ ψ Q m) := ⊥

instance : DiscreteTopology (BaseLevelMod p φ ψ Q m) := ⟨rfl⟩

/-- A function `Γ/Q → ℤ/p^m` as an element of `BaseLevelMod`. -/
def mk (f : Gamma ρ ⧸ Q → ZMod (p ^ m)) : BaseLevelMod p φ ψ Q m := f

/-- The function underlying an element of `BaseLevelMod`. -/
def toFun (f : BaseLevelMod p φ ψ Q m) : Gamma ρ ⧸ Q → ZMod (p ^ m) := f

instance [Finite (Gamma ρ ⧸ Q)] : Finite (BaseLevelMod p φ ψ Q m) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact inferInstanceAs (Finite (Gamma ρ ⧸ Q → ZMod (p ^ m)))

end BaseLevelMod

/-- The action of `e ∈ E` on `ℤ/p^m[Γ/Q](ψ)`: `f ↦ (y ↦ ψ(e) f(φ(e)⁻¹ y))`. -/
def baseLevelAction : E →* AddMonoid.End (BaseLevelMod p φ ψ Q m) where
  toFun e :=
    { toFun := fun f ↦ BaseLevelMod.mk p φ ψ Q m fun y ↦
        PadicInt.toZModPow m ((ψ e : ℤ_[p]ˣ) : ℤ_[p]) *
          BaseLevelMod.toFun p φ ψ Q m f ((φ e)⁻¹ • y)
      map_zero' := by
        funext y
        exact mul_zero _
      map_add' := fun f f' ↦ by
        funext y
        exact mul_add _ _ _ }
  map_one' := by
    refine AddMonoidHom.ext fun f ↦ funext fun y ↦ ?_
    change PadicInt.toZModPow m ((ψ 1 : ℤ_[p]ˣ) : ℤ_[p]) * f ((φ 1)⁻¹ • y) = f y
    simp
  map_mul' e e' := by
    refine AddMonoidHom.ext fun f ↦ funext fun y ↦ ?_
    change PadicInt.toZModPow m ((ψ (e * e') : ℤ_[p]ˣ) : ℤ_[p]) * f ((φ (e * e'))⁻¹ • y) =
      PadicInt.toZModPow m ((ψ e : ℤ_[p]ˣ) : ℤ_[p]) *
        (PadicInt.toZModPow m ((ψ e' : ℤ_[p]ˣ) : ℤ_[p]) * f ((φ e')⁻¹ • (φ e)⁻¹ • y))
    simp [mul_smul, mul_assoc]

/-- `E` acts on `ℤ/p^m[Γ/Q](ψ)` through `baseLevelAction`. -/
instance BaseLevelMod.instDistribMulAction : DistribMulAction E (BaseLevelMod p φ ψ Q m) :=
  DistribMulAction.compHom _ (baseLevelAction p φ ψ Q m)

/-- The action of `e ∈ E` on `ℤ/p^m[Γ/Q](ψ)`: `f ↦ (y ↦ ψ(e) f(φ(e)⁻¹ y))`. -/
theorem BaseLevelMod.smul_apply (e : E) (f : BaseLevelMod p φ ψ Q m) (y : Gamma ρ ⧸ Q) :
    BaseLevelMod.toFun p φ ψ Q m (e • f) y =
      PadicInt.toZModPow m ((ψ e : ℤ_[p]ˣ) : ℤ_[p]) *
        BaseLevelMod.toFun p φ ψ Q m f ((φ e)⁻¹ • y) :=
  rfl

/-- **`ℤ/p^m[Γ/Q](ψ)` is a smooth `E`-module** for continuous `φ` and `ψ`, an open subgroup `Q`
of finite index and a topological group `Γ`. -/
theorem BaseLevelMod.continuousSMul [TopologicalSpace E] [IsTopologicalGroup (Gamma ρ)]
    [Finite (Gamma ρ ⧸ Q)] (hφ : Continuous φ) (hψ : Continuous ψ)
    (hQ : IsOpen (Q : Set (Gamma ρ))) :
    ContinuousSMul E (BaseLevelMod p φ ψ Q m) := by
  have : DiscreteTopology (Gamma ρ ⧸ Q) := QuotientGroup.discreteTopology hQ
  refine ⟨continuous_prod_of_discrete_right.2 fun f ↦ ?_⟩
  have h1 : Continuous fun e : E ↦ PadicInt.toZModPow m ((ψ e : ℤ_[p]ˣ) : ℤ_[p]) :=
    (PadicInt.continuous_toZModPow m).comp (Units.continuous_val.comp hψ)
  have h2 (y : Gamma ρ ⧸ Q) : Continuous fun e : E ↦
      PadicInt.toZModPow m ((ψ e : ℤ_[p]ˣ) : ℤ_[p]) *
        BaseLevelMod.toFun p φ ψ Q m f ((φ e)⁻¹ • y) := by
    have h3 : Continuous fun e : E ↦ (φ e)⁻¹ • y := hφ.inv.smul continuous_const
    exact (continuous_of_discreteTopology (f := fun a : ZMod (p ^ m) × (Gamma ρ ⧸ Q) ↦
      a.1 * BaseLevelMod.toFun p φ ψ Q m f a.2)).comp (h1.prodMk h3)
  refine continuous_discrete_rng.mpr fun f' ↦ ?_
  have : (fun e : E ↦ e • f) ⁻¹' {f'} = ⋂ y, (fun e : E ↦
      PadicInt.toZModPow m ((ψ e : ℤ_[p]ˣ) : ℤ_[p]) *
        BaseLevelMod.toFun p φ ψ Q m f ((φ e)⁻¹ • y)) ⁻¹' {BaseLevelMod.toFun p φ ψ Q m f' y} := by
    ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact funext_iff
  rw [this]
  exact isOpen_iInter_of_finite fun y ↦ (isOpen_discrete _).preimage (h2 y)

variable [TopologicalSpace E] [IsTopologicalGroup E] [Finite (Gamma ρ ⧸ Q)]

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- Reduction modulo `p^m` of functions `Γ/Q → ℤ_p` is continuous. -/
theorem continuous_baseLevelReduce :
    Continuous fun F : Gamma ρ ⧸ Q → ℤ_[p] ↦
      BaseLevelMod.mk p φ ψ Q m fun y ↦ PadicInt.toZModPow m (F y) := by
  refine continuous_discrete_rng.mpr fun f ↦ ?_
  have : (fun F : Gamma ρ ⧸ Q → ℤ_[p] ↦
      BaseLevelMod.mk p φ ψ Q m fun y ↦ PadicInt.toZModPow m (F y)) ⁻¹' {f} =
      ⋂ y, (fun F : Gamma ρ ⧸ Q → ℤ_[p] ↦ PadicInt.toZModPow m (F y)) ⁻¹'
        {BaseLevelMod.toFun p φ ψ Q m f y} := by
    ext F
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact funext_iff
  rw [this]
  exact isOpen_iInter_of_finite fun y ↦ (isOpen_discrete _).preimage
    ((PadicInt.continuous_toZModPow m).comp (continuous_apply y))

/-- **Reduction** `ℤ_p[Γ/Q](ψ) → ℤ/p^m[Γ/Q](ψ)`, a morphism of `TopRep ℤ E` out of the
underlying additive representation of `ℤ_p[Γ/Q](ψ)`. -/
def baseLevelReduce :
    TopRep.restrictScalarsInt.obj (twistRep ψ (TopRep.res φ (gammaPermRep ρ p Q))) ⟶
      ofDiscreteModule ℤ E (BaseLevelMod p φ ψ Q m) :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toFun := fun F ↦ BaseLevelMod.mk p φ ψ Q m fun y ↦ PadicInt.toZModPow m (F y)
          map_add' := fun F F' ↦ funext fun y ↦ map_add _ _ _
          map_smul' := fun n F ↦ funext fun y ↦ by
            change PadicInt.toZModPow m (n • F y) = n • PadicInt.toZModPow m (F y)
            exact map_zsmul _ _ _
          cont := continuous_baseLevelReduce p φ ψ Q m }
      isIntertwining' := fun e ↦ by
        refine ContinuousLinearMap.ext fun F ↦ funext fun y ↦ ?_
        change PadicInt.toZModPow m (((ψ e : ℤ_[p]ˣ) : ℤ_[p]) * F ((φ e)⁻¹ • y)) =
          PadicInt.toZModPow m ((ψ e : ℤ_[p]ˣ) : ℤ_[p]) *
            PadicInt.toZModPow m (F ((φ e)⁻¹ • y))
        exact map_mul _ _ _ }

variable {m} {m' : ℕ}

/-- The reduction `ℤ/p^{m'}[Γ/Q](ψ) → ℤ/p^m[Γ/Q](ψ)` for `m ≤ m'`, on underlying groups. -/
def baseLevelCastHom (h : m ≤ m') : BaseLevelMod p φ ψ Q m' →+ BaseLevelMod p φ ψ Q m where
  toFun f := BaseLevelMod.mk p φ ψ Q m fun y ↦
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (BaseLevelMod.toFun p φ ψ Q m' f y)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

omit [TopologicalSpace E] [IsTopologicalGroup E] [Finite (Gamma ρ ⧸ Q)] in
/-- The transition `baseLevelCastHom` is `E`-equivariant. -/
theorem baseLevelCastHom_smul (h : m ≤ m') (e : E) (f : BaseLevelMod p φ ψ Q m') :
    baseLevelCastHom p φ ψ Q h (e • f) = e • baseLevelCastHom p φ ψ Q h f :=
  funext fun y ↦ by
    change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
        (PadicInt.toZModPow m' ((ψ e : ℤ_[p]ˣ) : ℤ_[p]) *
          BaseLevelMod.toFun p φ ψ Q m' f ((φ e)⁻¹ • y)) =
      PadicInt.toZModPow m ((ψ e : ℤ_[p]ˣ) : ℤ_[p]) *
        ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
          (BaseLevelMod.toFun p φ ψ Q m' f ((φ e)⁻¹ • y))
    rw [map_mul, ZMod.castHom_apply, PadicInt.cast_toZModPow m m' h]

/-- **Reduction between finite levels** `ℤ/p^{m'}[Γ/Q](ψ) → ℤ/p^m[Γ/Q](ψ)` for `m ≤ m'`. -/
def baseLevelCast (h : m ≤ m') :
    ofDiscreteModule ℤ E (BaseLevelMod p φ ψ Q m') ⟶
      ofDiscreteModule ℤ E (BaseLevelMod p φ ψ Q m) :=
  ofDiscreteModuleMap (baseLevelCastHom p φ ψ Q h).toIntLinearMap
    (baseLevelCastHom_smul p φ ψ Q h)

omit [TopologicalSpace E] [IsTopologicalGroup E] [Finite (Gamma ρ ⧸ Q)] in
/-- The transitions `baseLevelCast` are identities for `m = m`. -/
theorem baseLevelCast_refl : baseLevelCast p φ ψ Q (le_refl m) = 𝟙 _ :=
  TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun f ↦ funext fun y ↦ by
    change ZMod.castHom (pow_dvd_pow p (le_refl m)) (ZMod (p ^ m))
      (BaseLevelMod.toFun p φ ψ Q m f y) = _
    rw [ZMod.castHom_apply, ZMod.cast_id]
    rfl))

omit [TopologicalSpace E] [IsTopologicalGroup E] [Finite (Gamma ρ ⧸ Q)] in
/-- The transitions `baseLevelCast` compose. -/
theorem baseLevelCast_comp {m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'') :
    baseLevelCast p φ ψ Q h' ≫ baseLevelCast p φ ψ Q h = baseLevelCast p φ ψ Q (h.trans h') :=
  TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun f ↦ funext fun y ↦ by
    change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (ZMod.castHom (pow_dvd_pow p h')
      (ZMod (p ^ m')) (BaseLevelMod.toFun p φ ψ Q m'' f y)) =
        ZMod.castHom (pow_dvd_pow p (h.trans h')) (ZMod (p ^ m))
          (BaseLevelMod.toFun p φ ψ Q m'' f y)
    exact DFunLike.congr_fun (ZMod.castHom_comp (pow_dvd_pow p h) (pow_dvd_pow p h')) _))

omit [TopologicalSpace E] [IsTopologicalGroup E] [Finite (Gamma ρ ⧸ Q)] in
/-- The transitions `baseLevelCast` are onto. -/
theorem baseLevelCast_surjective (h : m ≤ m') :
    Function.Surjective (baseLevelCast p φ ψ Q h).hom := by
  have hs := ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)))
  intro f
  obtain ⟨f', hf'⟩ := hs.comp_left (BaseLevelMod.toFun p φ ψ Q m f)
  exact ⟨BaseLevelMod.mk p φ ψ Q m' f', hf'⟩

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- Reduction is compatible with the transitions. -/
theorem baseLevelReduce_comp_baseLevelCast (h : m ≤ m') :
    baseLevelReduce p φ ψ Q m' ≫ baseLevelCast p φ ψ Q h = baseLevelReduce p φ ψ Q m :=
  TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun F ↦ funext fun y ↦
    PadicInt.cast_toZModPow m m' h (F y)))

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- Reduction `ℤ_p[Γ/Q](ψ) → ∏_m ℤ/p^m[Γ/Q](ψ)` is a topological embedding. -/
theorem isEmbedding_baseLevelReduce :
    Topology.IsEmbedding fun (F : TopRep.restrictScalarsInt.obj
      (twistRep ψ (TopRep.res φ (gammaPermRep ρ p Q)))) (m : ℕ) ↦
        (baseLevelReduce p φ ψ Q m).hom F := by
  change Topology.IsEmbedding fun (F : Gamma ρ ⧸ Q → ℤ_[p]) (m : ℕ) ↦
    BaseLevelMod.mk p φ ψ Q m fun y ↦ PadicInt.toZModPow m (F y)
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact continuous_pi fun m ↦ continuous_baseLevelReduce p φ ψ Q m
  · intro F F' hF
    funext y
    exact PadicInt.ext_of_toZModPow.mp fun n ↦ congrFun (congrFun hF n) y

omit [TopologicalSpace E] [IsTopologicalGroup E] in
/-- Every compatible family of reductions comes from `ℤ_p[Γ/Q](ψ)`. -/
theorem exists_baseLevelReduce_eq (y : ∀ m, ofDiscreteModule ℤ E (BaseLevelMod p φ ψ Q m))
    (hy : ∀ m, (baseLevelCast p φ ψ Q (Nat.le_succ m)).hom (y (m + 1)) = y m) :
    ∃ F : TopRep.restrictScalarsInt.obj (twistRep ψ (TopRep.res φ (gammaPermRep ρ p Q))),
      ∀ m, (baseLevelReduce p φ ψ Q m).hom F = y m := by
  have hy' : ∀ m n (h : m ≤ n), (baseLevelCast p φ ψ Q h).hom (y n) = y m := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => rw [baseLevelCast_refl]; rfl
    | succ n hmn ih =>
      rw [← baseLevelCast_comp p φ ψ Q hmn (Nat.le_succ n), ← ih, ← hy n]
      rfl
  let F : Gamma ρ ⧸ Q → ℤ_[p] := fun a ↦ PadicInt.fromInverseLimit p
    ⟨fun n ↦ BaseLevelMod.toFun p φ ψ Q n (y n) a, fun m n h ↦ by
      have := congrFun (hy' m n h) a
      exact this⟩
  refine ⟨F, fun m ↦ funext fun a ↦ ?_⟩
  exact DFunLike.congr_fun (PadicInt.toZModPow_fromInverseLimit p m) _

/-- `ℤ/p^m[Γ/Q](ψ)` is a finite discrete `E`-module. -/
theorem isFiniteDiscreteRep_baseLevelMod [IsTopologicalGroup (Gamma ρ)] (hφ : Continuous φ)
    (hψ : Continuous ψ) (hQ : IsOpen (Q : Set (Gamma ρ))) (m : ℕ) :
    Standard.IsFiniteDiscreteRep (ofDiscreteModule ℤ E (BaseLevelMod p φ ψ Q m)) := by
  have := BaseLevelMod.continuousSMul p φ ψ Q m hφ hψ hQ
  exact ⟨inferInstanceAs (Finite (BaseLevelMod p φ ψ Q m)),
    inferInstanceAs (DiscreteTopology (BaseLevelMod p φ ψ Q m)),
    (continuous_smul : Continuous fun x : E × BaseLevelMod p φ ψ Q m ↦ x.1 • x.2)⟩

/-- **A class at level `m` lifts to `ℤ_p` coefficients when the transitions are onto.** Let `E` be
compact. If the transitions `Hⁿ(E, ℤ/p^{j+1}[Γ/Q](ψ)) → Hⁿ(E, ℤ/p^j[Γ/Q](ψ))` are onto for
all `j`, every class of `Hⁿ(E, ℤ/p^m[Γ/Q](ψ))` lifts to a compatible system, which is the image of
a class of `Hⁿ(E, ℤ_p[Γ/Q](ψ))` (`Standard.exists_map_eq_of_isInverseLimit`). -/
theorem exists_map_baseLevelReduce_eq [CompactSpace E] [IsTopologicalGroup (Gamma ρ)]
    (hφ : Continuous φ) (hψ : Continuous ψ) (hQ : IsOpen (Q : Set (Gamma ρ))) (n : ℕ)
    (hs : ∀ j, Function.Surjective (coeffMap (baseLevelCast p φ ψ Q (Nat.le_succ j)) n))
    (m : ℕ) (w : continuousCohomology n (ofDiscreteModule ℤ E (BaseLevelMod p φ ψ Q m))) :
    ∃ z, coeffMap (baseLevelReduce p φ ψ Q m) n z = w := by
  have hc : ∀ {i j l : ℕ} (h : i ≤ j) (h' : j ≤ l)
      (x : continuousCohomology n (ofDiscreteModule ℤ E (BaseLevelMod p φ ψ Q l))),
      coeffMap (baseLevelCast p φ ψ Q h) n (coeffMap (baseLevelCast p φ ψ Q h') n x) =
        coeffMap (baseLevelCast p φ ψ Q (h.trans h')) n x := by
    intro i j l h h' x
    rw [← CategoryTheory.comp_apply, ← TauCeti.ContinuousCohomology.coeffMap_comp,
      baseLevelCast_comp]
  -- lifts of `w` to the levels `m + j`
  let a : ∀ j, continuousCohomology n (ofDiscreteModule ℤ E (BaseLevelMod p φ ψ Q (m + j))) :=
    fun j ↦ Nat.rec (motive := fun j ↦
      continuousCohomology n (ofDiscreteModule ℤ E (BaseLevelMod p φ ψ Q (m + j))))
      w (fun j x ↦ (hs (m + j) x).choose) j
  have ha (j : ℕ) : coeffMap (baseLevelCast p φ ψ Q (Nat.le_succ (m + j))) n (a (j + 1)) = a j :=
    (hs (m + j) (a j)).choose_spec
  have haw (j : ℕ) : coeffMap (baseLevelCast p φ ψ Q (Nat.le_add_right m j)) n (a j) = w := by
    induction j with
    | zero =>
      change coeffMap (baseLevelCast p φ ψ Q (le_refl m)) n w = w
      rw [baseLevelCast_refl, TauCeti.ContinuousCohomology.coeffMap_id]
      rfl
    | succ j ih =>
      rw [← ih, ← ha j, hc]
  -- the compatible system through `w`
  let W : ∀ i, continuousCohomology n (ofDiscreteModule ℤ E (BaseLevelMod p φ ψ Q i)) :=
    fun i ↦ coeffMap (baseLevelCast p φ ψ Q (Nat.le_add_left i m)) n (a i)
  have hW (i : ℕ) : coeffMap (baseLevelCast p φ ψ Q (Nat.le_succ i)) n (W (i + 1)) = W i := by
    change coeffMap (baseLevelCast p φ ψ Q (Nat.le_succ i)) n
        (coeffMap (baseLevelCast p φ ψ Q (Nat.le_add_left (i + 1) m)) n (a (i + 1))) =
      coeffMap (baseLevelCast p φ ψ Q (Nat.le_add_left i m)) n (a i)
    rw [hc, ← ha i, hc]
  obtain ⟨z, hz⟩ := Standard.exists_map_eq_of_isInverseLimit
    (TopRep.restrictScalarsInt.obj (twistRep ψ (TopRep.res φ (gammaPermRep ρ p Q))))
    (fun i ↦ ofDiscreteModule ℤ E (BaseLevelMod p φ ψ Q i))
    (fun i ↦ isFiniteDiscreteRep_baseLevelMod p φ ψ Q hφ hψ hQ i)
    (fun i ↦ baseLevelReduce p φ ψ Q i) (fun i ↦ baseLevelCast p φ ψ Q (Nat.le_succ i))
    (fun i ↦ baseLevelCast_surjective p φ ψ Q (Nat.le_succ i))
    (fun i ↦ baseLevelReduce_comp_baseLevelCast p φ ψ Q (Nat.le_succ i))
    (isEmbedding_baseLevelReduce p φ ψ Q) (exists_baseLevelReduce_eq p φ ψ Q) n W hW
  exact ⟨z, (hz m).trans (haw m)⟩

end BaseLevel

section Padic

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D} [IsTopologicalGroup (Gamma ρ)]
  (p : ℕ) [Fact p.Prime] (Q : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ Q)]
  (ℓ : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k]
  (φ : Field.absoluteGaloisGroup k →* Gamma ρ) (ψ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ)

include ℓ

attribute [local instance] TopRep.distribMulAction in
/-- **The transitions are onto in degree two for a `p`-adic field** (draft §5, splitglobal.tex
l.338–346): for `k` a finite extension of `ℚ_ℓ`, `H²(G_k, ℤ/p^{m'}[Γ/Q](ψ)) → H²(G_k,
ℤ/p^m[Γ/Q](ψ))` is onto, since the obstruction lies in `H³` of the finite kernel, which vanishes
as `cd G_k = 2` (`Standard.subsingleton_continuousCohomology_padic`). -/
theorem surjective_map_baseLevelCast_padic (hφ : Continuous φ) (hψ : Continuous ψ)
    (hQ : IsOpen (Q : Set (Gamma ρ))) {m m' : ℕ} (h : m ≤ m') :
    Function.Surjective (coeffMap (baseLevelCast p φ ψ Q h) 2) := by
  have := BaseLevelMod.continuousSMul p φ ψ Q m' hφ hψ hQ
  let K := (baseLevelCastHom p φ ψ Q h).ker
  have hK : ∀ (g : Field.absoluteGaloisGroup k), ∀ x ∈ K, g • x ∈ K := fun g x hx ↦ by
    change baseLevelCastHom p φ ψ Q h (g • x) = 0
    rw [baseLevelCastHom_smul, show baseLevelCastHom p φ ψ Q h x = 0 from hx, smul_zero]
  let := K.restrictDistribMulAction hK
  have : ContinuousSMul (Field.absoluteGaloisGroup k) K :=
    K.restrictDistribMulAction_continuousSMul hK
  let S : TauCeti.ContCohomology.DiscreteShortExact (Field.absoluteGaloisGroup k) K
      (BaseLevelMod p φ ψ Q m') (BaseLevelMod p φ ψ Q m) :=
    { incl := K.subtype
      proj := baseLevelCastHom p φ ψ Q h
      incl_equivariant := K.restrictDistribMulAction_coe_smul hK
      proj_equivariant := baseLevelCastHom_smul p φ ψ Q h
      incl_injective := K.subtype_injective
      proj_surjective := baseLevelCast_surjective p φ ψ Q h
      exact := fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩ }
  have hfin : Standard.IsFiniteDiscrete k (ofDiscreteModule ℤ (Field.absoluteGaloisGroup k) K) :=
    { finite := inferInstanceAs (Finite K)
      discrete := inferInstanceAs (DiscreteTopology K)
      continuous_action :=
        (continuous_smul : Continuous fun x : Field.absoluteGaloisGroup k × K ↦ x.1 • x.2) }
  have := Standard.subsingleton_continuousCohomology_padic ℓ k _ hfin (n := 3) le_rfl
  exact S.coeffMap_proj_surjective (n := 2)

/-- **Lifting through `cd G_k = 2`** (draft §5, splitglobal.tex l.338–346): for `k` a finite
extension of `ℚ_ℓ`, every class of `H²(G_k, ℤ/p^m[Γ/Q](ψ))` is the reduction of a class of
`H²(G_k, ℤ_p[Γ/Q](ψ))`. The transitions in `m` are onto in degree two
(`surjective_map_baseLevelCast_padic`), so the class lifts to a compatible system, and then to
`ℤ_p` coefficients (`exists_map_baseLevelReduce_eq`). -/
theorem exists_reduceCohomology_baseLevelReduce_eq (hφ : Continuous φ) (hψ : Continuous ψ)
    (hQ : IsOpen (Q : Set (Gamma ρ))) (m : ℕ)
    (w : continuousCohomology 2
      (ofDiscreteModule ℤ (Field.absoluteGaloisGroup k) (BaseLevelMod p φ ψ Q m))) :
    ∃ z : continuousCohomology 2 (twistRep ψ (TopRep.res φ (gammaPermRep ρ p Q))),
      Standard.reduceCohomology (baseLevelReduce p φ ψ Q m) 2 z = w := by
  obtain ⟨z, hz⟩ := exists_map_baseLevelReduce_eq p φ ψ Q hφ hψ hQ 2
    (fun j ↦ surjective_map_baseLevelCast_padic p Q ℓ k φ ψ hφ hψ hQ (Nat.le_succ j)) m w
  refine ⟨ContCohomology.restrictScalarsIntEquiv _ 2 z, ?_⟩
  change coeffMap (baseLevelReduce p φ ψ Q m) 2
    ((ContCohomology.restrictScalarsIntEquiv _ 2).symm
      (ContCohomology.restrictScalarsIntEquiv _ 2 z)) = w
  rw [AddEquiv.symm_apply_apply]
  exact hz

end Padic

section Geometric

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* ContinuousOut D}

/-- `Π → Γ` sends `incl d` to `inl d`: `Δ` acts on `Γ/P` through translations by `T`. -/
theorem toGammaHom_incl (s : AbelianSplitting ρ) (d : D) :
    AbelianSplitting.toGammaHom ρ s (OuterPullback.incl ρ d) =
      SemidirectProduct.inl (d : TopologicalAbelianization D) :=
  geomToGamma_apply s d

end Geometric

section Kernel

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (P : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ P)] (m : ℕ)

omit [IsTopologicalGroup G] in
/-- **The reduction of a class of geometric degree zero lies in `H²(Π_v, M)₁`** (draft §5,
splitglobal.tex l.338–346): for a centre-free `Δ`, if `Y ∈ H²(Π_v, ℤ_p[Γ/P](1))` restricts to
zero on `Δ`, its reduction to `M = ℤ/p^m[Γ/P](1)` restricts to zero on `incl(Δ)`
(`res_geomKernel_eq_zero`). -/
theorem localReduceH_mem_restrictionKernel [T2Space (OuterPullback (ρ.comp ιv))]
    [ContinuousSMul (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)]
    (hc : Subgroup.center D = ⊥)
    (Y : continuousCohomology 2 (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)))
    (hY : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2 Y = 0) :
    localReduceH ιv p s χ P m 2 Y ∈ restrictionKernel (OuterPullback (ρ.comp ιv))
      (LocalLevelMod ιv p s χ P m) (geomKernel (ρ.comp ιv)) := by
  refine res_geomKernel_eq_zero (ρ.comp ιv) hc
    (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) 2 _ ?_
  have h := congrArg (fun f ↦ f ((ContCohomology.restrictScalarsIntEquiv
      (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) 2).symm Y))
    (ContinuousCohomology.map_comp_res (OuterPullback.inclHom (ρ.comp ιv))
      (localLevelReduce ιv p s χ P m) 2)
  simp only [CategoryTheory.comp_apply] at h
  rw [localReduceH, h, map_restrictScalarsIntEquiv_symm_eq_zero _ _ 2 Y hY, map_zero]

end Kernel

section Divisible

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (P : Subgroup (Gamma ρ))
  (m : ℕ)

/-- **Multiplication by `p^m`** on `ℤ_p[Γ/P](1)` over `Π_v = OuterPullback (ρ.comp ιv)`, as an
endomorphism of the underlying additive representation. -/
def localMulPow :
    TopRep.restrictScalarsInt.obj (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) ⟶
      TopRep.restrictScalarsInt.obj
        (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) :=
  TopRep.ofHom
    { toContinuousLinearMap := ((p ^ m : ℕ) : ℤ) • ContinuousLinearMap.id ℤ
        (TopRep.restrictScalarsInt.obj
          (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))).V
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun v ↦
        (map_zsmul ((TopRep.restrictScalarsInt.obj (TopRep.res (OuterPullback.comap ρ ιv)
          (twistPermRep p s χ P))).ρ g) ((p ^ m : ℕ) : ℤ) v).symm }

omit [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- `localMulPow` multiplies every value by `p^m`. -/
theorem localMulPow_hom_apply (v : Gamma ρ ⧸ P → ℤ_[p]) (y : Gamma ρ ⧸ P) :
    ((localMulPow ιv p s χ P m).hom v : Gamma ρ ⧸ P → ℤ_[p]) y =
      ((p ^ m : ℕ) : ℤ_[p]) * v y := by
  change (((p ^ m : ℕ) : ℤ) • v) y = _
  rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast]

omit [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- Multiplication by `p^m` is a closed embedding of `ℤ_p[Γ/P](1)` into itself. -/
theorem isEmbedding_localMulPow [Finite (Gamma ρ ⧸ P)] :
    Topology.IsEmbedding (localMulPow ιv p s χ P m).hom := by
  have hpm : ((p ^ m : ℕ) : ℤ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
  let F : (Gamma ρ ⧸ P → ℤ_[p]) → Gamma ρ ⧸ P → ℤ_[p] := fun v ↦ (localMulPow ιv p s χ P m).hom v
  have hinj : Function.Injective F := fun v v' hv ↦ funext fun y ↦ mul_left_cancel₀ hpm
    (((localMulPow_hom_apply ιv p s χ P m v y).symm.trans (congrFun hv y)).trans
      (localMulPow_hom_apply ιv p s χ P m v' y))
  have hcont : Continuous F := (localMulPow ιv p s χ P m).hom.continuous
  exact (hcont.isClosedEmbedding hinj).isEmbedding

omit [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- `0 → ℤ_p[Γ/P](1) → ℤ_p[Γ/P](1) → ℤ/p^m[Γ/P](1) → 0`, multiplication by `p^m` followed by
reduction, is exact in the middle (`PadicInt.ker_toZModPow`). -/
theorem exact_localMulPow_localLevelReduce [Finite (Gamma ρ ⧸ P)] :
    Function.Exact (localMulPow ιv p s χ P m).hom (localLevelReduce ιv p s χ P m).hom := by
  rintro (v : Gamma ρ ⧸ P → ℤ_[p])
  have key : (localLevelReduce ιv p s χ P m).hom v = 0 ↔
      ∀ y, PadicInt.toZModPow m (v y) = 0 := funext_iff
  rw [key]
  constructor
  · intro hv
    have hy : ∀ y, ∃ a : ℤ_[p], v y = ((p ^ m : ℕ) : ℤ_[p]) * a := fun y ↦ by
      have h0 := hv y
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h0
      obtain ⟨a, ha⟩ := h0
      exact ⟨a, by rw [ha, Nat.cast_pow]⟩
    choose a ha using hy
    exact ⟨a, funext fun y ↦ (localMulPow_hom_apply ιv p s χ P m a y).trans (ha y).symm⟩
  · rintro ⟨a, rfl⟩ y
    have h0 : PadicInt.toZModPow m (((p ^ m : ℕ) : ℤ_[p]) * a y) = 0 := by
      rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    exact (congrArg (PadicInt.toZModPow m) (localMulPow_hom_apply ιv p s χ P m a y)).trans h0

/-- The lift `ℤ/p^m[Γ/P](1) → ℤ_p[Γ/P](1)`, `f ↦ (y ↦ val (f y))`, a set-theoretic section of
the reduction `localLevelReduce`. -/
def localLevelLift :
    (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).V →
      (TopRep.restrictScalarsInt.obj
        (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))).V :=
  fun f y ↦ ((LevelMod.toFun p s χ P m f y).val : ℤ_[p])

omit [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- `localLevelLift` is a section of the reduction `localLevelReduce`. -/
theorem localLevelReduce_localLevelLift [Finite (Gamma ρ ⧸ P)]
    (z : (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).V) :
    (localLevelReduce ιv p s χ P m).hom (localLevelLift ιv p s χ P m z) = z :=
  funext fun y ↦ by
    change PadicInt.toZModPow m ((LevelMod.toFun p s χ P m z y).val : ℤ_[p]) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
    rfl

/-- The orbit maps of `ℤ_p[Γ/P](1)` over `Π_v` are continuous: their reductions modulo every
`p^j` are, by `LocalLevelMod.continuousSMul`. -/
theorem continuous_res_twistPermRep_ρ [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ)
    (hχ : Continuous χ) (hP : IsOpen (P : Set (Gamma ρ))) (hιv : Continuous ιv)
    (v : Gamma ρ ⧸ P → ℤ_[p]) :
    Continuous fun h : OuterPullback (ρ.comp ιv) ↦
      ((TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)).ρ h v :
        Gamma ρ ⧸ P → ℤ_[p]) := by
  refine continuous_pi fun y ↦ Standard.continuous_padicInt_of_residues _ fun j ↦ ?_
  have := LocalLevelMod.continuousSMul ιv p s χ P j hρ hχ hP hιv
  have h1 : Continuous fun h : OuterPullback (ρ.comp ιv) ↦ h •
      (show LocalLevelMod ιv p s χ P j from LevelMod.mk p s χ P j fun y ↦
        PadicInt.toZModPow j (v y)) :=
    continuous_id.smul continuous_const
  refine ((continuous_of_discreteTopology (f := fun z : LocalLevelMod ιv p s χ P j ↦
    LevelMod.toFun p s χ P j z y)).comp h1).congr fun h ↦ ?_
  change PadicInt.toZModPow j (((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ιv h)) :
      ℤ_[p]ˣ) : ℤ_[p])) * PadicInt.toZModPow j
        (v ((AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ιv h))⁻¹ • y)) =
    PadicInt.toZModPow j (((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ιv h)) :
      ℤ_[p]ˣ) : ℤ_[p]) *
        v ((AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ιv h))⁻¹ • y))
  rw [map_mul]

/-- **An equivariant continuous family of sections** of the reduction
`ℤ_p[Γ/P](1) → ℤ/p^m[Γ/P](1)` over `Π_v`: `(h, z) ↦ h • s(h⁻¹ • z)` for the set-theoretic
section `s = localLevelLift`. -/
def localLevelSection [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ) (hχ : Continuous χ)
    (hP : IsOpen (P : Set (Gamma ρ))) (hιv : Continuous ιv) :
    C(OuterPullback (ρ.comp ιv) ×
        (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).V,
      (TopRep.restrictScalarsInt.obj
        (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))).V) where
  toFun q := (TopRep.restrictScalarsInt.obj
      (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))).ρ q.1
    (localLevelLift ιv p s χ P m
      ((TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).ρ q.1⁻¹ q.2))
  continuous_toFun := by
    have := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
    have : DiscreteTopology (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).V :=
      inferInstanceAs (DiscreteTopology (LocalLevelMod ιv p s χ P m))
    refine continuous_prod_of_discrete_right.2 fun z ↦ ?_
    have h1' : Continuous fun h : OuterPullback (ρ.comp ιv) ↦
        h⁻¹ • @id (LocalLevelMod ιv p s χ P m) z :=
      continuous_inv.smul continuous_const
    have h1 : Continuous fun h : OuterPullback (ρ.comp ιv) ↦
        (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).ρ h⁻¹ z :=
      h1'
    have h2 : Continuous fun q : OuterPullback (ρ.comp ιv) ×
        (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).V ↦
        (TopRep.restrictScalarsInt.obj
          (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))).ρ q.1
          (localLevelLift ιv p s χ P m q.2) :=
      continuous_prod_of_discrete_right.2 fun z' ↦
        continuous_res_twistPermRep_ρ ιv p s χ P hρ hχ hP hιv (localLevelLift ιv p s χ P m z')
    exact h2.comp (continuous_id.prodMk h1)

/-- For each `h`, `localLevelSection (h, ·)` is a section of the reduction `localLevelReduce`. -/
theorem localLevelReduce_localLevelSection [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ)
    (hχ : Continuous χ) (hP : IsOpen (P : Set (Gamma ρ))) (hιv : Continuous ιv)
    (h : OuterPullback (ρ.comp ιv))
    (z : (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).V) :
    (localLevelReduce ιv p s χ P m).hom (localLevelSection ιv p s χ P m hρ hχ hP hιv (h, z)) =
      z := by
  change (localLevelReduce ιv p s χ P m).hom
    ((TopRep.restrictScalarsInt.obj (TopRep.res (OuterPullback.comap ρ ιv)
      (twistPermRep p s χ P))).ρ h (localLevelLift ιv p s χ P m
        ((TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).ρ h⁻¹ z))) = z
  rw [TopRep.hom_comm_apply, localLevelReduce_localLevelLift, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel, map_one, one_apply_eq_self]

/-- The family of sections `σ = localLevelSection` is equivariant:
`k • σ (h, z) = σ (k h, k • z)`. -/
theorem localLevelSection_equivariant [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ)
    (hχ : Continuous χ) (hP : IsOpen (P : Set (Gamma ρ))) (hιv : Continuous ιv)
    (k h : OuterPullback (ρ.comp ιv))
    (z : (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).V) :
    (TopRep.restrictScalarsInt.obj (TopRep.res (OuterPullback.comap ρ ιv)
      (twistPermRep p s χ P))).ρ k (localLevelSection ιv p s χ P m hρ hχ hP hιv (h, z)) =
      localLevelSection ιv p s χ P m hρ hχ hP hιv
        (k * h, (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).ρ k z) := by
  change (TopRep.restrictScalarsInt.obj (TopRep.res (OuterPullback.comap ρ ιv)
      (twistPermRep p s χ P))).ρ k ((TopRep.restrictScalarsInt.obj
        (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))).ρ h
          (localLevelLift ιv p s χ P m
            ((TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).ρ h⁻¹ z))) =
    (TopRep.restrictScalarsInt.obj (TopRep.res (OuterPullback.comap ρ ιv)
      (twistPermRep p s χ P))).ρ (k * h) (localLevelLift ιv p s χ P m
        ((TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).ρ (k * h)⁻¹
          ((TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).ρ k z)))
  rw [← mul_apply_eq_comp ((TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)).ρ _),
    ← map_mul, mul_inv_rev, inv_mul_cancel_right, map_mul, mul_apply_eq_comp]

/-- **Classes killed by reduction modulo `p^m` are divisible by `p^m`** (draft §5,
splitglobal.tex l.338–346). Let `Π_v = OuterPullback (ρ.comp ιv)` be locally compact. A class of
`Hⁿ(Π_v, ℤ_p[Γ/P](1))` whose reduction to `ℤ/p^m[Γ/P](1)` vanishes is `p^m` times a class: the
sequence `0 → ℤ_p[Γ/P](1) → ℤ_p[Γ/P](1) → ℤ/p^m[Γ/P](1) → 0` (multiplication by `p^m`, then
reduction) has an equivariant continuous family of sections (`localLevelSection`), so it is
exact on continuous cochains (`Standard.PadicCochains.exists_smul_eq_of_map_eq_zero`). -/
theorem exists_eq_pow_smul_of_localReduceH_eq_zero [Finite (Gamma ρ ⧸ P)]
    [LocallyCompactSpace (OuterPullback (ρ.comp ιv))] (hρ : Continuous ρ) (hχ : Continuous χ)
    (hP : IsOpen (P : Set (Gamma ρ))) (hιv : Continuous ιv) (n : ℕ)
    (c : continuousCohomology n
      (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)))
    (hc : localReduceH ιv p s χ P m n c = 0) :
    ∃ W, c = (p : ℤ_[p]) ^ m • W := by
  obtain ⟨y, hy⟩ := Standard.PadicCochains.exists_smul_eq_of_map_eq_zero
    (localMulPow ιv p s χ P m) ((p ^ m : ℕ) : ℤ) (localLevelReduce ιv p s χ P m) (fun _ ↦ rfl)
    (isEmbedding_localMulPow ιv p s χ P m) (exact_localMulPow_localLevelReduce ιv p s χ P m)
    (localLevelSection ιv p s χ P m hρ hχ hP hιv)
    (localLevelReduce_localLevelSection ιv p s χ P m hρ hχ hP hιv)
    (localLevelSection_equivariant ιv p s χ P m hρ hχ hP hιv) n
    ((ContCohomology.restrictScalarsIntEquiv _ n).symm c) hc
  refine ⟨ContCohomology.restrictScalarsIntEquiv _ n y, ?_⟩
  rw [← Nat.cast_pow, ← Int.cast_natCast, Int.cast_smul_eq_zsmul ℤ_[p], ← map_zsmul, hy,
    AddEquiv.apply_symm_apply]

end Divisible

section InflationPair

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  {N : Subgroup G} [N.Normal]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {B : Type} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction E B]

/-- **Inflation through an intermediate quotient.** Let `κ : G → E` be onto and `ψ : E → G ⧸ N`
with `ψ ∘ κ` the projection, and let `v : B → M` be `κ`-equivariant and a bijection onto `M^N`.
Then every class inflated from `Hⁿ(G ⧸ N, M^N)` is the image of a class of `Hⁿ(E, B)` under the
map along `κ` and `v`: the class itself, transported along `ψ` and `v⁻¹ : M^N ≅ B`. -/
theorem exists_map_ofDiscreteModulePair_eq_inflation (κ : G →ₜ* E) (hκ : Function.Surjective κ)
    (ψ : E →ₜ* G ⧸ N) (hψ : ∀ x, ψ (κ x) = x) (v : B →+ M)
    (hv : ∀ x b, v (κ x • b) = x • v b) (hvN : ∀ b, v b ∈ FixedPoints.addSubgroup N M)
    (hbij : Function.Bijective (v.codRestrict _ hvN)) (n : ℕ)
    (z₀ : continuousCohomology n (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N M))) :
    ∃ z₁, ContinuousCohomology.map κ (ofDiscreteModulePair (κ : G →* E) v.toIntLinearMap hv) n z₁ =
      inflation G M N n z₀ := by
  let e : B ≃ₗ[ℤ] FixedPoints.addSubgroup N M := (AddEquiv.ofBijective _ hbij).toIntLinearEquiv
  have he (g : E) (a : FixedPoints.addSubgroup N M) :
      e.symm ((ψ : E →* G ⧸ N) g • a) = g • e.symm a := by
    obtain ⟨x, rfl⟩ := hκ g
    refine e.injective ((e.apply_symm_apply _).trans (Subtype.ext ?_))
    change ((ψ (κ x) • a : FixedPoints.addSubgroup N M) : M) = v (κ x • e.symm a)
    rw [hψ x, hv, coe_quotient_smul_fixedPoints_addSubgroup, coe_smul_fixedPoints_addSubgroup]
    exact congrArg (x • ·) (congrArg Subtype.val (e.apply_symm_apply a)).symm
  have hφ : ψ.comp κ = (ContinuousMonoidHom.id _).comp (ContinuousMonoidHom.quotientMk N) :=
    ContinuousMonoidHom.ext fun x ↦ hψ x
  have hincl (h : G) (a : FixedPoints.addSubgroup N M) :
      (FixedPoints.addSubgroup N M).subtype.toIntLinearMap (((ψ.comp κ : G →ₜ* G ⧸ N) :
        G →* G ⧸ N) h • a) = h • (FixedPoints.addSubgroup N M).subtype.toIntLinearMap a := by
    rw [hφ]
    rfl
  have hcomp : (TopRep.resFunctor (κ : G →* E)).map
      (ofDiscreteModulePair (ψ : E →* G ⧸ N) e.symm.toLinearMap he) ≫
        ofDiscreteModulePair (κ : G →* E) v.toIntLinearMap hv =
      ofDiscreteModulePair ((ψ.comp κ : G →ₜ* G ⧸ N) : G →* G ⧸ N)
        (FixedPoints.addSubgroup N M).subtype.toIntLinearMap hincl :=
    (ofDiscreteModulePair_eq_of_hom_apply _ _ hincl _ fun a ↦
      congrArg Subtype.val (e.apply_symm_apply a)).symm
  have key : ContinuousCohomology.map ψ
      (ofDiscreteModulePair (ψ : E →* G ⧸ N) e.symm.toLinearMap he) n ≫
        ContinuousCohomology.map κ (ofDiscreteModulePair (κ : G →* E) v.toIntLinearMap hv) n =
      inflation G M N n :=
    (_root_.ContinuousCohomology.map_comp ψ κ _ _ n).symm.trans
      ((ContinuousCohomology.map_congr hφ ((heq_of_eq hcomp).trans
        (ofDiscreteModulePair_heq_of_hom_apply (congrArg ContinuousMonoidHom.toMonoidHom hφ) _
          hincl _ fun a ↦ ofDiscreteModuleQuotient_apply _ _ N a)) n).trans
        (_root_.ContinuousCohomology.map_comp (ContinuousMonoidHom.id _)
          (ContinuousMonoidHom.quotientMk N) _ _ n))
  exact ⟨ContinuousCohomology.map ψ
    (ofDiscreteModulePair (ψ : E →* G ⧸ N) e.symm.toLinearMap he) n z₀,
    congrArg (fun Φ ↦ Φ z₀) key⟩

end InflationPair

end SectionConjecture
