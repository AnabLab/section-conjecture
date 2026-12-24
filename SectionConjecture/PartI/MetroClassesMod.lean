import SectionConjecture.PartI.MetroClasses
import SectionConjecture.PartI.GammaTopology
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The classes `c_n` at finite level

The Hochschild–Serre edge map (#698, #760) is built for discrete coefficients. The draft passes
to the compact coefficients `ℤ_p[T_n](1)` from the finite levels `ℤ/p^m[T_n](1)`, "all the
systems of finite coefficients in the computations have finite cohomology at each level, hence
zero derived inverse-limit term" (draft §5, splitglobal.tex l.124–126). This file sets up the
finite levels for step G3 (#704).

Everything is stated for the permutation module of `Γ/H`, for any subgroup `H ≤ Γ` (open and of
finite index where needed). The global classes use `H = gammaLevel ρ q`, with `Γ/H = T/q`
(`levelRep p s χ q` is `twistPermRep p s χ (gammaLevel ρ q)` by definition). The local classes
use the quotients `T_{b,n} = T/(p^b L + p^n T)` of splitlocal.tex l.51–56 (splitglobal.tex
l.174–183).

* `twistPermRep p s χ H`: `ℤ_p[Γ/H](1)` as a representation of `Π`, and `twistPermPush` the
  pushforward along `Γ/H → Γ/H'` for `H ≤ H'`.
* `LevelMod p s χ H m`: functions `Γ/H → ℤ/p^m` with the twisted affine action of `Π`, a
  discrete `Π`-module, and `levelModRep` the corresponding object of `TopRep ℤ Π`.
* `levelReduce`: reduction `ℤ_p[Γ/H](1) → ℤ/p^m[Γ/H](1)`, a morphism of `TopRep ℤ Π` out of
  the underlying additive representation of `twistPermRep`.
* `reduceH`: the induced map `Hⁿ(Π, ℤ_p[Γ/H](1)) → Hⁿ(Π, ℤ/p^m[Γ/H](1))`, and
  `map_incl_reduceH_eq_zero`: reduction preserves geometric degree zero (l.156–160).
* `levelModCast`, `levelModPush`: the transitions in `m` and in `H`, compatible with reduction.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti

open scoped Semidirect

section RestrictScalars

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Forgetting scalars commutes with restriction: the identity `rsi (res φ X) → res φ (rsi X)`,
inverse to TauCeti's `resRestrictScalarsIntMap φ (𝟙 _)`. -/
def restrictScalarsIntResInv (φ : H →* G) (X : TopRep.{0} k G) :
    TopRep.restrictScalarsInt.obj (TopRep.res φ X) ⟶
      TopRep.res φ (TopRep.restrictScalarsInt.obj X) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.id ℤ X.V
      isIntertwining' := fun _ ↦ rfl }

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem resRestrictScalarsIntMap_id_comp_inv (φ : H →* G) (X : TopRep.{0} k G) :
    TopRep.resRestrictScalarsIntMap φ (𝟙 (TopRep.res φ X)) ≫ restrictScalarsIntResInv φ X =
      𝟙 _ :=
  rfl

/-- If the restriction of `c ∈ Hⁿ(G, X)` to `H` vanishes, so does that of its image in the
cohomology of the underlying additive representation. -/
theorem map_restrictScalarsIntEquiv_symm_eq_zero (φ : H →ₜ* G) (X : TopRep.{0} k G) (n : ℕ)
    (c : continuousCohomology n X)
    (hc : ContinuousCohomology.map φ (𝟙 (TopRep.res (φ : H →* G) X)) n c = 0) :
    ContinuousCohomology.map φ (𝟙 _) n ((ContCohomology.restrictScalarsIntEquiv X n).symm c) =
      0 := by
  set a := (ContCohomology.restrictScalarsIntEquiv X n).symm c
  have h1 : ContinuousCohomology.map φ
      (TopRep.resRestrictScalarsIntMap (φ : H →* G) (𝟙 (TopRep.res (φ : H →* G) X))) n a = 0 := by
    apply (ContCohomology.restrictScalarsIntEquiv (TopRep.res (φ : H →* G) X) n).injective
    rw [map_zero, ContCohomology.restrictScalarsIntEquiv_apply]
    have h := congrArg (fun f ↦ f a) (ContCohomology.map_comp_restrictScalarsIntIso_hom_of_hom φ
      (𝟙 (TopRep.res (φ : H →* G) X)) n)
    simp only [CategoryTheory.comp_apply] at h
    rw [h]
    change (ContinuousCohomology.map φ (𝟙 _) n) ((ContCohomology.restrictScalarsIntEquiv X n) a) = 0
    rw [AddEquiv.apply_symm_apply]
    exact hc
  exact h1

/-- If the restriction of `c` along `φ` vanishes, so does its restriction along any `θ` that
factors through `φ`. -/
theorem map_id_eq_zero_of_eq_comp {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] (φ : H →ₜ* G) (ψ : K →ₜ* H) (θ : K →ₜ* G) (hθ : θ = φ.comp ψ)
    (X : TopRep.{0} k G) (n : ℕ) (c : continuousCohomology n X)
    (hc : ContinuousCohomology.map φ (𝟙 (TopRep.res (φ : H →* G) X)) n c = 0) :
    ContinuousCohomology.map θ (𝟙 (TopRep.res (θ : K →* G) X)) n c = 0 := by
  subst hθ
  have h := congrArg (fun f ↦ f c)
    (ContinuousCohomology.map_comp φ ψ (𝟙 (TopRep.res (φ : H →* G) X)) (𝟙 _) n)
  simp only [CategoryTheory.comp_apply] at h
  rw [hc, map_zero] at h
  exact h

/-- The identification of the cohomology of the underlying additive representation is natural
in the coefficients. -/
theorem map_restrictScalarsInt_map_symm {X Y : TopRep.{0} k G} (f : X ⟶ Y) (n : ℕ)
    (c : continuousCohomology n X) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) (TopRep.restrictScalarsInt.map f) n
        ((ContCohomology.restrictScalarsIntEquiv X n).symm c) =
      (ContCohomology.restrictScalarsIntEquiv Y n).symm
        (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n c) := by
  apply (ContCohomology.restrictScalarsIntEquiv Y n).injective
  rw [AddEquiv.apply_symm_apply, ContCohomology.restrictScalarsIntEquiv_apply]
  have h := congrArg (fun F ↦ F ((ContCohomology.restrictScalarsIntEquiv X n).symm c))
    (ContCohomology.coeffMap_comp_restrictScalarsIntIso_hom (f := f) (n := n))
  simp only [CategoryTheory.comp_apply] at h
  refine h.trans ?_
  change (TauCeti.ContinuousCohomology.coeffMap f n)
    ((ContCohomology.restrictScalarsIntEquiv X n)
      ((ContCohomology.restrictScalarsIntEquiv X n).symm c)) = _
  rw [AddEquiv.apply_symm_apply]
  rfl

end RestrictScalars

section PermRep

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **The permutation module `ℤ_p[Γ/H](1)`** as a representation of `Π`: functions on `Γ/H`,
with `Π` acting through `Γ` by the affine action, twisted by `χ`. For `H = gammaLevel ρ q` this
is `levelRep p s χ q`, the module `ℤ_p[T/q](1)` of splitglobal.tex l.132–134; for the local
quotients `T_{b,n}` it is the module `ℤ_p[T_{b,n}]` of l.174–176. -/
abbrev twistPermRep (H : Subgroup (Gamma ρ)) : TopRep ℤ_[p] (OuterPullback ρ) :=
  twistRep (χ.comp (OuterPullback.proj ρ)) (TopRep.res s.toGammaHom (gammaPermRep ρ p H))

omit [IsTopologicalGroup G] in
theorem levelRep_eq_twistPermRep (q : ℕ) :
    levelRep p s χ q = twistPermRep p s χ (gammaLevel ρ q) :=
  rfl

/-- **Pushforward** `ℤ_p[Γ/H](1) → ℤ_p[Γ/H'](1)` for `H ≤ H'`: the sum over the fibres of
`Γ/H → Γ/H'` (splitglobal.tex l.157–159 and l.169–171). -/
def twistPermPush {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)] :
    twistPermRep p s χ H ⟶ twistPermRep p s χ H' :=
  twistMap _ ((TopRep.resFunctor s.toGammaHom).map (gammaPush p h))

omit [IsTopologicalGroup G] in
theorem levelPush_eq_twistPermPush {q q' : ℕ} (h : q ∣ q') [Finite (Gamma ρ ⧸ gammaLevel ρ q')] :
    levelPush p s χ h = twistPermPush p s χ (gammaLevel_le_of_dvd h) :=
  rfl

end PermRep

section LevelMod

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime]

/-- **The finite level `ℤ/p^m[Γ/H](1)`** (draft §5, splitglobal.tex l.124–134 and
l.174–183): functions `Γ/H → ℤ/p^m`. For `H = gammaLevel ρ q` this is `ℤ/p^m[T/q](1)`. The
splitting `s` and the twist `χ` enter through the action of `Π`
(`LevelMod.instDistribMulAction`). The topology is discrete. -/
@[nolint unusedArguments]
def LevelMod (_s : AbelianSplitting ρ) (_χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ)) (m : ℕ) : Type :=
  Gamma ρ ⧸ H → ZMod (p ^ m)

variable (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ)) (m : ℕ)

namespace LevelMod

instance : AddCommGroup (LevelMod p s χ H m) :=
  inferInstanceAs (AddCommGroup (Gamma ρ ⧸ H → ZMod (p ^ m)))

instance : TopologicalSpace (LevelMod p s χ H m) := ⊥

instance : DiscreteTopology (LevelMod p s χ H m) := ⟨rfl⟩

/-- A function `Γ/H → ℤ/p^m` as an element of `LevelMod`. -/
def mk (φ : Gamma ρ ⧸ H → ZMod (p ^ m)) : LevelMod p s χ H m := φ

/-- The function underlying an element of `LevelMod`. -/
def toFun (φ : LevelMod p s χ H m) : Gamma ρ ⧸ H → ZMod (p ^ m) := φ

end LevelMod

/-- The action of `x ∈ Π` on `ℤ/p^m[Γ/H](1)`: `φ ↦ (y ↦ χ(x) φ(x⁻¹ y))`. -/
def levelModAction : OuterPullback ρ →* AddMonoid.End (LevelMod p s χ H m) where
  toFun x :=
    { toFun := fun φ ↦ LevelMod.mk p s χ H m fun y ↦
        PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
          LevelMod.toFun p s χ H m φ ((AbelianSplitting.toGammaHom ρ s x)⁻¹ • y)
      map_zero' := by
        funext y
        exact mul_zero _
      map_add' := fun φ ψ ↦ by
        funext y
        exact mul_add _ _ _ }
  map_one' := by
    refine AddMonoidHom.ext fun φ ↦ funext fun y ↦ ?_
    change PadicInt.toZModPow m ((χ (OuterPullback.proj ρ 1) : ℤ_[p]ˣ) : ℤ_[p]) *
      φ ((AbelianSplitting.toGammaHom ρ s 1)⁻¹ • y) = φ y
    simp
  map_mul' x x' := by
    refine AddMonoidHom.ext fun φ ↦ funext fun y ↦ ?_
    change PadicInt.toZModPow m ((χ (OuterPullback.proj ρ (x * x')) : ℤ_[p]ˣ) : ℤ_[p]) *
        φ ((AbelianSplitting.toGammaHom ρ s (x * x'))⁻¹ • y) =
      PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
        (PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x') : ℤ_[p]ˣ) : ℤ_[p]) *
          φ ((AbelianSplitting.toGammaHom ρ s x')⁻¹ • (AbelianSplitting.toGammaHom ρ s x)⁻¹ • y))
    simp [mul_smul, mul_assoc]

instance LevelMod.instDistribMulAction : DistribMulAction (OuterPullback ρ) (LevelMod p s χ H m) :=
  DistribMulAction.compHom _ (levelModAction p s χ H m)

omit [IsTopologicalGroup G] in
theorem LevelMod.smul_apply (x : OuterPullback ρ) (φ : LevelMod p s χ H m)
    (y : Gamma ρ ⧸ H) :
    LevelMod.toFun p s χ H m (x • φ) y =
      PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
        LevelMod.toFun p s χ H m φ ((AbelianSplitting.toGammaHom ρ s x)⁻¹ • y) :=
  rfl

/-- **`ℤ/p^m[Γ/H](1)` is a smooth `Π`-module**: its stabilisers are open, for a continuous outer
action and twist and an open subgroup `H` of finite index. An element acts trivially once it lies
in the normal core of the preimage of `H` in `Π` and its twist is `1` modulo `p^m`. -/
theorem LevelMod.continuousSMul (hρ : Continuous ρ) (hχ : Continuous χ)
    (hH : IsOpen (H : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ H)] :
    ContinuousSMul (OuterPullback ρ) (LevelMod p s χ H m) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro φ
  set L := (H).comap (AbelianSplitting.toGammaHom ρ s)
  have hcont : Continuous (AbelianSplitting.toGammaHom ρ s) :=
    AbelianSplitting.continuous_toGammaHom ρ s hρ
  have hLopen : IsOpen (L : Set (OuterPullback ρ)) := hH.preimage hcont
  have : (H).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : L.FiniteIndex := ⟨by
    rw [Subgroup.index_comap_of_surjective _ (AbelianSplitting.toGammaHom_surjective ρ s)]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hcore : IsOpen (L.normalCore : Set (OuterPullback ρ)) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (L.normalCore_isClosed (L.isClosed_of_isOpen hLopen))
  have htw : Continuous fun x : OuterPullback ρ ↦
      PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) :=
    (PadicInt.continuous_toZModPow m).comp
      (Units.continuous_val.comp (hχ.comp (OuterPullback.continuous_proj ρ)))
  set S := {x : OuterPullback ρ |
      PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) = 1} ∩
    (L.normalCore : Set (OuterPullback ρ))
  have hS : IsOpen S := ((isOpen_discrete {1}).preimage htw).inter hcore
  have h1 : (1 : OuterPullback ρ) ∈ S := ⟨by simp, L.normalCore.one_mem⟩
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hS.mem_nhds h1) ?_)
  rintro x ⟨hx1, hx2⟩
  refine MulAction.mem_stabilizer_iff.mpr (funext fun y ↦ ?_)
  change PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
    LevelMod.toFun p s χ H m φ ((AbelianSplitting.toGammaHom ρ s x)⁻¹ • y) =
      LevelMod.toFun p s χ H m φ y
  rw [show PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) = 1 from hx1,
    one_mul]
  congr 1
  induction y using QuotientGroup.induction_on with
  | H γ =>
    obtain ⟨z, rfl⟩ := AbelianSplitting.toGammaHom_surjective ρ s γ
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    have h := L.normalCore_le (L.normalCore_normal.conj_mem' x hx2 z)
    have h' : AbelianSplitting.toGammaHom ρ s (z⁻¹ * x * z) ∈ H := h
    convert h' using 1
    simp [map_mul, map_inv, mul_assoc]

/-- **`ℤ/p^m[Γ/H](1)` as a discrete representation of `Π`**, in the form the Hochschild–Serre
edge map of #760 takes. -/
abbrev levelModRep : TopRep ℤ (OuterPullback ρ) :=
  ofDiscreteModule ℤ (OuterPullback ρ) (LevelMod p s χ H m)

end LevelMod

section Reduce

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ)) (m : ℕ)
  [Finite (Gamma ρ ⧸ H)]

omit [IsTopologicalGroup G] in
theorem continuous_levelReduce :
    Continuous fun φ : Gamma ρ ⧸ H → ℤ_[p] ↦
      LevelMod.mk p s χ H m fun y ↦ PadicInt.toZModPow m (φ y) := by
  refine continuous_discrete_rng.mpr fun ψ ↦ ?_
  have : (fun φ : Gamma ρ ⧸ H → ℤ_[p] ↦
      LevelMod.mk p s χ H m fun y ↦ PadicInt.toZModPow m (φ y)) ⁻¹' {ψ} =
      ⋂ y, (fun φ : Gamma ρ ⧸ H → ℤ_[p] ↦ PadicInt.toZModPow m (φ y)) ⁻¹'
        {LevelMod.toFun p s χ H m ψ y} := by
    ext φ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact funext_iff
  rw [this]
  exact isOpen_iInter_of_finite fun y ↦ (isOpen_discrete _).preimage
    ((PadicInt.continuous_toZModPow m).comp (continuous_apply y))

/-- **Reduction** `ℤ_p[Γ/H](1) → ℤ/p^m[Γ/H](1)`, as a morphism of `TopRep ℤ Π` out of the
underlying additive representation of `twistPermRep` (draft §5, splitglobal.tex l.124–126). -/
def levelReduce :
    TopRep.restrictScalarsInt.obj (twistPermRep p s χ H) ⟶ levelModRep p s χ H m :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toFun := fun φ ↦ LevelMod.mk p s χ H m fun y ↦ PadicInt.toZModPow m (φ y)
          map_add' := fun φ ψ ↦ funext fun y ↦ map_add _ _ _
          map_smul' := fun n φ ↦ funext fun y ↦ by
            change PadicInt.toZModPow m (n • φ y) = n • PadicInt.toZModPow m (φ y)
            exact map_zsmul _ _ _
          cont := continuous_levelReduce p s χ H m }
      isIntertwining' := fun x ↦ by
        refine ContinuousLinearMap.ext fun φ ↦ funext fun y ↦ ?_
        change PadicInt.toZModPow m (((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
            φ ((AbelianSplitting.toGammaHom ρ s x)⁻¹ • y)) =
          PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
            PadicInt.toZModPow m (φ ((AbelianSplitting.toGammaHom ρ s x)⁻¹ • y))
        exact map_mul _ _ _ }

/-- **Reduction on cohomology** `Hⁿ(Π, ℤ_p[Γ/H](1)) → Hⁿ(Π, ℤ/p^m[Γ/H](1))`. -/
def reduceH (n : ℕ) (c : continuousCohomology n (twistPermRep p s χ H)) :
    continuousCohomology n (levelModRep p s χ H m) :=
  ContinuousCohomology.map (ContinuousMonoidHom.id _) (levelReduce p s χ H m) n
    ((ContCohomology.restrictScalarsIntEquiv (twistPermRep p s χ H) n).symm c)

/-- **Reduction preserves geometric degree zero** (draft §5, splitglobal.tex l.124–126 and
l.156–160): if `c ∈ Hⁿ(Π, ℤ_p[Γ/H](1))` restricts to zero on `Δ`, so does its reduction to
`ℤ/p^m[Γ/H](1)`. -/
theorem map_incl_reduceH_eq_zero (n : ℕ) (c : continuousCohomology n (twistPermRep p s χ H))
    (hc : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) n c = 0) :
    ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) n (reduceH p s χ H m n c) = 0 := by
  have h := congrArg
    (fun f ↦ f ((ContCohomology.restrictScalarsIntEquiv (twistPermRep p s χ H) n).symm c))
    (ContinuousCohomology.map_comp_res (OuterPullback.inclHom ρ) (levelReduce p s χ H m) n)
  simp only [CategoryTheory.comp_apply] at h
  rw [reduceH, h, map_restrictScalarsIntEquiv_symm_eq_zero _ _ n c hc, map_zero]

end Reduce

section Cast

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (H : Subgroup (Gamma ρ)) {m m' : ℕ}
  (h : m ≤ m')

/-- **Reduction between finite levels** `ℤ/p^{m'}[Γ/H](1) → ℤ/p^m[Γ/H](1)` for `m ≤ m'`. -/
def levelModCast : levelModRep p s χ H m' ⟶ levelModRep p s χ H m :=
  ofDiscreteModuleMap
    { toFun := fun φ ↦ LevelMod.mk p s χ H m fun y ↦
        ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (LevelMod.toFun p s χ H m' φ y)
      map_add' := fun φ ψ ↦ funext fun y ↦ map_add _ _ _
      map_smul' := fun n φ ↦ funext fun y ↦ map_zsmul (ZMod.castHom _ _) n _ }
    fun x φ ↦ funext fun y ↦ by
      change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
          (PadicInt.toZModPow m' ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
            LevelMod.toFun p s χ H m' φ ((AbelianSplitting.toGammaHom ρ s x)⁻¹ • y)) =
        PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
          ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
            (LevelMod.toFun p s χ H m' φ ((AbelianSplitting.toGammaHom ρ s x)⁻¹ • y))
      rw [map_mul, ZMod.castHom_apply, PadicInt.cast_toZModPow m m' h]

variable [Finite (Gamma ρ ⧸ H)]

omit [IsTopologicalGroup G] in
theorem levelReduce_comp_levelModCast :
    levelReduce p s χ H m' ≫ levelModCast p s χ H h = levelReduce p s χ H m :=
  TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun φ ↦ funext fun y ↦
    PadicInt.cast_toZModPow m m' h (φ y)))

/-- Reduction on cohomology is compatible with the transitions between finite levels. -/
theorem levelModCast_reduceH (n : ℕ) (c : continuousCohomology n (twistPermRep p s χ H)) :
    ContinuousCohomology.map (ContinuousMonoidHom.id _) (levelModCast p s χ H h) n
      (reduceH p s χ H m' n c) = reduceH p s χ H m n c := by
  rw [reduceH, reduceH, ← CategoryTheory.comp_apply, ← ContinuousCohomology.map_id_comp]
  erw [levelReduce_comp_levelModCast]

end Cast

section GeomKernel

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ρ : G →* ContinuousOut D)
  [T2Space (OuterPullback ρ)]

/-- **The geometric subgroup** `incl(Δ) = ker(Π → G)` of `Π` (`OuterPullback.ker_proj`), as a
subgroup, in the form the Hochschild–Serre maps of #760 take. -/
abbrev geomKernel : Subgroup (OuterPullback ρ) := (OuterPullback.incl ρ).range

/-- The inverse `incl(Δ) → Δ` of `incl` for a centre-free `Δ`, a continuous homomorphism: a
continuous bijection from a compact space to a Hausdorff space is a homeomorphism. -/
def inclRangeInv (hc : Subgroup.center D = ⊥) : geomKernel ρ →ₜ* D where
  toMonoidHom := (MonoidHom.ofInjective (OuterPullback.incl_injective ρ hc)).symm.toMonoidHom
  continuous_toFun := (Continuous.homeoOfEquivCompactToT2
    (f := (MonoidHom.ofInjective (OuterPullback.incl_injective ρ hc)).toEquiv)
    ((OuterPullback.continuous_incl ρ).subtype_mk _)).symm.continuous

omit [IsTopologicalGroup G] in
theorem subgroupSubtype_geomKernel (hc : Subgroup.center D = ⊥) :
    ContinuousMonoidHom.subgroupSubtype (geomKernel ρ) =
      (OuterPullback.inclHom ρ).comp (inclRangeInv ρ hc) := by
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  exact (MonoidHom.apply_ofInjective_symm (OuterPullback.incl_injective ρ hc) x).symm

/-- **Geometric degree zero on `incl(Δ)`**: for a centre-free compact `Δ`, a class whose
restriction to `Δ` vanishes lies in the kernel of the restriction to `geomKernel ρ`, the
`H²(G, M)₁` of #760. -/
theorem res_geomKernel_eq_zero (hc : Subgroup.center D = ⊥) {k : Type} [CommRing k]
    [TopologicalSpace k] (X : TopRep.{0} k (OuterPullback ρ)) (n : ℕ)
    (c : continuousCohomology n X)
    (h : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) n c = 0) :
    TauCeti.ContinuousCohomology.res (geomKernel ρ) X n c = 0 :=
  map_id_eq_zero_of_eq_comp _ _ _ (subgroupSubtype_geomKernel ρ hc) X n c h

omit [CompactSpace D] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
theorem geomKernel_eq_ker : geomKernel ρ = (OuterPullback.proj ρ).ker :=
  (OuterPullback.ker_proj ρ).symm

omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
instance geomKernel_normal : (geomKernel ρ).Normal := by
  rw [geomKernel_eq_ker]
  infer_instance

/-- **`Π / incl(Δ) ≅ G`** (`OuterPullback.ker_proj`, `OuterPullback.proj_surjective`). -/
def quotientGeomKernelEquiv : OuterPullback ρ ⧸ geomKernel ρ ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq (geomKernel_eq_ker ρ)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (OuterPullback.proj_surjective ρ))

omit [CompactSpace D] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
@[simp]
theorem quotientGeomKernelEquiv_mk (x : OuterPullback ρ) :
    quotientGeomKernelEquiv ρ (x : OuterPullback ρ ⧸ geomKernel ρ) = OuterPullback.proj ρ x :=
  rfl

omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
theorem continuous_quotientGeomKernelEquiv :
    Continuous (quotientGeomKernelEquiv ρ) :=
  (QuotientGroup.isQuotientMap_mk (geomKernel ρ)).continuous_iff.mpr
    (OuterPullback.continuous_proj ρ)

/-- The inverse `G → Π / incl(Δ)` of `quotientGeomKernelEquiv`, a continuous homomorphism when
`Π` is compact and `G` is Hausdorff. Cohomology of `Π / incl(Δ)` (the target of the edge map of
#760) moves to `G = G_{K,S}` along it. -/
def toQuotientGeomKernel [CompactSpace (OuterPullback ρ)] [T2Space G] :
    G →ₜ* OuterPullback ρ ⧸ geomKernel ρ where
  toMonoidHom := (quotientGeomKernelEquiv ρ).symm.toMonoidHom
  continuous_toFun := (Continuous.homeoOfEquivCompactToT2
    (f := (quotientGeomKernelEquiv ρ).toEquiv)
    (continuous_quotientGeomKernelEquiv ρ)).symm.continuous

end GeomKernel

section Push

/-- The map `Γ/H → Γ/H'` for `H ≤ H'` is `Γ`-equivariant. -/
theorem quotientMapOfLE_smul {Γ : Type*} [Group Γ] {H H' : Subgroup Γ} (h : H ≤ H') (g : Γ)
    (x : Γ ⧸ H) : Subgroup.quotientMapOfLE h (g • x) = g • Subgroup.quotientMapOfLE h x := by
  induction x using QuotientGroup.induction_on with
  | H x => rfl

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)
  {H H' : Subgroup (Gamma ρ)}
  (h : H ≤ H') [Finite (Gamma ρ ⧸ H)]

open scoped Classical in
/-- The sum over the fibres of `Γ/H → Γ/H'`, on `ℤ/p^m`-valued functions. -/
def fiberSum : (Gamma ρ ⧸ H → ZMod (p ^ m)) →+
    (Gamma ρ ⧸ H' → ZMod (p ^ m)) :=
  letI := Fintype.ofFinite (Gamma ρ ⧸ H)
  { toFun := fun φ y ↦
      ∑ x, if Subgroup.quotientMapOfLE h x = y then φ x else 0
    map_zero' := by
      funext y
      simp
    map_add' := fun φ ψ ↦ by
      funext y
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp }

open scoped Classical in
omit [TopologicalSpace G] [IsTopologicalGroup G] [Fact p.Prime] in
theorem fiberSum_apply (φ : Gamma ρ ⧸ H → ZMod (p ^ m))
    (y : Gamma ρ ⧸ H') :
    letI := Fintype.ofFinite (Gamma ρ ⧸ H)
    fiberSum p m h φ y =
      ∑ x, if Subgroup.quotientMapOfLE h x = y then φ x else 0 :=
  rfl

/-- `fiberSum` as a `ℤ`-linear map of `LevelMod`. -/
def levelModPushLin : LevelMod p s χ H m →ₗ[ℤ] LevelMod p s χ H' m :=
  (fiberSum p m h).toIntLinearMap

omit [IsTopologicalGroup G] in
theorem toFun_levelModPushLin (ψ : LevelMod p s χ H m) :
    LevelMod.toFun p s χ H' m (levelModPushLin p s χ m h ψ) =
      fiberSum p m h (LevelMod.toFun p s χ H m ψ) :=
  rfl

omit [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ H)] in
theorem toFun_smul (g : OuterPullback ρ) (φ : LevelMod p s χ H m) :
    LevelMod.toFun p s χ H m (g • φ) = fun x ↦
      PadicInt.toZModPow m ((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) *
        LevelMod.toFun p s χ H m φ ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x) :=
  rfl

/-- **Pushforward at finite level** `ℤ/p^m[Γ/H](1) → ℤ/p^m[Γ/H'](1)` for `H ≤ H'`: the sum over
the fibres of `Γ/H → Γ/H'` (draft §5, splitglobal.tex l.169–171). For `H = gammaLevel ρ q'` and
`H' = gammaLevel ρ q` with `q ∣ q'` this is the pushforward `T/q' → T/q`. -/
def levelModPush : levelModRep p s χ H m ⟶ levelModRep p s χ H' m :=
  ofDiscreteModuleMap (levelModPushLin p s χ m h)
    fun g φ ↦ funext fun y ↦ by
      classical
      let := Fintype.ofFinite (Gamma ρ ⧸ H)
      show LevelMod.toFun p s χ H' m (levelModPushLin p s χ m h (g • φ)) y =
        LevelMod.toFun p s χ H' m (g • levelModPushLin p s χ m h φ) y
      rw [LevelMod.smul_apply, toFun_levelModPushLin, toFun_levelModPushLin, toFun_smul,
        fiberSum_apply, fiberSum_apply, Finset.mul_sum]
      refine Fintype.sum_equiv (MulAction.toPerm (AbelianSplitting.toGammaHom ρ s g)⁻¹) _ _
        fun x ↦ ?_
      simp only [MulAction.toPerm_apply, quotientMapOfLE_smul, smul_left_cancel_iff]
      split_ifs <;> simp

end Push

section PushReduce

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)
  {H H' : Subgroup (Gamma ρ)}
  (h : H ≤ H') [Finite (Gamma ρ ⧸ H)] [Finite (Gamma ρ ⧸ H')]

omit [IsTopologicalGroup G] in
/-- Reduction commutes with pushforward. -/
theorem twistPermPush_comp_levelReduce :
    TopRep.restrictScalarsInt.map (twistPermPush p s χ h) ≫ levelReduce p s χ H' m =
      levelReduce p s χ H m ≫ levelModPush p s χ m h := by
  classical
  refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun φ ↦
    funext fun y ↦ ?_))
  let := Fintype.ofFinite (Gamma ρ ⧸ H)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Gamma ρ ⧸ H → ℤ_[p], ψ = φ := ⟨φ, rfl⟩
  subst hψ
  change PadicInt.toZModPow m ((∑ x, (if Subgroup.quotientMapOfLE h x = y
      then ContinuousLinearMap.proj x else 0 :
        (Gamma ρ ⧸ H → ℤ_[p]) →L[ℤ_[p]] ℤ_[p])) ψ) =
    fiberSum p m h (fun x ↦ PadicInt.toZModPow m (ψ x)) y
  rw [fiberSum_apply]
  simp only [sum_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

/-- Reduction on cohomology commutes with pushforward. -/
theorem levelModPush_reduceH (n : ℕ) (c : continuousCohomology n (twistPermRep p s χ H)) :
    ContinuousCohomology.map (ContinuousMonoidHom.id _) (levelModPush p s χ m h) n
        (reduceH p s χ H m n c) =
      reduceH p s χ H' m n (ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (twistPermPush p s χ h) n c) := by
  rw [reduceH, reduceH, ← CategoryTheory.comp_apply, ← ContinuousCohomology.map_id_comp,
    ← map_restrictScalarsInt_map_symm]
  erw [← twistPermPush_comp_levelReduce, ContinuousCohomology.map_id_comp]
  rfl

end PushReduce

end SectionConjecture

end
