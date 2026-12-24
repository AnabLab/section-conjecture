import SectionConjecture.PartI.GlobalImage
import SectionConjecture.PartI.LocalGamma
import SectionConjecture.PartI.MetroClassesLocal
import SectionConjecture.PartI.MetroIndex
import SectionConjecture.Standard.OuterPullbackCohomology
import SectionConjecture.Standard.GeometricPi1Generators
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import SectionConjecture.PartI.MeasurePushforward
import SectionConjecture.PartI.UniformAffineLevels

/-!
# The rational regular pairing (P4, rational part)

Draft §5, splitglobal.tex l.378–410, step P4 (#1103) of the proof of Theorem 5.1. This file
carries out the argument for `eq:pair` with rational coefficients. With `w : Π_v → Π` the map of
the pullback along `ι : G' → G`:

* `ratSpecCLM U`, `ratSpec U`: the regular specialization `Λ(1) → ℚ_p[Γ/U](1)`,
  `δ_γ ↦ δ_{γU}`, and the map it induces on `H²`; `ratSpecRes U` is the same on `Π_v` for the
  restricted coefficients.
* `pushHom`, `pushH`: `Λ_v(1) → Λ(1)`, the push-forward of measures along `Γ_v → Γ`.
* `rightTrans U γ`: the right translation `φ ↦ (x ↦ φ(xγ))` of `ℚ_p[Γ/U](1)`, an endomorphism
  of representations since `U` is normal.
* `ratRegPair U d c`: the rational regular pairing of `d ∈ H²(Π_v, Λ_v(1))` and
  `c ∈ H²(Π, Λ(1))` in `H⁴(Π_v, ℚ_p(2))`.
* `exists_ratRegPair_ne_zero`: `eq:pair` with rational coefficients.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

open scoped Semidirect

section SpecCompat

open TopRep

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S]
  [TopologicalSpace R] [TopologicalSpace S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Specialization on the resolution commutes with the maps induced by compatible pairs. -/
theorem resolutionSpec_resolutionMap {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X : TopRep R G} {X' : TopRep S G} {Y : TopRep R H}
    {Y' : TopRep S H} (f : X →SL[algebraMap R S] X') (g : TopRep.res (φ : H →* G) X ⟶ Y)
    (g' : TopRep.res (φ : H →* G) X' ⟶ Y') (f' : Y →SL[algebraMap R S] Y')
    (hc : ∀ x, f' (g x) = g' (f x)) :
    ∀ (i : ℕ) (F : resolutionX X i),
      resolutionSpec f' i (ContinuousCohomology.resolutionMap φ g i F) =
        ContinuousCohomology.resolutionMap φ g' i (resolutionSpec f i F)
  | 0, F => hc F
  | i + 1, F => ContinuousMap.ext fun h ↦ by
      rw [resolutionSpec_succ_apply, ContinuousCohomology.resolutionMap_succ_apply,
        ContinuousCohomology.resolutionMap_succ_apply, resolutionSpec_succ_apply]
      exact resolutionSpec_resolutionMap φ f g g' f' hc i _

/-- **Specialization commutes with the maps induced by compatible pairs**: for coefficient maps
with `f' ∘ g = g' ∘ f`, `spec f' ∘ map φ g = map φ g' ∘ spec f`. -/
theorem cohomologySpecialization_map {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X : TopRep R G} {X' : TopRep S G} {Y : TopRep R H}
    {Y' : TopRep S H} (f : X →SL[algebraMap R S] X') (hf : ∀ g x, f (X.ρ g x) = X'.ρ g (f x))
    (g : TopRep.res (φ : H →* G) X ⟶ Y) (g' : TopRep.res (φ : H →* G) X' ⟶ Y')
    (f' : Y →SL[algebraMap R S] Y') (hf' : ∀ g x, f' (Y.ρ g x) = Y'.ρ g (f' x))
    (hc : ∀ x, f' (g x) = g' (f x)) (n : ℕ) (a : continuousCohomology n X) :
    cohomologySpecialization f' hf' n (ContinuousCohomology.map φ g n a) =
      ContinuousCohomology.map φ g' n (cohomologySpecialization f hf n a) := by
  obtain ⟨a, rfl⟩ := (homogeneousCochains X).homologyπ_surjective n a
  change cohomologySpecialization f' hf' n
      (ContinuousCohomology.map φ g n (ContinuousCohomology.π X n a)) =
    ContinuousCohomology.map φ g' n
      (cohomologySpecialization f hf n (ContinuousCohomology.π X n a))
  rw [ContinuousCohomology.map_π_apply, cohomologySpecialization_π, cohomologySpecialization_π,
    ContinuousCohomology.map_π_apply]
  congr 1
  apply (homogeneousCochains Y').iCycles_injective n
  rw [iCycles_cocyclesSpecialization, ContinuousCohomology.iCycles_cocyclesMap_apply,
    ContinuousCohomology.iCycles_cocyclesMap_apply, iCycles_cocyclesSpecialization]
  apply Subtype.ext
  rw [coe_cochainSpec, ContinuousCohomology.coe_cochainsMap_f_apply,
    ContinuousCohomology.coe_cochainsMap_f_apply, coe_cochainSpec]
  exact resolutionSpec_resolutionMap φ f g g' f' hc (n + 1) _

/-- **Specialization after a coefficient map** is the specialization along the composite. -/
theorem cohomologySpecialization_map_id {X Y : TopRep R G} {Y' : TopRep S G} (g : X ⟶ Y)
    (f' : Y →SL[algebraMap R S] Y') (hf' : ∀ h y, f' (Y.ρ h y) = Y'.ρ h (f' y))
    (f : X →SL[algebraMap R S] Y') (hc : ∀ x, f' (g.hom x) = f x) (n : ℕ)
    (a : continuousCohomology n X) :
    cohomologySpecialization f' hf' n (ContinuousCohomology.map (ContinuousMonoidHom.id G) g n a) =
      cohomologySpecialization f
        (fun h x ↦ by rw [← hc, ← hc, TopRep.hom_comm_apply, hf']) n a := by
  have := cohomologySpecialization_map (ContinuousMonoidHom.id G) f
    (fun h x ↦ by rw [← hc, ← hc, TopRep.hom_comm_apply, hf']) g (𝟙 _) f' hf' hc n a
  refine this.trans ?_
  have h := ContinuousCohomology.map_id Y' n
  exact congrArg (fun F : continuousCohomology n Y' ⟶ continuousCohomology n Y' ↦
    F (cohomologySpecialization f _ n a)) h

/-- **A coefficient map after a specialization** is the specialization along the composite. -/
theorem coeffMap_cohomologySpecialization {X : TopRep R G} {Y Y' : TopRep S G}
    (f : X →SL[algebraMap R S] Y) (hf : ∀ h x, f (X.ρ h x) = Y.ρ h (f x)) (g : Y ⟶ Y')
    (f' : X →SL[algebraMap R S] Y') (hc : ∀ x, g.hom (f x) = f' x) (n : ℕ)
    (a : continuousCohomology n X) :
    ContinuousCohomology.coeffMap g n (cohomologySpecialization f hf n a) =
      cohomologySpecialization f'
        (fun h x ↦ by rw [← hc, ← hc, hf, TopRep.hom_comm_apply]) n a := by
  have := cohomologySpecialization_map (ContinuousMonoidHom.id G) f hf (𝟙 X) g f'
    (fun h x ↦ by rw [← hc, ← hc, hf, TopRep.hom_comm_apply]) (fun x ↦ (hc x).symm) n a
  rw [ContinuousCohomology.coeffMap_def]
  refine this.symm.trans ?_
  have h := ContinuousCohomology.map_id X n
  exact congrArg (cohomologySpecialization f' _ n)
    (congrArg (fun F : continuousCohomology n X ⟶ continuousCohomology n X ↦ F a) h)

/-- Specialization on the resolution is additive in the coefficient map. -/
theorem resolutionSpec_add {X : TopRep R G} {Y : TopRep S G} (f f₁ f₂ : X →SL[algebraMap R S] Y)
    (h : ∀ x, f x = f₁ x + f₂ x) :
    ∀ (i : ℕ) (x : resolutionX X i),
      resolutionSpec f i x = resolutionSpec f₁ i x + resolutionSpec f₂ i x
  | 0, x => h x
  | i + 1, x => ContinuousMap.ext fun g ↦ by
      rw [resolutionSpec_succ_apply, resolutionSpec_add f f₁ f₂ h i]
      rfl

/-- Specialization on the resolution along the zero map. -/
theorem resolutionSpec_eq_zero {X : TopRep R G} {Y : TopRep S G} (f : X →SL[algebraMap R S] Y)
    (h : ∀ x, f x = 0) : ∀ (i : ℕ) (x : resolutionX X i), resolutionSpec f i x = 0
  | 0, x => h x
  | i + 1, x => ContinuousMap.ext fun g ↦ by
      rw [resolutionSpec_succ_apply, resolutionSpec_eq_zero f h i]
      rfl

/-- **Specialization is additive in the coefficient map.** -/
theorem cohomologySpecialization_add {X : TopRep R G} {Y : TopRep S G}
    (f f₁ f₂ : X →SL[algebraMap R S] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x))
    (hf₁ : ∀ g x, f₁ (X.ρ g x) = Y.ρ g (f₁ x)) (hf₂ : ∀ g x, f₂ (X.ρ g x) = Y.ρ g (f₂ x))
    (h : ∀ x, f x = f₁ x + f₂ x) (n : ℕ) (a : continuousCohomology n X) :
    cohomologySpecialization f hf n a =
      cohomologySpecialization f₁ hf₁ n a + cohomologySpecialization f₂ hf₂ n a := by
  obtain ⟨a, rfl⟩ := (homogeneousCochains X).homologyπ_surjective n a
  change cohomologySpecialization f hf n (ContinuousCohomology.π X n a) =
    cohomologySpecialization f₁ hf₁ n (ContinuousCohomology.π X n a) +
      cohomologySpecialization f₂ hf₂ n (ContinuousCohomology.π X n a)
  rw [cohomologySpecialization_π, cohomologySpecialization_π, cohomologySpecialization_π,
    ← map_add]
  congr 1
  apply (homogeneousCochains Y).iCycles_injective n
  rw [map_add, iCycles_cocyclesSpecialization, iCycles_cocyclesSpecialization,
    iCycles_cocyclesSpecialization]
  apply Subtype.ext
  exact (resolutionSpec_add f f₁ f₂ h (n + 1) _).trans rfl

/-- Specialization along the zero map vanishes. -/
theorem cohomologySpecialization_eq_zero {X : TopRep R G} {Y : TopRep S G}
    (f : X →SL[algebraMap R S] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (h : ∀ x, f x = 0)
    (n : ℕ) (a : continuousCohomology n X) : cohomologySpecialization f hf n a = 0 := by
  obtain ⟨a, rfl⟩ := (homogeneousCochains X).homologyπ_surjective n a
  change cohomologySpecialization f hf n (ContinuousCohomology.π X n a) = 0
  have h0 : cocyclesSpecialization f hf n a = 0 := by
    apply (homogeneousCochains Y).iCycles_injective n
    rw [map_zero, iCycles_cocyclesSpecialization]
    apply Subtype.ext
    exact (resolutionSpec_eq_zero f h (n + 1) _).trans rfl
  rw [cohomologySpecialization_π, h0, map_zero]

/-- **Specialization along a finite sum of coefficient maps** is the sum of the
specializations. -/
theorem cohomologySpecialization_sum {X : TopRep R G} {Y : TopRep S G} {I : Type} (t : Finset I)
    (F : I → (X →SL[algebraMap R S] Y)) (hF : ∀ i g x, F i (X.ρ g x) = Y.ρ g (F i x))
    (f : X →SL[algebraMap R S] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x))
    (h : ∀ x, f x = ∑ i ∈ t, F i x) (n : ℕ) (a : continuousCohomology n X) :
    cohomologySpecialization f hf n a = ∑ i ∈ t, cohomologySpecialization (F i) (hF i) n a := by
  classical
  induction t using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty]
    exact cohomologySpecialization_eq_zero f hf (fun x ↦ (h x).trans Finset.sum_empty) n a
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    let f' : X →SL[algebraMap R S] Y := ∑ j ∈ t, F j
    have hf'x : ∀ x, f' x = ∑ j ∈ t, F j x := fun x ↦ sum_apply _ _ _
    have hf' : ∀ g x, f' (X.ρ g x) = Y.ρ g (f' x) := fun g x ↦ by
      rw [hf'x, hf'x, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hF j g x
    rw [cohomologySpecialization_add f (F i) f' hf (hF i) hf'
      (fun x ↦ by rw [h, Finset.sum_insert hi, hf'x]) n a, ih f' hf' hf'x]

variable {X Y Z : TopRep R G} {X' Y' Z' : TopRep S G} (P : TopPairing X Y Z)
  (P' : TopPairing X' Y' Z') (fX : X →SL[algebraMap R S] X') (fY : Y →SL[algebraMap R S] Y')
  (fZ : Z →SL[algebraMap R S] Z') (hpair : ∀ x y, fZ (P.bil x y) = P'.bil (fX x) (fY y))

include hpair

/-- Specialization of the pointwise pairing. -/
theorem resolutionSpec_pointwise : ∀ (n k : ℕ) (hk : k = n) (x : X.V)
    (F : (TopRep.resolutionX Y n).V),
    resolutionSpec fZ k (P.pointwise n k hk (x, F)) =
      P'.pointwise n k hk (fX x, resolutionSpec fY n F)
  | 0, 0, _, x, F => by
    rw [TopPairing.pointwise_zero_apply, TopPairing.pointwise_zero_apply]
    exact hpair x F
  | n + 1, k + 1, hk, x, F => ContinuousMap.ext fun h ↦ by
    rw [resolutionSpec_succ_apply, TopPairing.pointwise_succ_apply,
      TopPairing.pointwise_succ_apply, resolutionSpec_succ_apply]
    exact resolutionSpec_pointwise n k (Nat.succ.inj hk) x _
  | 0, _ + 1, hk, _, _ => absurd hk (by omega)
  | _ + 1, 0, hk, _, _ => absurd hk (by omega)

/-- Specialization of the Alexander–Whitney pairing on the resolution. -/
theorem resolutionSpec_resolutionCup : ∀ (m n k : ℕ) (hk : k = n + m)
    (a : (TopRep.resolutionX X (m + 1)).V) (b : (TopRep.resolutionX Y (n + 1)).V),
    resolutionSpec fZ (k + 1) (P.resolutionCup m n k hk (a, b)) =
      P'.resolutionCup m n k hk (resolutionSpec fX (m + 1) a, resolutionSpec fY (n + 1) b)
  | 0, n, k, hk, a, b => ContinuousMap.ext fun h ↦ by
    rw [resolutionSpec_succ_apply, TopPairing.resolutionCup_zero_apply,
      TopPairing.resolutionCup_zero_apply, resolutionSpec_succ_apply, resolutionSpec_succ_apply,
      resolutionSpec_pointwise P P' fX fY fZ hpair]
    rfl
  | m + 1, n, k + 1, hk, a, b => ContinuousMap.ext fun h ↦ by
    rw [resolutionSpec_succ_apply, TopPairing.resolutionCup_succ_apply,
      TopPairing.resolutionCup_succ_apply, resolutionSpec_succ_apply]
    exact resolutionSpec_resolutionCup m n k (Nat.succ.inj hk) _ b
  | _ + 1, _, 0, hk, _, _ => absurd hk (by omega)

/-- **Specialization is compatible with cup products**: for coefficient maps intertwining the
pairings, `spec fZ (a ⌣ b) = spec fX a ⌣ spec fY b`. -/
theorem cohomologySpecialization_cup (hfX : ∀ g x, fX (X.ρ g x) = X'.ρ g (fX x))
    (hfY : ∀ g x, fY (Y.ρ g x) = Y'.ρ g (fY x)) (hfZ : ∀ g x, fZ (Z.ρ g x) = Z'.ρ g (fZ x))
    (m n : ℕ) (a : continuousCohomology m X) (b : continuousCohomology n Y) :
    cohomologySpecialization fZ hfZ (m + n) (P.cup m n a b) =
      P'.cup m n (cohomologySpecialization fX hfX m a) (cohomologySpecialization fY hfY n b) := by
  obtain ⟨a, rfl⟩ := (homogeneousCochains X).homologyπ_surjective m a
  obtain ⟨b, rfl⟩ := (homogeneousCochains Y).homologyπ_surjective n b
  change cohomologySpecialization fZ hfZ (m + n)
      (P.cup m n (ContinuousCohomology.π X m a) (ContinuousCohomology.π Y n b)) =
    P'.cup m n (cohomologySpecialization fX hfX m (ContinuousCohomology.π X m a))
      (cohomologySpecialization fY hfY n (ContinuousCohomology.π Y n b))
  rw [TopPairing.cup_π, cohomologySpecialization_π, cohomologySpecialization_π,
    cohomologySpecialization_π, TopPairing.cup_π]
  congr 1
  apply (homogeneousCochains Z').iCycles_injective (m + n)
  rw [iCycles_cocyclesSpecialization, TopPairing.iCycles_cupCocycles,
    TopPairing.iCycles_cupCocycles, iCycles_cocyclesSpecialization,
    iCycles_cocyclesSpecialization]
  apply Subtype.ext
  rw [coe_cochainSpec, TopPairing.coe_cupCochain, TopPairing.coe_cupCochain, coe_cochainSpec,
    coe_cochainSpec, TopPairing.resolutionCupPairing_apply, TopPairing.resolutionCupPairing_apply]
  exact resolutionSpec_resolutionCup P P' fX fY fZ hpair m n (m + n) _ _ _

end SpecCompat

/-- **A trace detecting a non-torsion element**: if a semilinear map `M → V` from a finitely
generated `ℤ_p`-module to a `ℚ_p`-vector space does not vanish at `x`, then some `ℤ_p`-linear
functional on `M` does not vanish at `x`. -/
theorem exists_linearMap_ne_zero_of_semilinear (p : ℕ) [Fact p.Prime] {M V : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] [AddCommGroup V] [Module ℚ_[p] V]
    (Φ : M →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V) (x : M) (hx : Φ x ≠ 0) :
    ∃ tr : M →ₗ[ℤ_[p]] ℤ_[p], tr x ≠ 0 := by
  have hxT : (Submodule.torsion ℤ_[p] M).mkQ x ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
    rintro ⟨a, ha⟩
    apply hx
    have h := congrArg Φ ha
    rw [Submonoid.smul_def, LinearMap.map_smulₛₗ, map_zero] at h
    exact (smul_eq_zero.mp h).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr
        (nonZeroDivisors.coe_ne_zero a))
  obtain ⟨φ, hφ⟩ := not_forall.mp ((Module.forall_dual_apply_eq_zero_iff ℤ_[p] _).not.mpr hxT)
  exact ⟨φ ∘ₗ (Submodule.torsion ℤ_[p] M).mkQ, hφ⟩


section Spec

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

/-- **The rational regular specialization** `Λ(1) → ℚ_p[Γ/U](1)` at level `U`: a measure goes to
its image in `ℤ_p[Γ/U]`, read as a function on `Γ/U` with values in `ℚ_p`, so `δ_γ ↦ δ_{γU}`. -/
def ratSpecCLM (U : OpenNormalSubgroup (Gamma ρ)) :
    lambdaRep p s χ →SL[algebraMap ℤ_[p] ℚ_[p]] ratPermRep p s χ U.toSubgroup where
  toFun μ x := algebraMap ℤ_[p] ℚ_[p]
    ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (μ : Lam ρ p)).coeff x)
  map_add' μ ν := funext fun x ↦ by simp [MonoidAlgebra.coeff_add]
  map_smul' r μ := funext fun x ↦ by simp [MonoidAlgebra.coeff_smul]
  cont := continuous_pi fun x ↦ continuous_subtype_val.comp
    (completedGroupAlgebra.continuous_coeff_proj ℤ_[p] (Gamma ρ) U x)

omit [IsTopologicalGroup G] in
/-- The values of the rational regular specialization. -/
theorem ratSpecCLM_apply (U : OpenNormalSubgroup (Gamma ρ)) (μ : lambdaRep p s χ)
    (x : Gamma ρ ⧸ U.toSubgroup) :
    ratSpecCLM p s χ U μ x = algebraMap ℤ_[p] ℚ_[p]
      ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (μ : Lam ρ p)).coeff x) :=
  rfl

omit [IsTopologicalGroup G] in
/-- The rational regular specialization is equivariant. -/
theorem ratSpecCLM_equivariant (U : OpenNormalSubgroup (Gamma ρ)) (g : OuterPullback ρ)
    (μ : lambdaRep p s χ) :
    ratSpecCLM p s χ U ((lambdaRep p s χ).ρ g μ) =
      (ratPermRep p s χ U.toSubgroup).ρ g (ratSpecCLM p s χ U μ) := by
  funext x
  change algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
      (((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) •
        (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (AbelianSplitting.toGammaHom ρ s g) *
          (μ : Lam ρ p)))).coeff x) =
    ((ratChar p χ (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) *
      algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (μ : Lam ρ p)).coeff
        ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x))
  rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply]
  erw [IntegralMeasure.coeff_leftTranslate]
  rw [smul_eq_mul, map_mul]
  rfl

/-- **The rational regular specialization on `H²`**: `H²(Π, Λ(1)) → H²(Π, ℚ_p[Γ/U](1))`. -/
def ratSpec (U : OpenNormalSubgroup (Gamma ρ)) :
    continuousCohomology 2 (lambdaRep p s χ) →ₛₗ[algebraMap ℤ_[p] ℚ_[p]]
      continuousCohomology 2 (ratPermRep p s χ U.toSubgroup) :=
  cohomologySpecialization (ratSpecCLM p s χ U) (ratSpecCLM_equivariant p s χ U) 2

/-- **Right translation** `φ ↦ (x ↦ φ(xγ))` on `ℚ_p[Γ/U](1)`, an endomorphism of representations
of `Π` since `U` is normal. -/
def rightTrans (U : OpenNormalSubgroup (Gamma ρ)) (γ : Gamma ρ) :
    ratPermRep p s χ U.toSubgroup ⟶ ratPermRep p s χ U.toSubgroup :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun x ↦
        ContinuousLinearMap.proj (R := ℚ_[p]) (φ := fun _ : Gamma ρ ⧸ U.toSubgroup ↦ ℚ_[p])
          (x * (γ : Gamma ρ ⧸ U.toSubgroup))
      isIntertwining' := fun g ↦ by
        ext φ x
        change ((ratChar p χ (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) •
            φ ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • (x * (γ : Gamma ρ ⧸ U.toSubgroup))) =
          ((ratChar p χ (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) •
            φ (((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x) * (γ : Gamma ρ ⧸ U.toSubgroup))
        rw [smul_mul_quotient] }

omit [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The values of the right translation. -/
theorem rightTrans_apply (U : OpenNormalSubgroup (Gamma ρ)) (γ : Gamma ρ)
    (φ : ratPermRep p s χ U.toSubgroup) (x : Gamma ρ ⧸ U.toSubgroup) :
    (rightTrans p s χ U γ).hom φ x = φ (x * (γ : Gamma ρ ⧸ U.toSubgroup)) :=
  rfl

end Spec

section Local

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (ι : G' →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ) [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)]

/-- The rational regular specialization on `Π_v`, for the coefficients restricted along
`Π_v → Π`: `H²(Π_v, Λ(1)) → H²(Π_v, ℚ_p[Γ/U](1))`. -/
def ratSpecRes (U : OpenNormalSubgroup (Gamma ρ)) :
    continuousCohomology 2
        (TopRep.res (OuterPullback.comap ρ ι)
          (lambdaRep p s χ)) →ₛₗ[algebraMap ℤ_[p] ℚ_[p]]
      continuousCohomology 2
        (TopRep.res (OuterPullback.comap ρ ι)
          (ratPermRep p s χ U.toSubgroup)) :=
  cohomologySpecialization (X := TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ))
    (Y := TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup))
    (ratSpecCLM p s χ U) (fun g ↦ ratSpecCLM_equivariant p s χ U (OuterPullback.comap ρ ι g)) 2

/-- **The push-forward** `Λ_v(1) → Λ(1)` of measures along `Γ_v → Γ`, a map of representations
of `Π_v`. -/
def pushHom :
    lambdaRep p (s.comap ι hι) (χ.comp ι) ⟶
      TopRep.res (OuterPullback.comap ρ ι)
        (lambdaRep p s χ) :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap := (completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι)
            (continuous_gammaComap ρ ι)).toLinearMap
          cont := completedGroupAlgebra.continuous_map ℤ_[p] _ _ }
      isIntertwining' := fun g ↦ by
        refine ContinuousLinearMap.ext fun μ ↦ ?_
        change completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι) (continuous_gammaComap ρ ι)
            (((χ (ι (OuterPullback.proj (ρ.comp ι) g)) : ℤ_[p]ˣ) : ℤ_[p]) •
              (completedGroupAlgebra.of ℤ_[p] (Gamma (ρ.comp ι))
                (AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g) * μ)) =
          ((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℤ_[p]ˣ) : ℤ_[p]) •
            (completedGroupAlgebra.of ℤ_[p] (Gamma ρ)
              (AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι g)) *
              completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι) (continuous_gammaComap ρ ι) μ)
        rw [map_smul, map_mul, completedGroupAlgebra.map_of, gammaComap_toGammaHom,
          OuterPullback.proj_comap] }

/-- The push-forward `H²(Π_v, Λ_v(1)) → H²(Π_v, Λ(1))`. -/
abbrev pushH := ContinuousCohomology.coeffMap (pushHom ι hι p s χ) 2

/-- Restriction `Hᵐ(Π, M) → Hᵐ(Π_v, M)` along `Π_v → Π`. -/
abbrev resH (M : TopRep ℚ_[p] (OuterPullback ρ)) (m : ℕ) :
    continuousCohomology m M ⟶ continuousCohomology m
      (TopRep.res (OuterPullback.comap ρ ι)
        M) :=
  ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (𝟙 _) m

/-- **The rational regular pairing at level `U`**: the cup product, for the dot product on
`ℚ_p[Γ/U](1)`, of the specialization of the push-forward of `d ∈ H²(Π_v, Λ_v(1))` and the
restriction of the specialization of `c ∈ H²(Π, Λ(1))`, in `H⁴(Π_v, ℚ_p(2))`. -/
def ratRegPair (U : OpenNormalSubgroup (Gamma ρ))
    (d : metroCohomology p (s.comap ι hι) (χ.comp ι)) (c : metroCohomology p s χ) :
    continuousCohomology (2 + 2)
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratTwistRep p χ 2)) :=
  ((dotPairing p s χ U.toSubgroup).res
      (OuterPullback.comap ρ ι)).cup 2 2
    (ratSpecRes ι p s χ U (pushH ι hι p s χ d))
    (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2 (ratSpec p s χ U c))

omit [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
/-- **Invariance of the dot product under right translation**: moving a right translation by `γ`
from the first factor of the rational regular pairing to the second one inverts it. -/
theorem cup_rightTrans (U : OpenNormalSubgroup (Gamma ρ)) (γ : Gamma ρ)
    (a b : continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup))) :
    ((dotPairing p s χ U.toSubgroup).res
        (OuterPullback.comap ρ ι)).cup 2 2
      (ContinuousCohomology.coeffMap
        ((TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ)) 2 a) b =
    ((dotPairing p s χ U.toSubgroup).res
        (OuterPullback.comap ρ ι)).cup 2 2 a
      (ContinuousCohomology.coeffMap
        ((TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ⁻¹)) 2 b) := by
  let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  set f := (TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ)
  set g := (TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ⁻¹)
  have hfg : g ≫ f = 𝟙 _ := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    refine ContinuousLinearMap.ext fun φ ↦ funext fun x ↦ ?_
    change (φ : Gamma ρ ⧸ U.toSubgroup → ℚ_[p])
        (x * (γ : Gamma ρ ⧸ U.toSubgroup) * ((γ⁻¹ : Gamma ρ) : Gamma ρ ⧸ U.toSubgroup)) = φ x
    rw [QuotientGroup.mk_inv, mul_inv_cancel_right]
  have hinv : ∀ x y, (𝟙 (TopRep.res (OuterPullback.comap ρ ι) (ratTwistRep p χ 2)) :
      _ ⟶ _).hom (((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι)).bil x y) =
      ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι)).bil (f.hom x)
        (f.hom y) := by
    intro x y
    change ∑ z, (x : Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) z * (y : Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) z =
      ∑ z, (x : Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) (z * (γ : Gamma ρ ⧸ U.toSubgroup)) *
        (y : Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) (z * (γ : Gamma ρ ⧸ U.toSubgroup))
    exact (Fintype.sum_equiv (Equiv.mulRight (γ : Gamma ρ ⧸ U.toSubgroup)) _ _
      fun _ ↦ rfl).symm
  have key := TopPairing.cup_coeffMap
    ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι))
    ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι)) f f (𝟙 _) hinv 2 2 a
    (ContinuousCohomology.coeffMap g 2 b)
  rw [ContinuousCohomology.coeffMap_id] at key
  have hb : ContinuousCohomology.coeffMap f 2 (ContinuousCohomology.coeffMap g 2 b) = b := by
    have := congrArg (fun F : continuousCohomology 2 _ ⟶ continuousCohomology 2 _ ↦ F b)
      (ContinuousCohomology.coeffMap_comp g f 2)
    simp only [hfg, ContinuousCohomology.coeffMap_id] at this
    exact this.symm
  rw [hb] at key
  exact key.symm

omit [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
/-- **Right translation of a specialized global class** (draft §5, splitglobal.tex l.404–406):
the right translation by `γ⁻¹` of the restricted specialization of `c` is the restricted
specialization of `c · δ_γ`. -/
theorem rightTrans_resH_ratSpec (U : OpenNormalSubgroup (Gamma ρ)) (γ : Gamma ρ)
    (c : metroCohomology p s χ) :
    ContinuousCohomology.coeffMap
      ((TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ⁻¹)) 2
        (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2 (ratSpec p s χ U c)) =
      resH ι hι p (ratPermRep p s χ U.toSubgroup) 2 (ratSpec p s χ U
        (ContinuousCohomology.coeffMap
          (rightMul p s χ (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) γ)) 2 c)) := by
  have hsq := ContinuousCohomology.map_comp_coeffMap (OuterPullback.comapHom ρ ι hι) (𝟙 _) (𝟙 _)
    (rightTrans p s χ U γ⁻¹)
    ((TopRep.resFunctor (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →*
      OuterPullback ρ)).map (rightTrans p s χ U γ⁻¹))
    (by rw [Category.comp_id, Category.id_comp]) 2
  have h1 := congrArg (fun F ↦ F (ratSpec p s χ U c)) hsq
  simp only [ConcreteCategory.comp_apply] at h1
  refine h1.trans (congrArg _ ?_)
  let F : lambdaRep p s χ →SL[algebraMap ℤ_[p] ℚ_[p]] ratPermRep p s χ U.toSubgroup :=
    (rightTrans p s χ U γ⁻¹).hom.toContinuousLinearMap.comp (ratSpecCLM p s χ U)
  refine (coeffMap_cohomologySpecialization _ _ _ F (fun _ ↦ rfl) 2 c).trans ?_
  rw [ContinuousCohomology.coeffMap_def]
  refine (cohomologySpecialization_map_id _ _ _ F (fun μ ↦ ?_) 2 c).symm
  funext x
  change algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
      ((μ : Lam ρ p) * completedGroupAlgebra.of ℤ_[p] (Gamma ρ) γ)).coeff x) =
    algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (μ : Lam ρ p)).coeff
      (x * ((γ⁻¹ : Gamma ρ) : Gamma ρ ⧸ U.toSubgroup)))
  rw [map_mul, completedGroupAlgebra.proj_of, MonoidAlgebra.coeff_mul_single_apply, mul_one,
    QuotientGroup.mk_inv]

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- `Γ` is Hausdorff: both `T = Δ^ab` and `Aut T`, which contains `G = im(G → Aut T)`, are. -/
theorem t2Space_gamma [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) : T2Space (Gamma ρ) := by
  have := ContinuousAut.t2Space
    (isTopologicallyFinitelyGenerated_topologicalAbelianization hD)
  have := t2Space_topologicalAbelianization D
  exact (SemidirectProduct.equivProd.toHomeomorphOfIsInducing
    (Topology.IsInducing.induced _)).symm.t2Space

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace G']
  [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
/-- `Γ_v → Γ` is injective: it is the identity on `T` and an inclusion on the images. -/
theorem gammaComap_injective : Function.Injective (gammaComap ρ ι) := by
  intro a b h
  have h1 : (gammaComap ρ ι a).left = (gammaComap ρ ι b).left := congrArg _ h
  have h2 : (gammaComap ρ ι a).right = (gammaComap ρ ι b).right := congrArg _ h
  exact SemidirectProduct.ext h1 (Subgroup.inclusion_injective (tateImage_comp_le ρ ι) h2)

/-- **The push-forward `Λ(1) → Λ_v(1)` of a piece**: measures restricted to a `Γ_v`-invariant
clopen set `{P}` and pushed forward along a continuous map `f : Γ → Γ_v` with
`f(γ g) = γ f(g)`, as a map of representations of `Π_v`. -/
def orbitPushHom [CompactSpace (Gamma ρ)] [TotallyDisconnectedSpace (Gamma ρ)]
    [IsTopologicalGroup (Gamma ρ)] [IsTopologicalGroup (Gamma (ρ.comp ι))]
    (f : Gamma ρ → Gamma (ρ.comp ι)) (hf : Continuous f) (P : Gamma ρ → Prop)
    (hP : IsLocallyConstant P) (hfe : ∀ a g, f (gammaComap ρ ι a * g) = a * f g)
    (hPe : ∀ a g, P (gammaComap ρ ι a * g) ↔ P g) :
    TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ) ⟶
      lambdaRep p (s.comap ι hι) (χ.comp ι) :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap := MeasurePush.push (R := ℤ_[p]) f P hf hP
          cont := MeasurePush.continuous_push hf hP }
      isIntertwining' := fun x ↦ by
        refine ContinuousLinearMap.ext fun μ ↦ ?_
        change MeasurePush.push f P hf hP
            (((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι x)) : ℤ_[p]ˣ) : ℤ_[p]) •
              (completedGroupAlgebra.of ℤ_[p] (Gamma ρ)
                (AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι x)) * μ)) =
          ((χ (ι (OuterPullback.proj (ρ.comp ι) x)) : ℤ_[p]ˣ) : ℤ_[p]) •
            (completedGroupAlgebra.of ℤ_[p] (Gamma (ρ.comp ι))
              (AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) x) *
                MeasurePush.push f P hf hP μ)
        rw [map_smul, ← gammaComap_toGammaHom (ρ := ρ) (ι := ι) s hι x,
          MeasurePush.push_of_mul hf hP _ _ (hfe _) (hPe _), OuterPullback.proj_comap] }

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace G']
  [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
open scoped Classical in
/-- **The orbit decomposition at level `U`**, on coefficients: if `g U = f(g) κ(g)` for a
locally constant `κ : Γ → Γ/U`, then the mass of `μ` on a coset `x` is the sum over `c` of the
mass of the push-forward of `μ|_{κ = c}` on the translated coset `x c⁻¹`. -/
theorem coeff_proj_eq_sum_push [CompactSpace (Gamma ρ)] [TotallyDisconnectedSpace (Gamma ρ)]
    [IsTopologicalGroup (Gamma ρ)] [IsTopologicalGroup (Gamma (ρ.comp ι))]
    (U : OpenNormalSubgroup (Gamma ρ)) [Fintype (Gamma ρ ⧸ U.toSubgroup)]
    (f : Gamma ρ → Gamma (ρ.comp ι)) (hf : Continuous f)
    (κ : Gamma ρ → Gamma ρ ⧸ U.toSubgroup) (hκ : IsLocallyConstant κ)
    (hdec : ∀ g : Gamma ρ, (g : Gamma ρ ⧸ U.toSubgroup) =
      (gammaComap ρ ι (f g) : Gamma ρ ⧸ U.toSubgroup) * κ g)
    (μ : Lam ρ p) (x : Gamma ρ ⧸ U.toSubgroup) :
    (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U μ).coeff x =
      ∑ c, (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
        (completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι) (continuous_gammaComap ρ ι)
          (MeasurePush.push f (fun g ↦ κ g = c) hf (hκ.comp fun y ↦ y = c) μ))).coeff
            (x * c⁻¹) := by
  obtain ⟨V₀, hV₀⟩ := MeasurePush.exists_forall_isPushLevel f κ hκ hf
    (U.comap (gammaComap ρ ι) (continuous_gammaComap ρ ι))
  have hV : ∀ c, MeasurePush.IsPushLevel f (fun g ↦ κ g = c)
      (U.comap (gammaComap ρ ι) (continuous_gammaComap ρ ι)) (V₀ ⊓ U) :=
    fun c ↦ (hV₀ c).mono inf_le_left
  simp only [completedGroupAlgebra.proj_map, MeasurePush.proj_push hf _ (hV _),
    MeasurePush.pushLevel]
  rw [← completedGroupAlgebra.mapDomain_mapOfLE_proj (inf_le_right : V₀ ⊓ U ≤ U)]
  generalize completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) (V₀ ⊓ U) μ = z
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ =>
    simp only [MonoidAlgebra.mapDomain_add, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      h₁, h₂, Finset.sum_add_distrib]
  | single a r =>
    induction a using QuotientGroup.induction_on with
    | H g =>
      simp only [MonoidAlgebra.mapDomain_single, MeasurePush.levelMap_single]
      rw [Finset.sum_eq_single (κ g)]
      · rw [MeasurePush.pushVec_mk (hV _) g, ite_eq_left rfl, MonoidAlgebra.smul_single,
          MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
        have key : ((gammaComap ρ ι (f g) : Gamma ρ ⧸ U.toSubgroup) = x * (κ g)⁻¹) ↔
            ((g : Gamma ρ ⧸ U.toSubgroup) = x) := by
          rw [hdec g, eq_mul_inv_iff_mul_eq]
        simp only [Finsupp.single_apply, QuotientGroup.map_mk, TauCeti.QuotientGroup.mapOfLE_mk,
          key, smul_eq_mul, mul_one]
      · intro c _ hc
        rw [MeasurePush.pushVec_mk (hV c) g, ite_eq_right (Ne.symm hc), smul_zero,
          MonoidAlgebra.mapDomain_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · simp

omit [IsTopologicalGroup G] in
/-- **The orbit decomposition** (draft §5, splitglobal.tex l.386–404): the specialization at
level `U` of a class in `H²(Π_v, Λ(1))` is a sum of right translates of specializations of
push-forwards of classes in `H²(Π_v, Λ_v(1))`. Decompose `Γ` into the clopen preimages of the
`Γ_v`-orbits on `Γ/U`, choose continuous representatives of the left `Γ_v`-orbits in each of
them, and push the restricted measures forward to `Γ_v`. -/
theorem ratSpecRes_mem_span [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) [CompactSpace G] [T2Space G] [CompactSpace G']
    [T2Space G'] (hρ : Continuous ρ) (U : OpenNormalSubgroup (Gamma ρ))
    (x : continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (lambdaRep p s χ))) :
    ratSpecRes ι p s χ U x ∈ Submodule.span ℚ_[p] (⋃ γ : Gamma ρ, Set.range fun
      d : metroCohomology p (s.comap ι hι) (χ.comp ι) ↦
        ContinuousCohomology.coeffMap
          ((TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ)) 2
          (ratSpecRes ι p s χ U (pushH ι hι p s χ d))) := by
  have := compactSpace_gamma ρ hρ
  have := totallyDisconnectedSpace_gamma ρ hD
  have := isTopologicalGroup_gamma ρ hD
  have := t2Space_gamma (ρ := ρ) hD
  have hρι : Continuous (ρ.comp ι) := hρ.comp hι
  have := compactSpace_gamma (ρ.comp ι) hρι
  have := isTopologicalGroup_gamma (ρ.comp ι) hD
  have hj := continuous_gammaComap ρ ι
  have hH : IsClosed ((gammaComap ρ ι).range : Set (Gamma ρ)) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range hj).isClosed
  obtain ⟨w, r, hw, hr, hwr, hwh, hrh, -⟩ :=
    exists_continuous_rightCosetFactorization (gammaComap ρ ι).range hH
  let E := MonoidHom.ofInjective (gammaComap_injective (ρ := ρ) ι)
  have hE : Continuous E := hj.subtype_mk _
  have hEs : Continuous E.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) hE
  let f : Gamma ρ → Gamma (ρ.comp ι) := fun g ↦ E.symm (w g)
  have hf : Continuous f := hEs.comp hw
  have hjf : ∀ g, gammaComap ρ ι (f g) = w g := fun g ↦
    congrArg Subtype.val (E.apply_symm_apply (w g))
  have hfe : ∀ a g, f (gammaComap ρ ι a * g) = a * f g := fun a g ↦ by
    have h1 : w (gammaComap ρ ι a * g) = E a * w g := hwh (E a) g
    simp only [f, h1, map_mul, MulEquiv.symm_apply_apply]
  let κ : Gamma ρ → Gamma ρ ⧸ U.toSubgroup := fun g ↦ (r g : Gamma ρ ⧸ U.toSubgroup)
  have hκ : IsLocallyConstant κ :=
    (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hr)
  have hκe : ∀ a g, κ (gammaComap ρ ι a * g) = κ g := fun a g ↦
    congrArg (fun y : Gamma ρ ↦ (y : Gamma ρ ⧸ U.toSubgroup)) (hrh (E a) g)
  have hdec : ∀ g : Gamma ρ, (g : Gamma ρ ⧸ U.toSubgroup) =
      (gammaComap ρ ι (f g) : Gamma ρ ⧸ U.toSubgroup) * κ g := fun g ↦ by
    rw [hjf, ← QuotientGroup.mk_mul, hwr]
  let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  let Gc : Gamma ρ ⧸ U.toSubgroup → (TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ) ⟶
      lambdaRep p (s.comap ι hι) (χ.comp ι)) := fun c ↦
    orbitPushHom ι hι p s χ f hf (fun g ↦ κ g = c) (hκ.comp fun y ↦ y = c) hfe
      (fun a g ↦ by simp only [hκe])
  let γ : Gamma ρ ⧸ U.toSubgroup → Gamma ρ := fun c ↦ (c⁻¹ : Gamma ρ ⧸ U.toSubgroup).out
  let Rc : Gamma ρ ⧸ U.toSubgroup →
      (TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup) ⟶
        TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup)) := fun c ↦
    (TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U (γ c))
  let F₀ : TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ) →SL[algebraMap ℤ_[p] ℚ_[p]]
      TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup) := ratSpecCLM p s χ U
  have hF₀ : ∀ g x, F₀ ((TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ)).ρ g x) =
      (TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup)).ρ g (F₀ x) :=
    fun g ↦ ratSpecCLM_equivariant p s χ U (OuterPullback.comap ρ ι g)
  let F : Gamma ρ ⧸ U.toSubgroup → (TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ)
      →SL[algebraMap ℤ_[p] ℚ_[p]]
        TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup)) := fun c ↦
    (Rc c).hom.toContinuousLinearMap.comp
      (F₀.comp (Gc c ≫ pushHom ι hι p s χ).hom.toContinuousLinearMap)
  have hF : ∀ c g x, F c ((TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ)).ρ g x) =
      (TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup)).ρ g (F c x) :=
    fun c g x ↦ (congrArg (Rc c).hom ((congrArg F₀ (TopRep.hom_comm_apply
      (Gc c ≫ pushHom ι hι p s χ) g x)).trans (hF₀ g _))).trans
        (TopRep.hom_comm_apply (Rc c) g _)
  have hsum : ∀ μ, F₀ μ = ∑ c, F c μ := fun μ ↦ by
    funext y
    rw [Finset.sum_apply]
    change algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U μ).coeff y) =
      ∑ c, algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
        (completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι) (continuous_gammaComap ρ ι)
          (MeasurePush.push f (fun g ↦ κ g = c) hf (hκ.comp fun y ↦ y = c) μ))).coeff
            (y * ((γ c : Gamma ρ) : Gamma ρ ⧸ U.toSubgroup)))
    simp only [γ, QuotientGroup.out_eq']
    rw [← map_sum, coeff_proj_eq_sum_push ι p U f hf κ hκ hdec μ y]
  have hterm : ∀ c, ContinuousCohomology.coeffMap (Rc c) 2
      (ratSpecRes ι p s χ U (pushH ι hι p s χ (ContinuousCohomology.coeffMap (Gc c) 2 x))) =
        cohomologySpecialization (F c) (hF c) 2 x := fun c ↦ by
    have e1 := congrArg (fun φ ↦ φ x)
      (ContinuousCohomology.coeffMap_comp (Gc c) (pushHom ι hι p s χ) 2)
    simp only [ConcreteCategory.comp_apply] at e1
    rw [← e1]
    unfold ratSpecRes
    rw [ContinuousCohomology.coeffMap_def (Gc c ≫ pushHom ι hι p s χ),
      cohomologySpecialization_map_id (Gc c ≫ pushHom ι hι p s χ) F₀ hF₀
        (F₀.comp (Gc c ≫ pushHom ι hι p s χ).hom.toContinuousLinearMap) (fun _ ↦ rfl) 2 x]
    exact coeffMap_cohomologySpecialization _ _ (Rc c) (F c) (fun _ ↦ rfl) 2 x
  have key : ratSpecRes ι p s χ U x = ∑ c, ContinuousCohomology.coeffMap (Rc c) 2
      (ratSpecRes ι p s χ U (pushH ι hι p s χ (ContinuousCohomology.coeffMap (Gc c) 2 x))) := by
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
    exact cohomologySpecialization_sum Finset.univ F hF F₀ hF₀ hsum 2 x
  rw [key]
  exact Submodule.sum_mem _ fun c _ ↦ Submodule.subset_span
    (Set.mem_iUnion.2 ⟨γ c, ContinuousCohomology.coeffMap (Gc c) 2 x, rfl⟩)

/-- If the rational regular pairing vanishes identically at level `U`, then so does the pairing
of the specializations of all classes in `H²(Π_v, Λ(1))` with the restricted specializations of
the global classes. -/
theorem cup_ratSpecRes_eq_zero [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) [CompactSpace G] [T2Space G] [CompactSpace G']
    [T2Space G'] (hρ : Continuous ρ) (U : OpenNormalSubgroup (Gamma ρ))
    (h : ∀ d c, ratRegPair ι hι p s χ U d c = 0)
    (x : continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (lambdaRep p s χ))) (c : metroCohomology p s χ) :
    ((dotPairing p s χ U.toSubgroup).res
        (OuterPullback.comap ρ ι)).cup 2 2
      (ratSpecRes ι p s χ U x)
      (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2 (ratSpec p s χ U c)) = 0 := by
  set B := ((dotPairing p s χ U.toSubgroup).res
    (OuterPullback.comap ρ ι)).cup 2 2
  refine (Submodule.span_le (p := LinearMap.ker (B.flip
    (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2 (ratSpec p s χ U c))))).mpr ?_
    (ratSpecRes_mem_span ι hι p s χ hD hρ U x)
  intro y hy
  obtain ⟨γ, d, rfl⟩ := Set.mem_iUnion.mp hy
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply, cup_rightTrans,
    ← inv_inv γ, inv_inv γ⁻¹, rightTrans_resH_ratSpec]
  exact h d _

end Local

section LinearAlgebra

variable {k V W L M : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup L] [Module k L] [AddCommGroup M] [Module k M]

/-- For a pairing `B : V × W → L` into a line with zero right kernel, a subspace `C ≤ W`
orthogonal to a subspace `A ≤ V` has dimension at most the codimension of `A`. -/
theorem finrank_le_finrank_quotient_of_pairing_eq_zero [FiniteDimensional k V]
    (hL : Module.finrank k L = 1) (B : V →ₗ[k] W →ₗ[k] L) (hB : Function.Injective B.flip)
    (A : Submodule k V) (C : Submodule k W) (h : ∀ a ∈ A, ∀ c ∈ C, B a c = 0) :
    Module.finrank k C ≤ Module.finrank k (V ⧸ A) := by
  have : Module.Finite k L := Module.finite_of_finrank_eq_succ hL
  let φ : C →ₗ[k] (V ⧸ A) →ₗ[k] L :=
    { toFun := fun c ↦ A.liftQ (B.flip c) fun a ha ↦ by
        rw [LinearMap.mem_ker, LinearMap.flip_apply]
        exact h a ha c c.2
      map_add' := fun c c' ↦ by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
        simp
      map_smul' := fun r c ↦ by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
        simp }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h0 : B.flip c = 0 := LinearMap.ext fun v ↦ by
      have := LinearMap.congr_fun hc (A.mkQ v)
      simpa [φ] using this
    exact Subtype.ext (hB (h0.trans (map_zero B.flip).symm))
  calc Module.finrank k C ≤ Module.finrank k ((V ⧸ A) →ₗ[k] L) :=
        LinearMap.finrank_le_finrank_of_injective hφ
    _ = Module.finrank k (V ⧸ A) := by rw [Module.finrank_linearMap, hL, mul_one]

/-- The image of a subspace of finite codimension has codimension at most that in the image:
`dim f(M) ≤ dim f(A) + dim M/A`. -/
theorem finrank_range_le_finrank_map_add [FiniteDimensional k V] (f : M →ₗ[k] V)
    (A : Submodule k M) [FiniteDimensional k (M ⧸ A)] :
    Module.finrank k (LinearMap.range f) ≤
      Module.finrank k (A.map f) + Module.finrank k (M ⧸ A) := by
  let P := A.map f
  let ψ : LinearMap.range f →ₗ[k] V ⧸ P := P.mkQ.comp (LinearMap.range f).subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 : Module.finrank k (LinearMap.ker ψ) ≤ Module.finrank k (A.map f) := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [ψ, P] using hx
  have hg : A ≤ LinearMap.ker (P.mkQ.comp f) := fun a ha ↦ by
    simpa using Submodule.mem_map_of_mem ha
  have h3 : LinearMap.range ψ ≤ LinearMap.range (A.liftQ (P.mkQ.comp f) hg) := by
    rintro _ ⟨⟨_, m, rfl⟩, rfl⟩
    exact ⟨A.mkQ m, rfl⟩
  have h4 := Submodule.finrank_mono h3
  have h5 := LinearMap.finrank_range_le (A.liftQ (P.mkQ.comp f) hg)
  omega

end LinearAlgebra

section Counting

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (ι : G' →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ) [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)]

/-- **The counting argument for `eq:pair`** (draft §5, splitglobal.tex l.378–384). At a level
`U` with `d = [Γ : U]`, suppose that the local pairing on `V = H²(Π_v, ℚ_p[Γ/U](1))` has zero
right kernel and values in a line, that the global image in `V` has dimension at least `d`, and
that the spans of the specialized classes have codimension `< d/3`, globally and locally. Then
some rational regular pairing at level `U` is nonzero. -/
theorem exists_ratRegPair_ne_zero_of_finrank [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) [CompactSpace G] [T2Space G] [CompactSpace G']
    [T2Space G'] (hρ : Continuous ρ) (U : OpenNormalSubgroup (Gamma ρ))
    [FiniteDimensional ℚ_[p] (continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup)))]
    (hL1 : Module.finrank ℚ_[p] (continuousCohomology (2 + 2)
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratTwistRep p χ 2))) = 1)
    (hflip : Function.Injective (((dotPairing p s χ U.toSubgroup).res
      (OuterPullback.comap ρ ι)).cup 2 2).flip)
    [FiniteDimensional ℚ_[p] (continuousCohomology 2 (ratPermRep p s χ U.toSubgroup) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U)))]
    (hW : Nat.card (Gamma ρ ⧸ U.toSubgroup) ≤ Module.finrank ℚ_[p]
      (LinearMap.range (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2).hom.toLinearMap))
    (hglob : (Module.finrank ℚ_[p] (continuousCohomology 2 (ratPermRep p s χ U.toSubgroup) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))) : ℝ) <
        1 / 3 * Nat.card (Gamma ρ ⧸ U.toSubgroup))
    (hloc : (Module.finrank ℚ_[p] (continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup)) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))) : ℝ) <
        1 / 3 * Nat.card (Gamma ρ ⧸ U.toSubgroup)) :
    ∃ d c, ratRegPair ι hι p s χ U d c ≠ 0 := by
  by_contra hne
  have h : ∀ d c, ratRegPair ι hι p s χ U d c = 0 := fun d c ↦
    by_contra fun h ↦ hne ⟨d, c, h⟩
  let B := ((dotPairing p s χ U.toSubgroup).res
    (OuterPullback.comap ρ ι)).cup 2 2
  let f := (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2).hom.toLinearMap
  let Aglob := Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))
  let Aloc := Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))
  have horth : ∀ a ∈ Aloc, ∀ b ∈ Aglob.map f, B a b = 0 := by
    intro a ha b hb
    refine (Submodule.span_le (p := LinearMap.ker (B.flip b))).mpr ?_ ha
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
    refine (Submodule.map_le_iff_le_comap.mpr ((Submodule.span_le
      (p := (LinearMap.ker (B (ratSpecRes ι p s χ U x))).comap f)).mpr ?_)) hb
    rintro _ ⟨c, rfl⟩
    change B (ratSpecRes ι p s χ U x) (f (ratSpec p s χ U c)) = 0
    exact cup_ratSpecRes_eq_zero ι hι p s χ hD hρ U h x c
  have hC := finrank_le_finrank_quotient_of_pairing_eq_zero hL1 B hflip Aloc (Aglob.map f) horth
  have hR := finrank_range_le_finrank_map_add f Aglob
  have hC' : Module.finrank ℚ_[p] (Aglob.map f) ≤ Module.finrank ℚ_[p] (continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup)) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))) := hC
  have hR' : Module.finrank ℚ_[p]
      (LinearMap.range (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2).hom.toLinearMap) ≤
      Module.finrank ℚ_[p] (Aglob.map f) + Module.finrank ℚ_[p]
        (continuousCohomology 2 (ratPermRep p s χ U.toSubgroup) ⧸
          Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))) := hR
  have hglob' : 3 * Module.finrank ℚ_[p] (continuousCohomology 2
      (ratPermRep p s χ U.toSubgroup) ⧸ Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))) <
      Nat.card (Gamma ρ ⧸ U.toSubgroup) := by
    exact_mod_cast (by linarith : (3 * Module.finrank ℚ_[p] (continuousCohomology 2
      (ratPermRep p s χ U.toSubgroup) ⧸ Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))) :
        ℝ) < Nat.card (Gamma ρ ⧸ U.toSubgroup))
  have hloc' : 3 * Module.finrank ℚ_[p] (continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup)) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))) <
      Nat.card (Gamma ρ ⧸ U.toSubgroup) := by
    exact_mod_cast (by linarith : (3 * Module.finrank ℚ_[p] (continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup)) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))) : ℝ) <
        Nat.card (Gamma ρ ⧸ U.toSubgroup))
  omega

end Counting

section Approx

open Filter Topology

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

/-- A character `ψ : E → ℤ_p^×` as a `1 × 1` matrix, the twist matrix of `lem:approx` for
`V = ℤ_p(ψ)`. -/
def charMatrix {E : Type} [Group E] (ψ : E →* ℤ_[p]ˣ) : E →* Matrix (Fin 1) (Fin 1) ℤ_[p] :=
  (Matrix.scalar (Fin 1) : ℤ_[p] →+* Matrix (Fin 1) (Fin 1) ℤ_[p]).toMonoidHom.comp
    ((Units.coeHom ℤ_[p]).comp ψ)

/-- The `1 × 1` character matrix of a continuous character is continuous. -/
theorem continuous_charMatrix {E : Type} [Group E] [TopologicalSpace E] {ψ : E →* ℤ_[p]ˣ}
    (hψ : Continuous ψ) : Continuous (charMatrix p ψ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  obtain rfl := Subsingleton.elim i j
  exact (Units.continuous_val.comp hψ).congr fun x ↦ by simp [charMatrix]

/-- Two composable coefficient maps whose composite is the identity compose to the identity on
cohomology. -/
theorem coeffMap_coeffMap_of_comp_eq_id {R E : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {X Y : TopRep R E} (a : X ⟶ Y) (b : Y ⟶ X) (h : a ≫ b = 𝟙 X) (n : ℕ)
    (z : continuousCohomology n X) :
    ContinuousCohomology.coeffMap b n (ContinuousCohomology.coeffMap a n z) = z := by
  have := congrArg (fun F : continuousCohomology n X ⟶ continuousCohomology n X ↦ F z)
    (ContinuousCohomology.coeffMap_comp a b n)
  simp only [h, ContinuousCohomology.coeffMap_id] at this
  exact this.symm

/-- **Cokernels of specializations along retracts**: if the source of `f'` is a retract of the
source of `f` and the targets are isomorphic, compatibly with `f` and `f'`, the quotients of the
cohomology of the targets by the spans of the specialized classes are isomorphic. -/
theorem nonempty_cohomologySpecializationQuotient_equiv {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {X X' : TopRep ℤ_[p] E} {Y Y' : TopRep ℚ_[p] E}
    (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x))
    (f' : X' →SL[algebraMap ℤ_[p] ℚ_[p]] Y') (hf' : ∀ g x, f' (X'.ρ g x) = Y'.ρ g (f' x))
    (a : X ⟶ X') (a' : X' ⟶ X) (ha : a' ≫ a = 𝟙 X') (b : Y ⟶ Y') (b' : Y' ⟶ Y)
    (hb : b ≫ b' = 𝟙 Y) (hb' : b' ≫ b = 𝟙 Y') (hc : ∀ x, f' (a.hom x) = b.hom (f x)) (n : ℕ) :
    Nonempty (CohomologySpecializationQuotient f hf n ≃ₗ[ℚ_[p]]
      CohomologySpecializationQuotient f' hf' n) := by
  let B : continuousCohomology n Y ≃ₗ[ℚ_[p]] continuousCohomology n Y' :=
    { toFun := fun z ↦ ContinuousCohomology.coeffMap b n z
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := fun z ↦ ContinuousCohomology.coeffMap b' n z
      left_inv := coeffMap_coeffMap_of_comp_eq_id b b' hb n
      right_inv := coeffMap_coeffMap_of_comp_eq_id b' b hb' n }
  have hB : ∀ x, B (cohomologySpecialization f hf n x) =
      cohomologySpecialization f' hf' n (ContinuousCohomology.coeffMap a n x) := fun x ↦ by
    have := cohomologySpecialization_map (ContinuousMonoidHom.id E) f hf a b f' hf'
      (fun x ↦ hc x) n x
    rw [← ContinuousCohomology.coeffMap_def, ← ContinuousCohomology.coeffMap_def] at this
    exact this.symm
  refine ⟨Submodule.Quotient.equiv _ _ B ?_⟩
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (hB x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨ContinuousCohomology.coeffMap a' n x, rfl⟩, ?_⟩
    change B _ = _
    rw [hB, coeffMap_coeffMap_of_comp_eq_id a' a ha]

section Compare

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [IsTopologicalGroup (Gamma ρ)] [CompactSpace (Gamma ρ)] (φ : E →ₜ* Gamma ρ) (ψ : E →* ℤ_[p]ˣ)

omit [IsTopologicalGroup G] [TopologicalSpace E] [IsTopologicalGroup E]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The entry of the twist matrix of a character. -/
theorem charMatrix_apply (g : E) (i j : Fin 1) :
    charMatrix p ψ g i j = ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) := by
  obtain rfl := Subsingleton.elim i j
  simp [charMatrix]

/-- A representation on `Λ` by `ψ`-twisted left translation through `φ`, into the `1`-fold twist
of the completed group algebra of `lem:approx`. -/
def toApproxCompleted {X : TopRep.{0} ℤ_[p] E} (e : X ≃L[ℤ_[p]] Lam ρ p)
    (he : ∀ g x, e (X.ρ g x) =
      ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) • (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (φ g) * e x)) :
    X ⟶ Approximation.twist (charMatrix p ψ) (Approximation.completed p φ) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun _ ↦ (e : X →L[ℤ_[p]] Lam ρ p)
      isIntertwining' := fun g ↦ by
        ext x i
        change e (X.ρ g x) = ∑ j : Fin 1, charMatrix p ψ g i j •
          (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (φ g) * e x)
        rw [he, Fin.sum_univ_one, charMatrix_apply] }

/-- The inverse of `toApproxCompleted`. -/
def ofApproxCompleted {X : TopRep.{0} ℤ_[p] E} (e : X ≃L[ℤ_[p]] Lam ρ p)
    (he : ∀ g x, e (X.ρ g x) =
      ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) • (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (φ g) * e x)) :
    Approximation.twist (charMatrix p ψ) (Approximation.completed p φ) ⟶ X :=
  TopRep.ofHom
    { toContinuousLinearMap := (e.symm : Lam ρ p →L[ℤ_[p]] X).comp
        (ContinuousLinearMap.proj (R := ℤ_[p]) (φ := fun _ : Fin 1 ↦ Lam ρ p) 0)
      isIntertwining' := fun g ↦ by
        ext y
        change e.symm ((Approximation.twist (charMatrix p ψ) (Approximation.completed p φ)).ρ g
          y 0) = X.ρ g (e.symm (y 0))
        rw [Approximation.twist_apply, Fin.sum_univ_one, charMatrix_apply]
        refine e.symm_apply_eq.2 ?_
        rw [he]
        exact congrArg (_ • ·) (congrArg (_ * ·) (e.apply_symm_apply (y 0)).symm) }

/-- A representation on `ℚ_p[Γ/U]` by `ψ`-twisted left translation through `φ`, into the
`1`-fold twist of the finite level of `lem:approx`. -/
def toApproxFinite (U : OpenNormalSubgroup (Gamma ρ)) {Y : TopRep.{0} ℚ_[p] E}
    (e : Y ≃L[ℚ_[p]] (Gamma ρ ⧸ U.toSubgroup → ℚ_[p]))
    (he : ∀ g y, e (Y.ρ g y) = algebraMap ℤ_[p] ℚ_[p] ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) •
      fun x ↦ e y ((φ g : Gamma ρ ⧸ U.toSubgroup)⁻¹ * x)) :
    Y ⟶ Approximation.twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp
      (charMatrix p ψ)) (Approximation.finiteLevel p φ U) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun _ ↦
        (e : Y →L[ℚ_[p]] (Gamma ρ ⧸ U.toSubgroup → ℚ_[p]))
      isIntertwining' := fun g ↦ by
        ext y i
        change e (Y.ρ g y) = ∑ j : Fin 1, algebraMap ℤ_[p] ℚ_[p] (charMatrix p ψ g i j) •
          fun x ↦ e y ((φ g : Gamma ρ ⧸ U.toSubgroup)⁻¹ * x)
        rw [he, Fin.sum_univ_one, charMatrix_apply] }

/-- The inverse of `toApproxFinite`. -/
def ofApproxFinite (U : OpenNormalSubgroup (Gamma ρ)) {Y : TopRep.{0} ℚ_[p] E}
    (e : Y ≃L[ℚ_[p]] (Gamma ρ ⧸ U.toSubgroup → ℚ_[p]))
    (he : ∀ g y, e (Y.ρ g y) = algebraMap ℤ_[p] ℚ_[p] ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) •
      fun x ↦ e y ((φ g : Gamma ρ ⧸ U.toSubgroup)⁻¹ * x)) :
    Approximation.twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp
      (charMatrix p ψ)) (Approximation.finiteLevel p φ U) ⟶ Y :=
  TopRep.ofHom
    { toContinuousLinearMap := (e.symm : (Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) →L[ℚ_[p]] Y).comp
        (ContinuousLinearMap.proj (R := ℚ_[p])
          (φ := fun _ : Fin 1 ↦ Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) 0)
      isIntertwining' := fun g ↦ by
        ext y
        change e.symm (∑ j : Fin 1, algebraMap ℤ_[p] ℚ_[p] (charMatrix p ψ g 0 j) •
          fun x ↦ y j ((φ g : Gamma ρ ⧸ U.toSubgroup)⁻¹ * x)) = Y.ρ g (e.symm (y 0))
        apply e.injective
        simp only [he, e.apply_symm_apply, Fin.sum_univ_one, charMatrix_apply]
        exact congrArg (_ • ·) (funext fun x ↦ (congrFun (e.apply_symm_apply (y 0)) _).symm) }

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- **The approximation quotient of a twisted regular specialization**: for representations on
`Λ` and on `ℚ_p[Γ/U]` by `ψ`-twisted left translation through `φ`, and the coefficientwise
specialization between them, the quotient by the span of the specialized classes is the
approximation quotient of `lem:approx` for `V = ℤ_p(ψ)`. -/
theorem nonempty_approximationQuotient_equiv (U : OpenNormalSubgroup (Gamma ρ))
    {X : TopRep.{0} ℤ_[p] E} {Y : TopRep.{0} ℚ_[p] E} (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (eX : X ≃L[ℤ_[p]] Lam ρ p)
    (heX : ∀ g x, eX (X.ρ g x) =
      ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) • (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (φ g) * eX x))
    (eY : Y ≃L[ℚ_[p]] (Gamma ρ ⧸ U.toSubgroup → ℚ_[p]))
    (heY : ∀ g y, eY (Y.ρ g y) = algebraMap ℤ_[p] ℚ_[p] ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) •
      fun x ↦ eY y ((φ g : Gamma ρ ⧸ U.toSubgroup)⁻¹ * x))
    (hc : ∀ x y, eY (f x) y =
      algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (eX x)).coeff y))
    (n : ℕ) :
    Nonempty (CohomologySpecializationQuotient f hf n ≃ₗ[ℚ_[p]]
      ApproximationQuotient φ (charMatrix p ψ) U n) := by
  refine nonempty_cohomologySpecializationQuotient_equiv p f hf
    (Approximation.twistMap (charMatrix p ψ) (Approximation.specialize p φ U))
    (Approximation.twistMap_equivariant (charMatrix p ψ) (Approximation.specialize p φ U)
      (Approximation.specialize_equivariant p φ U))
    (toApproxCompleted p φ ψ eX heX) (ofApproxCompleted p φ ψ eX heX) ?_
    (toApproxFinite p φ ψ U eY heY) (ofApproxFinite p φ ψ U eY heY) ?_ ?_ ?_ n
  · apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    refine ContinuousLinearMap.ext fun z ↦ funext fun i ↦ ?_
    obtain rfl := Subsingleton.elim i 0
    exact eX.apply_symm_apply _
  · apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    exact ContinuousLinearMap.ext fun z ↦ eY.symm_apply_apply z
  · apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    refine ContinuousLinearMap.ext fun z ↦ funext fun i ↦ ?_
    obtain rfl := Subsingleton.elim i 0
    exact eY.apply_symm_apply _
  · intro x
    funext i y
    exact (hc x y).symm

end Compare

/-- **The global approximation quotient** of `lem:approx` for `V = ℤ_p(1)` is the cokernel of
the rational regular specialization `H²(Π, Λ(1)) → H²(Π, ℚ_p[Γ/U](1))`, up to its span. -/
theorem nonempty_ratSpecQuotient_equiv [IsTopologicalGroup (Gamma ρ)] [CompactSpace (Gamma ρ)]
    (hρ : Continuous ρ) (U : OpenNormalSubgroup (Gamma ρ)) :
    Nonempty ((continuousCohomology 2 (ratPermRep p s χ U.toSubgroup) ⧸
        Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))) ≃ₗ[ℚ_[p]]
      ApproximationQuotient
        ⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩
        (charMatrix p (χ.comp (OuterPullback.proj ρ))) U 2) := by
  refine nonempty_approximationQuotient_equiv p
    ⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩
    (χ.comp (OuterPullback.proj ρ)) U (ratSpecCLM p s χ U)
    (ratSpecCLM_equivariant p s χ U) (ContinuousLinearEquiv.refl _ _) ?_
    (ContinuousLinearEquiv.refl _ _) ?_ ?_ 2
  · intro g x
    rfl
  · intro g y
    funext x
    induction x using QuotientGroup.induction_on with
    | H γ => rfl
  · intro x y
    rfl

/-- **`lem:approx` for `Π`** (draft §5, splitglobal.tex l.378–381): along the levels `P^{p^j}`
of a uniform open normal subgroup `P ≤ Γ`, the rational span of the regular specializations of
`H²(Π, Λ(1))` has codimension `o([Γ : P^{p^j}])` in `H²(Π, ℚ_p[Γ/P^{p^j}](1))`. -/
theorem tendsto_finrank_ratSpecQuotient [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [IsTopologicalGroup (Gamma ρ)] (hρ : Continuous ρ)
    (hχ : Continuous χ) (hfin : HasFinitePCohomology p (OuterPullback ρ))
    (P : OpenNormalSubgroup (Gamma ρ)) (hP : IsUniform p P.toSubgroup)
    (L : ℕ → OpenNormalSubgroup (Gamma ρ))
    (hL : ∀ j, (L j).toSubgroup = (powerSubgroup P.toSubgroup (p ^ j)).map P.toSubgroup.subtype) :
    (∀ j, FiniteDimensional ℚ_[p] (continuousCohomology 2 (ratPermRep p s χ (L j).toSubgroup) ⧸
        Submodule.span ℚ_[p] (Set.range (ratSpec p s χ (L j))))) ∧
      Tendsto (fun j ↦ (Module.finrank ℚ_[p]
        (continuousCohomology 2 (ratPermRep p s χ (L j).toSubgroup) ⧸
          Submodule.span ℚ_[p] (Set.range (ratSpec p s χ (L j)))) : ℝ) /
        Nat.card (Gamma ρ ⧸ (L j).toSubgroup)) atTop (𝓝 0) := by
  have := compactSpace_gamma ρ hρ
  have := t2Space_gamma (ρ := ρ) hD
  have := totallyDisconnectedSpace_gamma ρ hD
  have := OuterPullback.compactSpace ρ hD hρ
  have := OuterPullback.t2Space ρ hD
  have := OuterPullback.totallyDisconnectedSpace ρ hD
  have hA : Continuous (charMatrix p (χ.comp (OuterPullback.proj ρ))) :=
    continuous_charMatrix p (hχ.comp (OuterPullback.continuous_proj ρ))
  obtain ⟨h1, h2⟩ := tendsto_approximation_codimension
    ⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩
    (charMatrix p (χ.comp (OuterPullback.proj ρ))) hfin hA P hP L hL 2
  let e := fun j ↦ (nonempty_ratSpecQuotient_equiv p s χ hρ (L j)).some
  refine ⟨fun j ↦ (e j).symm.finiteDimensional, ?_⟩
  simpa only [(e _).finrank_eq] using h2

end Approx

section ApproxLocal

open Filter Topology

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (ι : G' →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ) [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

omit [IsTopologicalGroup G] in
/-- **The local approximation quotient** of `lem:approx` for `V = ℤ_p(1)` and `Π_v → Γ`
(proper image) is the cokernel of the rational regular specialization
`H²(Π_v, Λ(1)) → H²(Π_v, ℚ_p[Γ/U](1))`, up to its span. -/
theorem nonempty_ratSpecResQuotient_equiv [IsTopologicalGroup (Gamma ρ)]
    [CompactSpace (Gamma ρ)] (hρ : Continuous ρ) (U : OpenNormalSubgroup (Gamma ρ)) :
    Nonempty ((continuousCohomology 2
        (TopRep.res (OuterPullback.comap ρ ι)
          (ratPermRep p s χ U.toSubgroup)) ⧸
        Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))) ≃ₗ[ℚ_[p]]
      ApproximationQuotient
        ((⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩ :
          OuterPullback ρ →ₜ* Gamma ρ).comp (OuterPullback.comapHom ρ ι hι))
        (charMatrix p ((χ.comp ι).comp (OuterPullback.proj (ρ.comp ι)))) U 2) := by
  refine nonempty_approximationQuotient_equiv p
    ((⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩ :
      OuterPullback ρ →ₜ* Gamma ρ).comp (OuterPullback.comapHom ρ ι hι))
    ((χ.comp ι).comp (OuterPullback.proj (ρ.comp ι))) U
    (X := TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ))
    (Y := TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup))
    (ratSpecCLM p s χ U) (fun g ↦ ratSpecCLM_equivariant p s χ U (OuterPullback.comap ρ ι g))
    (ContinuousLinearEquiv.refl _ _) ?_ (ContinuousLinearEquiv.refl _ _) ?_ ?_ 2
  · intro g x
    rfl
  · intro g y
    funext x
    induction x using QuotientGroup.induction_on with
    | H γ => rfl
  · intro x y
    rfl

omit [IsTopologicalGroup G] in
include hι in
/-- **`lem:approx` for `Π_v`, with the group ring of `Γ`** (draft §5, splitglobal.tex
l.379–381, "in the latter case still using the group ring of `Γ`"). -/
theorem tendsto_finrank_ratSpecResQuotient [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) [CompactSpace G] [T2Space G] [CompactSpace G']
    [T2Space G'] [TotallyDisconnectedSpace G'] [IsTopologicalGroup (Gamma ρ)]
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hfin : HasFinitePCohomology p (OuterPullback (ρ.comp ι)))
    (P : OpenNormalSubgroup (Gamma ρ)) (hP : IsUniform p P.toSubgroup)
    (L : ℕ → OpenNormalSubgroup (Gamma ρ))
    (hL : ∀ j, (L j).toSubgroup = (powerSubgroup P.toSubgroup (p ^ j)).map P.toSubgroup.subtype) :
    (∀ j, FiniteDimensional ℚ_[p] (continuousCohomology 2
        (TopRep.res (OuterPullback.comap ρ ι)
          (ratPermRep p s χ (L j).toSubgroup)) ⧸
        Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ (L j))))) ∧
      Tendsto (fun j ↦ (Module.finrank ℚ_[p] (continuousCohomology 2
        (TopRep.res (OuterPullback.comap ρ ι)
          (ratPermRep p s χ (L j).toSubgroup)) ⧸
          Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ (L j)))) : ℝ) /
        Nat.card (Gamma ρ ⧸ (L j).toSubgroup)) atTop (𝓝 0) := by
  have := compactSpace_gamma ρ hρ
  have := t2Space_gamma (ρ := ρ) hD
  have := totallyDisconnectedSpace_gamma ρ hD
  have := OuterPullback.compactSpace (ρ.comp ι) hD (hρ.comp hι)
  have := OuterPullback.t2Space (ρ.comp ι) hD
  have := OuterPullback.totallyDisconnectedSpace (ρ.comp ι) hD
  have hA : Continuous (charMatrix p ((χ.comp ι).comp (OuterPullback.proj (ρ.comp ι)))) :=
    continuous_charMatrix p ((hχ.comp hι).comp (OuterPullback.continuous_proj (ρ.comp ι)))
  obtain ⟨h1, h2⟩ := tendsto_approximation_codimension
    ((⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩ :
      OuterPullback ρ →ₜ* Gamma ρ).comp (OuterPullback.comapHom ρ ι hι))
    (charMatrix p ((χ.comp ι).comp (OuterPullback.proj (ρ.comp ι)))) hfin hA P hP L hL 2
  let e := fun j ↦ (nonempty_ratSpecResQuotient_equiv ι hι p s χ hρ (L j)).some
  refine ⟨fun j ↦ (e j).symm.finiteDimensional, ?_⟩
  simpa only [(e _).finrank_eq] using h2

end ApproxLocal

section Origin

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime]

open scoped Classical in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The action of `λ ∈ Λ` on the basis vector at the origin of `ℤ_p[Γ/U]` is the image of `λ` in
`ℤ_p[Γ/U]`. -/
theorem lamAct_single_one_apply (U : OpenNormalSubgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ U.toSubgroup)]
    (μ : Lam ρ p)
    (x : Gamma ρ ⧸ U.toSubgroup) :
    lamAct p U le_rfl μ (Pi.single 1 1) x =
      (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U μ).coeff x := by
  let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  rw [lamAct_apply_apply, Finset.sum_apply, Finset.sum_eq_single x]
  · induction x using QuotientGroup.induction_on with
    | H γ =>
      rw [Pi.smul_apply, quotPermAction_mk]
      have : γ⁻¹ • (γ : Gamma ρ ⧸ U.toSubgroup) = 1 := by
        change ((γ⁻¹ * γ : Gamma ρ) : Gamma ρ ⧸ U.toSubgroup) = 1
        rw [inv_mul_cancel, QuotientGroup.mk_one]
      rw [this, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro g _ hg
    induction g using QuotientGroup.induction_on with
    | H γ =>
      induction x using QuotientGroup.induction_on with
      | H y =>
        rw [Pi.smul_apply, quotPermAction_mk, Pi.single_eq_of_ne, smul_zero]
        intro h
        apply hg
        change ((γ⁻¹ * y : Gamma ρ) : Gamma ρ ⧸ U.toSubgroup) = ((1 : Gamma ρ) : _) at h
        rw [QuotientGroup.eq, mul_one] at h
        exact QuotientGroup.eq.mpr (by simpa using U.toSubgroup.inv_mem h)
  · intro h
    exact absurd (Finset.mem_univ x) h

end Origin

section Maps

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (ι : G' →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ) [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)]

/-- `ℤ_p[Γ/H](1) → ℚ_p[Γ/H](1)`, `φ ↦ φ` with values in `ℚ_p`. -/
def ratPermCLM (H : Subgroup (Gamma ρ)) :
    twistPermRep p s χ H →SL[algebraMap ℤ_[p] ℚ_[p]] ratPermRep p s χ H where
  toFun φ x := algebraMap ℤ_[p] ℚ_[p] ((φ : Gamma ρ ⧸ H → ℤ_[p]) x)
  map_add' _ _ := funext fun _ ↦ map_add (algebraMap ℤ_[p] ℚ_[p]) _ _
  map_smul' _ _ := funext fun _ ↦ map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _
  cont := continuous_pi fun x ↦ continuous_subtype_val.comp (continuous_apply x)

omit [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The values of `ratPermCLM`. -/
theorem ratPermCLM_apply (H : Subgroup (Gamma ρ)) (φ : Gamma ρ ⧸ H → ℤ_[p])
    (x : Gamma ρ ⧸ H) :
    ratPermCLM p s χ H φ x = algebraMap ℤ_[p] ℚ_[p] (φ x) :=
  rfl

omit [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- `ratPermCLM` is equivariant. -/
theorem ratPermCLM_equivariant (H : Subgroup (Gamma ρ)) (g : OuterPullback ρ)
    (φ : twistPermRep p s χ H) :
    ratPermCLM p s χ H ((twistPermRep p s χ H).ρ g φ) =
      (ratPermRep p s χ H).ρ g (ratPermCLM p s χ H φ) := by
  funext x
  change algebraMap ℤ_[p] ℚ_[p] (((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) *
      (φ : Gamma ρ ⧸ H → ℤ_[p]) ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x)) =
    ((ratChar p χ (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) *
      algebraMap ℤ_[p] ℚ_[p] ((φ : Gamma ρ ⧸ H → ℤ_[p]) ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x))
  rw [map_mul]
  rfl

/-- `ℤ_p(χ²) → ℚ_p(χ²)` on `Π_v`, with the target restricted from `Π`. -/
def ratTwistCLM :
    intTwistRep (ρ.comp ι) p (χ.comp ι) 2 →SL[algebraMap ℤ_[p] ℚ_[p]]
      TopRep.res (OuterPullback.comap ρ ι) (ratTwistRep p χ 2) where
  toFun x := algebraMap ℤ_[p] ℚ_[p] (x : ℤ_[p])
  map_add' _ _ := map_add (algebraMap ℤ_[p] ℚ_[p]) _ _
  map_smul' _ _ := map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _
  cont := continuous_subtype_val

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace G']
  [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
/-- `ratTwistCLM` is equivariant. -/
theorem ratTwistCLM_equivariant (g : OuterPullback (ρ.comp ι))
    (x : intTwistRep (ρ.comp ι) p (χ.comp ι) 2) :
    ratTwistCLM ι p χ ((intTwistRep (ρ.comp ι) p (χ.comp ι) 2).ρ g x) =
      (TopRep.res (OuterPullback.comap ρ ι) (ratTwistRep p χ 2)).ρ g (ratTwistCLM ι p χ x) := by
  change algebraMap ℤ_[p] ℚ_[p] ((((χ.comp ι) ^ 2) (OuterPullback.proj (ρ.comp ι) g) : ℤ_[p]ˣ) *
      (x : ℤ_[p])) =
    (((ratChar p χ ^ 2) (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℚ_[p]ˣ) : ℚ_[p]) *
      algebraMap ℤ_[p] ℚ_[p] (x : ℤ_[p])
  rw [map_mul]
  rfl

open scoped Classical in
/-- **The push-forward** `ℤ_p[Γ_v/U_v](1) → ℚ_p[Γ/U](1)` along the injection `Γ_v/U_v → Γ/U`,
`φ ↦ (x ↦ ∑_{α ↦ x} φ(α))`, a map of representations of `Π_v`. -/
def pushRat (U : OpenNormalSubgroup (Gamma ρ)) :
    twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U).toSubgroup
      →SL[algebraMap ℤ_[p] ℚ_[p]]
      TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup) :=
  letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
  { toFun := fun φ x ↦ ∑ α, if gammaComapQuot ρ ι U α = x then
        algebraMap ℤ_[p] ℚ_[p]
          ((φ : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup → ℤ_[p]) α) else 0
    map_add' := fun φ ψ ↦ funext fun x ↦ by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      split_ifs
      · exact map_add _ _ _
      · exact (add_zero 0).symm
    map_smul' := fun r φ ↦ funext fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      split_ifs
      · exact map_mul _ _ _
      · exact (mul_zero _).symm
    cont := continuous_pi fun x ↦ continuous_finsetSum _ fun α _ ↦ by
      split_ifs
      · exact continuous_subtype_val.comp (continuous_apply α)
      · exact continuous_const }

open scoped Classical in
omit [IsTopologicalGroup G] [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The values of `pushRat`. -/
theorem pushRat_apply (U : OpenNormalSubgroup (Gamma ρ))
    (φ : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup → ℤ_[p])
    (x : Gamma ρ ⧸ U.toSubgroup) :
    letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
    pushRat ι hι p s χ U φ x = ∑ α, if gammaComapQuot ρ ι U α = x then
      algebraMap ℤ_[p] ℚ_[p] (φ α) else 0 :=
  rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- `pushRat` is equivariant. -/
theorem pushRat_equivariant (U : OpenNormalSubgroup (Gamma ρ)) (g : OuterPullback (ρ.comp ι))
    (φ : twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U).toSubgroup) :
    pushRat ι hι p s χ U
        ((twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U).toSubgroup).ρ g φ) =
      (TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup)).ρ g
        (pushRat ι hι p s χ U φ) := by
  classical
  let _ := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
  funext x
  set γ := AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g
  set c := ((χ (ι (OuterPullback.proj (ρ.comp ι) g)) : ℤ_[p]ˣ) : ℤ_[p])
  change (∑ α, if gammaComapQuot ρ ι U α = x then algebraMap ℤ_[p] ℚ_[p]
      (c * (φ : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup → ℤ_[p]) (γ⁻¹ • α))
      else 0) =
    ((ratChar p χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℚ_[p]ˣ) : ℚ_[p]) *
      ∑ α, if gammaComapQuot ρ ι U α =
        (AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι g))⁻¹ • x then
          algebraMap ℤ_[p] ℚ_[p]
            ((φ : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup → ℤ_[p]) α) else 0
  rw [← gammaComap_toGammaHom ι s hι g, Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm γ⁻¹) _ _ fun α ↦ ?_
  rw [MulAction.toPerm_apply, gammaComapQuot_smul, map_inv]
  simp only [γ, smul_left_cancel_iff]
  split_ifs
  · rw [map_mul]
    rfl
  · exact (mul_zero _).symm

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
/-- The dot products correspond: `ratTwistCLM ∘ dotLevel = dotPairing ∘ (pushRat, ratPermCLM)`. -/
theorem ratTwistCLM_dotLevel (U : OpenNormalSubgroup (Gamma ρ))
    (φ : twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U).toSubgroup)
    (ψ : twistPermRep p s χ U.toSubgroup) :
    ratTwistCLM ι p χ ((dotLevel ι hι p s χ U 1).bil φ ψ) =
      ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι)).bil
        (pushRat ι hι p s χ U φ) (ratPermCLM p s χ U.toSubgroup ψ) := by
  classical
  let _ := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
  let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  change algebraMap ℤ_[p] ℚ_[p] (∑ α, (φ : Gamma (ρ.comp ι) ⧸ _ → ℤ_[p]) α *
      (ψ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) (gammaComapQuot ρ ι U α * 1)) =
    ∑ x, (∑ α, if gammaComapQuot ρ ι U α = x then
      algebraMap ℤ_[p] ℚ_[p] ((φ : Gamma (ρ.comp ι) ⧸ _ → ℤ_[p]) α) else 0) *
        algebraMap ℤ_[p] ℚ_[p] ((ψ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) x)
  simp only [map_sum, map_mul, mul_one, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp

open scoped Classical in
omit [IsTopologicalGroup G] in
/-- The regular specialization followed by `ℤ_p → ℚ_p` is the rational regular
specialization. -/
theorem ratPermCLM_specH (U : OpenNormalSubgroup (Gamma ρ)) (μ : lambdaRep p s χ) :
    ratPermCLM p s χ U.toSubgroup (specH p s χ (H := U.toSubgroup) U le_rfl (Pi.single 1 1) μ) =
      ratSpecCLM p s χ U μ := by
  funext x
  rw [ratPermCLM_apply, ratSpecCLM_apply]
  exact congrArg _ (lamAct_single_one_apply p U μ x)

open scoped Classical in
omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
/-- The local regular specialization pushed forward to `Γ/U` is the rational regular
specialization of the push-forward of measures. -/
theorem pushRat_specH (U : OpenNormalSubgroup (Gamma ρ))
    (μ : lambdaRep p (s.comap ι hι) (χ.comp ι)) :
    pushRat ι hι p s χ U (specH p (s.comap ι hι) (χ.comp ι)
        (H := (gammaComapONS ρ ι U).toSubgroup) (gammaComapONS ρ ι U) le_rfl
        (Pi.single 1 1) μ) =
      ratSpecCLM p s χ U (pushHom ι hι p s χ μ) := by
  let _ := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
  funext x
  rw [pushRat_apply, ratSpecCLM_apply]
  change _ = algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
    (completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι) (continuous_gammaComap ρ ι)
      (μ : Lam (ρ.comp ι) p))).coeff x)
  rw [completedGroupAlgebra.proj_map, MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finsupp.single_apply, apply_ite (algebraMap ℤ_[p] ℚ_[p]), map_zero]
  exact if_congr Iff.rfl
    (congrArg _ (lamAct_single_one_apply p (gammaComapONS ρ ι U) (μ : Lam (ρ.comp ι) p) α)) rfl

open scoped Classical in
/-- **The integral regular pairing with rational coefficients**: under `ℤ_p(2) → ℚ_p(2)`, the cup
product for `dotLevel … U 1` of the regular specializations of `d` and of the restriction of `c`
is the rational regular pairing `ratRegPair U d c`. -/
theorem cohomologySpecialization_cup_specH (U : OpenNormalSubgroup (Gamma ρ))
    (d : metroCohomology p (s.comap ι hι) (χ.comp ι)) (c : metroCohomology p s χ) :
    cohomologySpecialization (ratTwistCLM ι p χ) (ratTwistCLM_equivariant ι p χ) (2 + 2)
      ((dotLevel ι hι p s χ U 1).cup 2 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (specH p (s.comap ι hι) (χ.comp ι) (H := (gammaComapONS ρ ι U).toSubgroup)
            (gammaComapONS ρ ι U) le_rfl (Pi.single 1 1)) 2 d)
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (𝟙 _) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _)
            (specH p s χ (H := U.toSubgroup) U le_rfl (Pi.single 1 1)) 2 c))) =
      ratRegPair ι hι p s χ U d c := by
  rw [cohomologySpecialization_cup (dotLevel ι hι p s χ U 1)
    ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι))
    (pushRat ι hι p s χ U) (ratPermCLM p s χ U.toSubgroup) (ratTwistCLM ι p χ)
    (ratTwistCLM_dotLevel ι hι p s χ U) (pushRat_equivariant ι hι p s χ U)
    (fun g x ↦ ratPermCLM_equivariant p s χ U.toSubgroup (OuterPullback.comap ρ ι g) x)
    (ratTwistCLM_equivariant ι p χ)]
  unfold ratRegPair
  refine congrArg₂
    (fun a b ↦ ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι)).cup 2 2 a b) ?_ ?_
  · let f : lambdaRep p (s.comap ι hι) (χ.comp ι) →SL[algebraMap ℤ_[p] ℚ_[p]]
        TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup) :=
      (ratSpecCLM p s χ U : TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ)
        →SL[algebraMap ℤ_[p] ℚ_[p]] TopRep.res (OuterPullback.comap ρ ι)
          (ratPermRep p s χ U.toSubgroup)).comp (pushHom ι hι p s χ).hom.toContinuousLinearMap
    refine (cohomologySpecialization_map_id _ _ _ f
      (fun μ ↦ pushRat_specH ι hι p s χ U μ) 2 d).trans ?_
    exact (cohomologySpecialization_map_id (pushHom ι hι p s χ) _
      (fun g ↦ ratSpecCLM_equivariant p s χ U (OuterPullback.comap ρ ι g)) f
      (fun μ ↦ rfl) 2 d).symm
  · refine (cohomologySpecialization_map (OuterPullback.comapHom ρ ι hι)
      (ratPermCLM p s χ U.toSubgroup) (ratPermCLM_equivariant p s χ U.toSubgroup) (𝟙 _) (𝟙 _)
      (ratPermCLM p s χ U.toSubgroup)
      (fun g x ↦ ratPermCLM_equivariant p s χ U.toSubgroup (OuterPullback.comap ρ ι g) x)
      (fun _ ↦ rfl) 2 _).trans ?_
    exact congrArg _ (cohomologySpecialization_map_id _ _ _ (ratSpecCLM p s χ U)
      (fun μ ↦ ratPermCLM_specH p s χ U μ) 2 c)

end Maps

section Assembly

open Filter Topology

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]

omit [NumberField K] [CharZero F] [Fact p.Prime] in
/-- `Δ = GeomProP K F p` is topologically finitely generated, as a quotient of `Δ_X`
(`Standard.exists_finite_topologicalClosure_closure_eq_ker`, SGA 1). -/
theorem isTopologicallyFinitelyGenerated_geomProP_of_curve [CharZero K]
    (hF : IsCurveFunctionField K F) : IsTopologicallyFinitelyGenerated (GeomProP K F p) := by
  refine isTopologicallyFinitelyGenerated_geomProP K F p ?_
  obtain ⟨T, hT, hTΔ⟩ := Standard.exists_finite_topologicalClosure_closure_eq_ker hF
  have hTker : T ⊆ (pi1Res K F).ker := fun x hx ↦
    hTΔ ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  refine (hT.preimage Subtype.val_injective.injOn).isTopologicallyFinitelyGenerated ?_
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have himage : Subtype.val '' (Subtype.val ⁻¹' T : Set (pi1Res K F).ker) = T := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hTker]
  have hmap : ((Subgroup.closure (Subtype.val ⁻¹' T : Set (pi1Res K F).ker)).map
      (pi1Res K F).ker.subtype : Set (Pi1 K F)) = Subgroup.closure T := by
    rw [MonoidHom.map_closure, Subgroup.coe_subtype, himage]
  change x ∈ closure (Subgroup.closure (Subtype.val ⁻¹' T : Set (pi1Res K F).ker) :
    Set (pi1Res K F).ker)
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have h2 : Subtype.val '' (Subgroup.closure (Subtype.val ⁻¹' T : Set (pi1Res K F).ker) :
      Set (pi1Res K F).ker) = (Subgroup.closure T : Set (Pi1 K F)) := by
    rw [← hmap, Subgroup.coe_map]
    rfl
  have hx : (x : Pi1 K F) ∈ closure (Subgroup.closure T : Set (Pi1 K F)) := by
    rw [← Subgroup.topologicalClosure_coe, hTΔ]
    exact x.2
  convert hx using 2

/-- **The uniform subgroup `P = p^u T ⋊ H` and its levels** (draft §5, splitglobal.tex
l.297–311): there is a uniform open normal subgroup `P ≤ Γ` whose levels `P^{p^j}` are of the
form `p^n T ⋊ H'` (`PartI.affineLevel`) for open subgroups `H'` of `G = im(G → Aut T)`. -/
theorem exists_uniform_affineLevels {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {ρ : G →* ContinuousOut (GeomProP K F p)} (hF : IsCurveFunctionField K F) (hp : Odd p)
    (hρ : Continuous ρ) [IsTopologicalGroup (Gamma ρ)] :
    ∃ (P : OpenNormalSubgroup (Gamma ρ)) (L : ℕ → OpenNormalSubgroup (Gamma ρ)) (n : ℕ → ℕ)
      (H : ℕ → Subgroup (tateImage ρ)), IsUniform p P.toSubgroup ∧
      (∀ j, (L j).toSubgroup = (powerSubgroup P.toSubgroup (p ^ j)).map P.toSubgroup.subtype) ∧
      ∀ j, IsOpen (H j : Set (tateImage ρ)) ∧
        (L j).toSubgroup = PartI.affineLevel (tateImageAction ρ) (p ^ n j) (H j) := by
  have hpp := (Fact.out : p.Prime)
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hp
  have := compactSpace_gamma ρ hρ
  have := compactSpace_topologicalAbelianization (GeomProP K F p)
  have hD := isTopologicallyFinitelyGenerated_geomProP_of_curve (K := K) (F := F) p hF
  have hT (n : ℕ) : IsOpen (powSubgroup (GeomTate K F p) (p ^ n) : Set (GeomTate K F p)) :=
    isOpen_powSubgroup_topologicalAbelianization hD (pow_ne_zero _ hpp.ne_zero)
  have : IsClosed ((commutator (GeomProP K F p)).topologicalClosure : Set (GeomProP K F p)) :=
    Subgroup.isClosed_topologicalClosure _
  have hA : TauCeti.IsProP p (GeomTate K F p) :=
    (isProP_geomProP K F p).quotient _
  obtain ⟨c⟩ := PartI.UniformLevels.exists_addEquiv_pi_padicInt hA
    (isTopologicallyFinitelyGenerated_topologicalAbelianization hD)
    (index_powRange_geomTate K F hF p)
  exact PartI.UniformLevels.exists_uniform_affineLevels_of_coord c hp2 hT

omit [CharZero F] in
/-- **`eq:index` against the bound `eq:pt`** (draft §5, splitglobal.tex l.311–312 and
l.348–352, 378): `d = [Γ : p^n T ⋊ H] = p^{2gn} [G : H]` is at most
`(1 + (g − 1) p^{2gn}) [G : H] [k : ℚ_p]` for `g ≥ 2`. -/
theorem index_affineLevel_le {G : Type} [Group G] {ρ : G →* ContinuousOut (GeomProP K F p)}
    (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (n : ℕ) (H : Subgroup (tateImage ρ)) :
    (PartI.affineLevel (tateImageAction ρ) (p ^ n) H).index ≤
      (1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index * Module.finrank ℚ_[p] k := by
  rw [PartI.index_affineLevel, PartI.index_powRange_geomTate K F hF p n]
  have hk : 1 ≤ Module.finrank ℚ_[p] k := Module.finrank_pos
  have h1 : p ^ (2 * genus K F * n) ≤ 1 + (genus K F - 1) * p ^ (2 * genus K F * n) := by
    have : 1 ≤ genus K F - 1 := by omega
    nlinarith [Nat.zero_le (p ^ (2 * genus K F * n))]
  calc p ^ (2 * genus K F * n) * H.index
      ≤ (1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index := Nat.mul_le_mul_right _ h1
    _ ≤ (1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index * Module.finrank ℚ_[p] k :=
      Nat.le_mul_of_pos_right _ hk

variable {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k) (s : AbelianSplitting ρ)
  (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ)

/-- The map `G_k → G_K → G_{K,S}` (`localGalHom` of P4). -/
abbrev localGalSHom : Field.absoluteGaloisGroup k →* PartI.GalS K (Kbar K F) (S : Set ℕ) :=
  (galSHom (K := K) (F := F) S).comp (Standard.decompHom ι).toMonoidHom

omit [NumberField K] [CharZero F] [Fact p.Prime] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] in
/-- The map `G_k → G_{K,S}` is continuous. -/
theorem continuous_localGalSHom : Continuous (localGalSHom (K := K) (F := F) S k ι) :=
  (Standard.galSMk (S : Set ℕ)).continuous.comp (Standard.decompHom ι).continuous

/-- P3 at a subgroup equal to `p^n T ⋊ H`. -/
theorem le_finrank_range_resH (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom (K := K) (F := F) S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom (K := K) (F := F) S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (n : ℕ) (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ)))
    (Q : Subgroup (Gamma ρ)) (hQ : Q = PartI.affineLevel (tateImageAction ρ) (p ^ n) H)
    (hQo : IsOpen (Q : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ Q)] :
    (1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index * Module.finrank ℚ_[p] k ≤
      Module.finrank ℚ_[p] (LinearMap.range
        (resH (localGalSHom (K := K) (F := F) S k ι)
          (continuous_localGalSHom S k ι) p (ratPermRep p s χ Q) 2).hom.toLinearMap) := by
  subst hQ
  exact globalImage_finrank_ge S p k ι hF hg hp hpS s χ hρ hχ hπ hcyc hk n H hH hQo

/-- **`eq:pair` with rational coefficients** (draft §5, splitglobal.tex l.378–410). In the
setting of P3, there are an open normal `U ≤ Γ`, `c ∈ H²(Π, Λ(1))` and `d ∈ H²(Π_v, Λ_v(1))`
whose rational regular pairing at level `U` is nonzero.

Take `U = P_j` for the uniform `P = p^u T ⋊ H`. By P3 and `eq:index` the global image in
`V = H²(Π_v, ℚ_p[Γ/U](1))` has dimension at least `d_j = [Γ : U]`. By `lem:approx`, globally
and locally, the spans of the specialized integral classes have codimension `< d_j/3` for large
`j`. If all regular pairings vanished, the orbit decomposition and the invariance of the dot
product would make the two spans orthogonal for the perfect pairing of P2, so the image of the
global span would have dimension at most the codimension of the local span. -/
theorem exists_ratRegPair_ne_zero (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom (K := K) (F := F) S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom (K := K) (F := F) S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    [∀ U : OpenNormalSubgroup (Gamma (ρ.comp (localGalSHom (K := K) (F := F) S k ι))),
      Finite (Gamma (ρ.comp (localGalSHom (K := K) (F := F) S k ι)) ⧸ U.toSubgroup)]
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] :
    ∃ (U : OpenNormalSubgroup (Gamma ρ)) (c : metroCohomology p s χ)
      (d : metroCohomology p (s.comap (localGalSHom (K := K) (F := F) S k ι)
        (continuous_localGalSHom S k ι))
        (χ.comp (localGalSHom (K := K) (F := F) S k ι))),
      ratRegPair (ρ := ρ) (localGalSHom (K := K) (F := F) S k ι)
        (continuous_localGalSHom S k ι) p s χ U d c ≠
        0 := by
  classical
  have hιv := continuous_localGalSHom S k ι
  have hD := isTopologicallyFinitelyGenerated_geomProP_of_curve (K := K) (F := F) p hF
  have : TotallyDisconnectedSpace Gal(Kbar K F/K) :=
    inferInstanceAs (TotallyDisconnectedSpace (InfiniteGalois.profiniteGalGrp K (Kbar K F)))
  have : IsClosed (PartI.ramKernel K (Kbar K F) (S : Set ℕ) : Set Gal(Kbar K F/K)) :=
    Subgroup.isClosed_topologicalClosure _
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have := isTopologicalGroup_gamma ρ hD
  have hU := exists_uniform_affineLevels p hF hp hρ
  obtain ⟨P, L, n, H, hPLH⟩ := hU
  have hP := hPLH.1
  have hL := hPLH.2.1
  have hLH := hPLH.2.2
  have hfin1 := hasFinitePCohomology_outerPullback_galS S p hF hg hp hpS hρ
  have hfin2 := hasFinitePCohomology_outerPullback_local (ρ := ρ.comp (localGalSHom S k ι)) p k
    hF hg (hρ.comp hιv)
  have hGl := tendsto_finrank_ratSpecQuotient p s χ hD hρ hχ hfin1 P hP L hL
  have : IsTopologicalGroup (Field.absoluteGaloisGroup k) := inferInstance
  have hLo := tendsto_finrank_ratSpecResQuotient (G' := Field.absoluteGaloisGroup k) (ρ := ρ)
    (localGalSHom (K := K) (F := F) S k ι) hιv p s χ hD hρ hχ hfin2 P hP L hL
  obtain ⟨hfinG, htG⟩ := hGl
  obtain ⟨hfinL, htL⟩ := hLo
  have hev := (htG.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and
    (htL.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  refine hev.exists.elim fun j hj ↦ ?_
  have hjG := hj.1
  have hjL := hj.2
  have hHj := (hLH j).1
  have hUj := (hLH j).2
  have hP2 := localPairing_perfect p s χ (galSHom S) p k ι hF (by omega) hρ hχ hπ hcyc
    (L j).toSubgroup (L j).isOpen
  have hVfin := hP2.1
  have hL1 := hP2.2.1
  have hflip := hP2.2.2.2
  have hW := le_finrank_range_resH S p k ι s χ hF hg hp hpS hρ hχ hπ hcyc hk (n j) (H j) hHj
    (L j).toSubgroup hUj (L j).isOpen
  have hidx := index_affineLevel_le (ρ := ρ) p k hF hg (n j) (H j)
  rw [← hUj] at hidx
  have hd : (0 : ℝ) < Nat.card (Gamma ρ ⧸ (L j).toSubgroup) := by exact_mod_cast Nat.card_pos
  rw [div_lt_iff₀ hd] at hjG hjL
  have := hfinG j
  have := hVfin
  have hex := exists_ratRegPair_ne_zero_of_finrank (localGalSHom S k ι) hιv p s χ hD hρ
    (L j) hL1 hflip (hidx.trans hW) hjG hjL
  refine hex.elim fun d hd ↦ hd.elim fun c h ↦ ?_
  exact ⟨L j, c, d, h⟩

end Assembly

end SectionConjecture

end
