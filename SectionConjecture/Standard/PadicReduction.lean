import SectionConjecture.Standard.PermutationModule
import TauCeti.NumberTheory.Padics.InverseLimit
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars

/-!
# Reduction of continuous cohomology modulo powers of a prime

The coefficient maps in the inverse limit in draft §5, `splitglobal.tex` lines 124–159.
The reductions on cochains commute with the pushforward on permutation modules.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory ContRepresentation TauCeti.ContCohomology

variable {p : ℕ} [Fact p.Prime]

/-- Compatible residues at consecutive levels lift to a single `p`-adic integer. -/
theorem exists_padicInt_of_cast_succ (x : ∀ n : ℕ, ZMod (p ^ n))
    (hx : ∀ n, ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) _ (x (n + 1)) = x n) :
    ∃ a : ℤ_[p], ∀ n, PadicInt.toZModPow n a = x n := by
  have h : x ∈ PadicInt.inverseLimit p := by
    refine PadicInt.mem_inverseLimit_iff.mpr ?_
    intro m n hmn
    change ZMod.castHom (pow_dvd_pow p hmn) _ (x n) = x m
    induction n, hmn using Nat.le_induction with
    | base => exact ZMod.cast_id _ _
    | succ k h ih =>
      have hc := DFunLike.congr_fun
        (ZMod.castHom_comp (pow_dvd_pow p h) (pow_dvd_pow p (Nat.le_succ k))) (x (k + 1))
      rw [RingHom.comp_apply, hx, ih] at hc
      exact hc.symm
  obtain ⟨a, ha⟩ := (PadicInt.inverseLimitRingEquiv p).surjective ⟨x, h⟩
  exact ⟨a, fun n ↦ congrArg (fun z : PadicInt.inverseLimit p ↦ z.1 n) ha⟩

/-- Continuity with values in `ℤ_p` can be tested after reduction at every finite level. -/
theorem continuous_padicInt_of_residues {T : Type*} [TopologicalSpace T] (f : T → ℤ_[p])
    (hf : ∀ n, Continuous (fun x ↦ PadicInt.toZModPow n (f x))) : Continuous f := by
  apply (PadicInt.inverseLimitHomeomorph p).isEmbedding.continuous_iff.mpr
  exact (continuous_pi hf).subtype_mk _

private def padicReductionCLM (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ℤ_[p] →L[ℤ] ZMod (p ^ n) :=
  ⟨(PadicInt.toZModPow n).toAddMonoidHom.toIntLinearMap, PadicInt.continuous_toZModPow n⟩

variable (G : Type) [Group G]

/-- Reduction of a trivial `p`-adic representation modulo `p^n`. -/
def trivialReduction (p : ℕ) [Fact p.Prime] (n : ℕ) :
    TopRep.restrictScalarsInt.obj (trivialRep ℤ_[p] ℤ_[p] G) ⟶
      trivialRep ℤ (ZMod (p ^ n)) G :=
  TopRep.ofHom
    { toContinuousLinearMap := padicReductionCLM p n
      isIntertwining' := fun _ ↦ by ext; rfl }

variable {G} [TopologicalSpace G] [IsTopologicalGroup G] (U : Subgroup G)

/-- Pointwise reduction of the permutation representation modulo `p^n`. -/
def permReduction (p : ℕ) [Fact p.Prime] (n : ℕ) :
    TopRep.restrictScalarsInt.obj (permRep ℤ_[p] ℤ_[p] U) ⟶
      permRep ℤ (ZMod (p ^ n)) U :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun x ↦
        (padicReductionCLM p n).comp (ContinuousLinearMap.proj x)
      isIntertwining' := fun _ ↦ by ext; rfl }

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The pushforward on permutation coefficients commutes with reduction. -/
theorem permReduction_sum [U.FiniteIndex] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    permReduction U p n ≫ permRep.sum U =
      TopRep.restrictScalarsInt.map (permRep.sum U) ≫ trivialReduction G p n := by
  let _ := Fintype.ofFinite (G ⧸ U)
  ext a
  change G ⧸ U → ℤ_[p] at a
  change (∑ x : G ⧸ U, ContinuousLinearMap.proj x : (G ⧸ U → ZMod (p ^ n)) →L[ℤ]
      ZMod (p ^ n)) (fun x ↦ PadicInt.toZModPow n (a x)) =
    PadicInt.toZModPow n ((∑ x : G ⧸ U, ContinuousLinearMap.proj x :
      (G ⧸ U → ℤ_[p]) →L[ℤ_[p]] ℤ_[p]) a)
  simp only [sum_apply, ContinuousLinearMap.proj_apply, map_sum]

open TauCeti.ContinuousCohomology (coeffMap)

/-- Reduction on cohomology through the additive form of a `p`-adic representation. -/
def reduceCohomology {X : TopRep ℤ_[p] G} {Y : TopRep ℤ G}
    (π : TopRep.restrictScalarsInt.obj X ⟶ Y) (k : ℕ) :
    continuousCohomology k X →+ continuousCohomology k Y :=
  (coeffMap π k).hom.toLinearMap.toAddMonoidHom.comp (restrictScalarsIntEquiv X k).symm.toAddMonoidHom

/-- A square of coefficients over a group homomorphism induces a square on cohomology,
even when the top row is `p`-adic and the bottom row has integral scalars. -/
theorem reduceCohomology_natural {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep ℤ_[p] G} {X' : TopRep ℤ_[p] H} {Y : TopRep ℤ G} {Y' : TopRep ℤ H}
    (π : TopRep.restrictScalarsInt.obj X ⟶ Y) (π' : TopRep.restrictScalarsInt.obj X' ⟶ Y')
    (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ X') (g : TopRep.res (φ : H →* G) Y ⟶ Y')
    (h : (TopRep.resFunctor (φ : H →* G)).map π ≫ g =
      TopRep.resRestrictScalarsIntMap (φ : H →* G) f ≫ π')
    (k : ℕ) (x : continuousCohomology k X) :
    ContinuousCohomology.map φ g k (reduceCohomology π k x) =
      reduceCohomology π' k (ContinuousCohomology.map φ f k x) := by
  obtain ⟨y, rfl⟩ := (restrictScalarsIntEquiv X k).surjective x
  let f' := TopRep.resRestrictScalarsIntMap (φ : H →* G) f
  have hn : ContinuousCohomology.map φ f k (restrictScalarsIntEquiv X k y) =
      restrictScalarsIntEquiv X' k (ContinuousCohomology.map φ f' k y) :=
    (ConcreteCategory.congr_hom (map_comp_restrictScalarsIntIso_hom_of_hom φ f k) y).symm
  rw [hn]
  simp only [reduceCohomology, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  exact (ConcreteCategory.congr_hom
    (TauCeti.ContinuousCohomology.map_comp_coeffMap φ f' g π π' h k) y).symm

/-- Finite-level trace recovers the reduction of the integral trace. -/
theorem reduceCohomology_sum (U : Subgroup G) [U.FiniteIndex] (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (x : continuousCohomology k (permRep ℤ_[p] ℤ_[p] U)) :
    coeffMap (permRep.sum U) k (reduceCohomology (permReduction U p n) k x) =
      reduceCohomology (trivialReduction G p n) k (coeffMap (permRep.sum U) k x) :=
  reduceCohomology_natural (permReduction U p n) (trivialReduction G p n)
    (ContinuousMonoidHom.id G) (permRep.sum U) (permRep.sum U) (permReduction_sum U p n) k x

end SectionConjecture.Standard

end
