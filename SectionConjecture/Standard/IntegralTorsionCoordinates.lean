import SectionConjecture.AbelianVarieties.TorsionCoproduct
import SectionConjecture.AbelianVarieties.GoodReductionGalois
import SectionConjecture.Standard.CosetAddition

/-!
# Integral coordinates on finite torsion

At each finite level of the connected–étale sequence in draft §4
(`splitlocal.tex`, lines 15–23), evaluate the coordinate algebra of the torsion
scheme on integral lifts of points. Points in the kernel of reduction have
the same coordinate residues as the identity.
-/

open TauCeti SectionConjecture.AV

namespace SectionConjecture.Standard

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω]

/-- Two integral torsion points with the same reduction agree in every coordinate
modulo the maximal ideal of `W` (draft §4, `splitlocal.tex`, lines 15–23). -/
private lemma valuation_sub_lt_one_of_reduction_eq {W : ValuationSubring Ω} [Algebra O W] {m : ℕ}
    {D : Type} [CommRing D] [Algebra O D]
    (q : ∀ (S : Type) [CommRing S] [Algebra O S],
      (D →ₐ[O] S) ≃ {x : 𝒜.PointOf (algebraMap O S) // m • x = 0})
    (hq : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra O S] [Algebra O S']
      (φ : D →ₐ[O] S) (ψ : S →ₐ[O] S'),
      𝒜.pointMap ψ.toRingHom ψ.comp_algebraMap (q S φ).1 = (q S' (ψ.comp φ)).1)
    (a b : D →ₐ[O] W)
    (h : 𝒜.pointMap (IsLocalRing.residue W) (f := algebraMap O W) rfl (q W a).1 =
      𝒜.pointMap (IsLocalRing.residue W) (f := algebraMap O W) rfl (q W b).1)
    (d : D) : W.valuation ((a d : Ω) - b d) < 1 := by
  let : Algebra O (IsLocalRing.ResidueField W) :=
    ((IsLocalRing.residue W).comp (algebraMap O W)).toAlgebra
  let ρ : W →ₐ[O] IsLocalRing.ResidueField W :=
    { IsLocalRing.residue W with commutes' := fun _ ↦ rfl }
  have hab : ρ.comp a = ρ.comp b := by
    apply (q (IsLocalRing.ResidueField W)).injective
    apply Subtype.ext
    rw [← hq W _ a ρ, ← hq W _ b ρ]
    exact h
  have hd : IsLocalRing.residue W (a d) = IsLocalRing.residue W (b d) :=
    AlgHom.congr_fun hab d
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff] at hd
  exact hd

variable [Algebra k Ω] {W : ValuationSubring Ω}

/-- The integral coordinates on the finite torsion in draft §4 (`splitlocal.tex`,
lines 15–23) separate points, are Galois equivariant and admit an integral
coproduct. On the kernel of reduction their values agree with those at zero
modulo the maximal ideal. -/
theorem exists_integral_torsion_coordinates (hW : W.comap (algebraMap k Ω) = O)
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ B : Set (TateModuleLevel p (A.Point Ω) n → Ω),
      (∀ f ∈ B, ∀ x, IsAlgebraic k (f x)) ∧
      (∀ f ∈ B, ∀ (τ : Ω ≃ₐ[k] Ω) x,
        f (TateModule.levelMap (A.map (τ : Ω →ₐ[k] Ω)) n x) = τ (f x)) ∧
      (1 : TateModuleLevel p (A.Point Ω) n → Ω) ∈ B ∧
      (∀ f ∈ B, ∀ g ∈ B, f * g ∈ B) ∧
      (∀ x y, x ≠ y → ∃ f ∈ B, f x ≠ f y) ∧ HasIntegralCoproduct B ∧
      ∀ f ∈ B, ∀ x, 𝒜.reduction hW x.val = 0 → W.valuation (f x - f 0) < 1 := by
  obtain ⟨D, _, _, _, q, hq⟩ := exists_torsion_point_coordinates 𝒜 (p ^ n)
    (pow_pos (Fact.out : p.Prime).pos n)
  let : Algebra O W := (integralMap hW).toAlgebra
  let : Algebra O Ω := ((algebraMap k Ω).comp (algebraMap O k)).toAlgebra
  have : IsScalarTower O k Ω := IsScalarTower.of_algebraMap_eq' rfl
  let G := TateModuleLevel p (A.Point Ω) n
  let u (x : G) := (𝒜.integralPointEquiv hW).symm (𝒜.genericPoint x.val)
  have hu (x : G) : p ^ n • u x = 0 := by
    dsimp only [u]
    rw [← map_nsmul, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property,
      map_zero, map_zero]
  let eW (x : G) := (q W).symm ⟨u x, hu x⟩
  have heW (x : G) : (q W (eW x)).1 = u x :=
    congrArg Subtype.val ((q W).apply_symm_apply ⟨u x, hu x⟩)
  let ι : W →ₐ[O] Ω := { algebraMap W Ω with commutes' := fun _ ↦ rfl }
  let e (x : G) := ι.comp (eW x)
  have he (x : G) : (q Ω (e x)).1 = 𝒜.genericPoint x.val := by
    dsimp only [e]
    rw [← hq W Ω (eW x) ι, heW]
    exact (𝒜.integralPointEquiv hW).apply_symm_apply _
  refine ⟨Set.range (fun d : D ↦ fun x : G ↦ e x d), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨d, rfl⟩ x
    have hd : IsIntegral O d := Algebra.IsIntegral.isIntegral d
    exact ((hd.map (e x)).tower_top (A := k)).isAlgebraic
  · rintro _ ⟨d, rfl⟩ τ x
    let ψ := τ.toAlgHom.restrictScalars O
    have h : e (TateModule.levelMap (A.map τ.toAlgHom) n x) = ψ.comp (e x) := by
      apply (q Ω).injective
      apply Subtype.ext
      rw [he, ← hq Ω Ω (e x) ψ, he]
      exact 𝒜.genericPoint_map τ x.val
    exact AlgHom.congr_fun h d
  · exact ⟨1, funext fun x ↦ map_one (e x)⟩
  · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    exact ⟨b * c, funext fun x ↦ map_mul (e x) b c⟩
  · intro x y hxy
    by_contra! h
    have h' : e x = e y := AlgHom.ext fun d ↦ h _ ⟨d, rfl⟩
    apply hxy
    apply Subtype.ext
    apply (𝒜.bijective_genericPoint (Ω := Ω)).1
    rw [← he x, ← he y, h']
  · rintro _ ⟨d, rfl⟩
    obtain ⟨r, b, c, h⟩ := exists_torsion_coproduct 𝒜 q hq d
    refine ⟨Fin r, inferInstance, fun i x ↦ e x (b i), fun i y ↦ e y (c i),
      fun i ↦ ⟨b i, rfl⟩, fun i ↦ ⟨c i, rfl⟩, fun x y ↦ h Ω (e x) (e y) (e (x + y)) ?_⟩
    rw [he, he, he]
    exact map_add 𝒜.genericPoint x.val y.val
  · rintro _ ⟨d, rfl⟩ x hx
    refine valuation_sub_lt_one_of_reduction_eq 𝒜 q hq (eW x) (eW 0) ?_ d
    rw [heW, heW]
    exact hx.trans (map_zero (𝒜.reduction hW)).symm

end SectionConjecture.Standard
