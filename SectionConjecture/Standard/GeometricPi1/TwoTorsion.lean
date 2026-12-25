import SectionConjecture.Foundations.CurveJacobian
import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.Standard.AbelJacobiSystem
import SectionConjecture.Standard.GeometricPi1.FiniteQuotients
import SectionConjecture.Standard.JacobianGenus
import SectionConjecture.Standard.KummerDivisors
import SectionConjecture.Standard.TateRank
import TauCeti.Topology.Algebra.Group.Profinite.FiniteQuotients

/-!
# Elementary abelian `2`-quotients of the geometric fundamental group

For a curve of genus `g` in characteristic zero, `(ℤ/2)^n` is a continuous quotient of `Δ_X` if
and only if `n ≤ 2g` (`isFiniteContinuousQuotient_elemTwo_iff`). The continuous characters of
`Δ_X` of order dividing `2` are counted by the `2`-torsion of the Jacobian, which has
`2^{2g}` points. This is the count that recovers the genus from the finite quotients of `Δ_X`.
-/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry

noncomputable section

namespace SectionConjecture.Standard.GeometricPi1

section Characters

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The locally constant additive characters `G → ℤ/2`. -/
def twoChars : Submodule (ZMod 2) (G → ZMod 2) where
  carrier := {f | (∀ x y, f (x * y) = f x + f y) ∧ IsLocallyConstant f}
  zero_mem' := ⟨fun _ _ ↦ (add_zero 0).symm, IsLocallyConstant.const 0⟩
  add_mem' {f g} hf hg := ⟨fun x y ↦ by
    simp only [Pi.add_apply, hf.1, hg.1]; exact add_add_add_comm _ _ _ _, hf.2.add hg.2⟩
  smul_mem' c f hf := ⟨fun x y ↦ by
    simp only [Pi.smul_apply, hf.1, smul_add], hf.2.comp (c • ·)⟩

variable {G}

/-- The homomorphism `G → (ℤ/2)^n` given by `n` characters. -/
def twoCharsHom {n : ℕ} (b : Fin n → twoChars G) : G →* ElemTwo n where
  toFun x := Multiplicative.ofAdd fun i ↦ (b i : G → ZMod 2) x
  map_one' := by
    refine Multiplicative.toAdd.injective (funext fun i ↦ ?_)
    have := (b i).2.1 1 1
    rw [mul_one] at this
    exact left_eq_add.mp this
  map_mul' x y := Multiplicative.toAdd.injective (funext fun i ↦ (b i).2.1 x y)

/-- If `G` has `2^d` characters of order dividing `2`, then `(ℤ/2)^n` is a continuous quotient of
`G` if and only if `n ≤ d`. -/
theorem isFiniteContinuousQuotient_elemTwo_iff_of_card {d : ℕ}
    (h : Nat.card (twoChars G) = 2 ^ d) (n : ℕ) :
    IsFiniteContinuousQuotient G (ElemTwo n) ↔ n ≤ d := by
  have hfin : Finite (twoChars G) := Nat.finite_of_card_ne_zero (by rw [h]; positivity)
  constructor
  · rintro ⟨_, φ, hφ, hopen⟩
    let _ : TopologicalSpace (ElemTwo n) := ⊥
    have : DiscreteTopology (ElemTwo n) := ⟨rfl⟩
    have hφc : IsLocallyConstant φ :=
      (IsLocallyConstant.iff_continuous φ).mpr
        ((MonoidHom.continuous_iff_isOpen_ker (f := φ)).mpr hopen)
    let ψ : (Fin n → ZMod 2) → twoChars G := fun a ↦ ⟨fun x ↦ ∑ i, a i * (φ x).toAdd i,
      fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, toAdd_mul, Pi.add_apply, mul_add],
      hφc.comp fun z ↦ ∑ i, a i * z.toAdd i⟩
    have hψ : Function.Injective ψ := fun a b hab ↦ funext fun i ↦ by
      obtain ⟨x, hx⟩ := hφ (Multiplicative.ofAdd (Pi.single i 1))
      have := congrFun (congrArg Subtype.val hab) x
      simpa [ψ, hx, Pi.single_apply] using this
    have := Nat.card_le_card_of_injective ψ hψ
    rw [h, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  · intro hn
    have hrank : Module.finrank (ZMod 2) (twoChars G) = d := by
      have := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := twoChars G)
      rw [h, Nat.card_zmod] at this
      exact (Nat.pow_right_injective le_rfl this).symm
    let B := Module.finBasisOfFinrankEq (ZMod 2) (twoChars G) hrank
    let b : Fin n → twoChars G := fun i ↦ B (Fin.castLE hn i)
    have hb : LinearIndependent (ZMod 2) b := B.linearIndependent.comp _ (Fin.castLE_injective hn)
    refine ⟨inferInstance, twoCharsHom b, ?_, ?_⟩
    · -- a functional that vanishes on the image is a relation between the characters
      let S : Submodule (ZMod 2) (Fin n → ZMod 2) :=
        AddSubgroup.toZModSubmodule 2 (Subgroup.toAddSubgroup' (twoCharsHom b).range)
      have hS (x : G) : (fun i ↦ (b i : G → ZMod 2) x) ∈ S := ⟨x, rfl⟩
      have htop : S = ⊤ := by
        by_contra hne
        obtain ⟨f, hf, hSf⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.mpr hne)
        apply hf
        have h0 : ∑ i, f (Pi.single i 1) • b i = 0 := by
          ext x
          have h1 : f (fun i ↦ (b i : G → ZMod 2) x) = 0 := hSf (hS x)
          rw [LinearMap.pi_apply_eq_sum_univ f] at h1
          rw [Submodule.coe_sum, Finset.sum_apply]
          rw [ZeroMemClass.coe_zero, Pi.zero_apply, ← h1]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h2 : (fun j ↦ if i = j then (1 : ZMod 2) else 0) = Pi.single i 1 :=
            funext fun j ↦ by simp [Pi.single_apply, eq_comm]
          rw [h2, smul_eq_mul, mul_comm]
          rfl
        refine LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_
        exact Fintype.linearIndependent_iff.mp hb _ h0 i
      intro y
      have : y.toAdd ∈ S := htop ▸ Submodule.mem_top
      exact this
    · have : ((twoCharsHom b).ker : Set G) = ⋂ i, (b i : G → ZMod 2) ⁻¹' {0} := by
        ext x
        rw [Set.mem_iInter]
        exact ⟨fun h i ↦ congrFun (congrArg Multiplicative.toAdd h) i,
          fun h ↦ Multiplicative.toAdd.injective (funext h)⟩
      rw [this]
      exact isOpen_iInter_of_finite fun i ↦ (b i).2.2.isOpen_fiber 0

/-- Characters with values in a group of order two are the elements of `twoChars`. -/
def charsEquivTwoChars {M : Type} [Group M] (e : M ≃* Multiplicative (ZMod 2)) :
    {χ : G →* M // IsOpen (χ.ker : Set G)} ≃ twoChars G where
  toFun χ := ⟨fun x ↦ (e (χ.1 x)).toAdd, fun x y ↦ by simp only [map_mul, toAdd_mul], by
    let _ : TopologicalSpace M := ⊥
    have : DiscreteTopology M := ⟨rfl⟩
    have hφc : IsLocallyConstant χ.1 := (IsLocallyConstant.iff_continuous _).mpr
      ((MonoidHom.continuous_iff_isOpen_ker (f := χ.1)).mpr χ.2)
    exact hφc.comp fun z ↦ (e z).toAdd⟩
  invFun f := ⟨MonoidHom.mk' (fun x ↦ e.symm (Multiplicative.ofAdd ((f : G → ZMod 2) x)))
      fun x y ↦ by rw [f.2.1, ofAdd_add, map_mul], by
    have : (fun x ↦ e.symm (Multiplicative.ofAdd ((f : G → ZMod 2) x))) ⁻¹' {1} =
        (f : G → ZMod 2) ⁻¹' {0} := by
      ext x
      simp
    change IsOpen ((fun x ↦ e.symm (Multiplicative.ofAdd ((f : G → ZMod 2) x))) ⁻¹' {1})
    rw [this]
    exact f.2.2.isOpen_fiber 0⟩
  left_inv χ := Subtype.ext (MonoidHom.ext fun x ↦ e.symm_apply_apply _)
  right_inv f := Subtype.ext (funext fun x ↦ congrArg Multiplicative.toAdd (e.apply_symm_apply _))

end Characters

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

/-- `Δ_X` has `2^{2g}` characters of order dividing `2`: they are the `2`-torsion points of the
Jacobian, which has dimension `g`. -/
theorem card_twoChars (hF : IsCurveFunctionField K F) :
    Nat.card (twoChars (pi1Res K F).ker) = 2 ^ (2 * genus K F) := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  have : NeZero ((2 : ℕ) : Kbar K F) := ⟨by norm_num⟩
  -- the characters are counted by `J[2]`
  have h1 : Nat.card {χ : (pi1Res K F).ker →* rootsOfUnity 2 (Kbar K F) //
        IsOpen (χ.ker : Set (pi1Res K F).ker)} =
      Nat.card (AddSubgroup.torsionBy (hF.jacobian.Point (Kbar K F)) ((2 : ℕ) : ℤ)) := by
    have := ConstantExtension.tensor_domain (Kbar K F) hF
    let L := FractionRing (TensorProduct K (Kbar K F) F)
    have hL : IsFunctionField (Kbar K F) L :=
      hF.model.isFunctionField_tensor hF.toModel hF.flat_toModel hF.mono_toModel (Kbar K F) L
    obtain ⟨R₀⟩ := TauCeti.Place.nonempty hL
    let y₀ := hF.model.rationalPointOfSpec (ConstantExtension.tensorCentre hF.toModel hL R₀)
    obtain ⟨h₁, h₂, h₃⟩ :=
      hF.model.jacobianData.abel_jacobi hF.toModel hF.flat_toModel hF.mono_toModel hL y₀
    let ab : AbelIso hL (hF.jacobian.Point (Kbar K F)) := ⟨_, h₁, h₂, h₃⟩
    rw [card_hom_rootsOfUnity_eq_card_kummerGroup hF 2 two_pos L hL,
      ab.card_kummerGroup two_ne_zero]
  -- the dimension of the Jacobian is the genus
  have h2 : hF.jacobian.dimNat = genus K F := by
    obtain ⟨𝒥⟩ := hF.model.exists_abelJacobiSystem
    rw [← JacobianGenus.dimNat_eq_genus hF hF.model hF.toModel
      ⟨hF.flat_toModel, hF.mono_toModel⟩ 𝒥]
    let x₀ : hF.model.Point F := (Over.mapPullbackAdj _).homEquiv _ _
      (Over.homMk hF.toModel.left (by simp))
    have e := (hF.model.isAlbanese_abelJacobi F x₀).uniqueUpToIso (𝒥.isAlbanese F x₀)
    have h := AbelianVariety.dim_eq_of_iso e
    have h₁ := AV.baseChange_dim (k := F) hF.jacobian
    have h₂ := AV.baseChange_dim (k := F) (ofTC 𝒥.J)
    unfold SAV.AbVar.dimNat
    rw [← h₁, ← h₂]
    exact congrArg (fun d ↦ (WithBot.unbotD 0 d).toNat) h
  have h3 : Nat.card (AddSubgroup.torsionBy (hF.jacobian.Point (Kbar K F)) ((2 : ℕ) : ℤ)) =
      Nat.card {x : hF.jacobian.Point (Kbar K F) // 2 • x = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
      change ((2 : ℕ) : ℤ) • x = 0 ↔ _
      rw [natCast_zsmul])
  have hμ : Nat.card (rootsOfUnity 2 (Kbar K F)) = 2 := by
    exact (HasEnoughRootsOfUnity.exists_primitiveRoot (Kbar K F) 2).choose_spec.card_rootsOfUnity
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : rootsOfUnity 2 (Kbar K F) ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq (p := 2) hμ (by simp)
  rw [← Nat.card_congr (charsEquivTwoChars e), h1, h3,
    card_torsion_eq _ _ two_pos, h2]

/-- For a curve of genus `g`, `(ℤ/2)^n` is a continuous quotient of `Δ_X` if and only if
`n ≤ 2g`. -/
theorem isFiniteContinuousQuotient_elemTwo_iff (hF : IsCurveFunctionField K F) (n : ℕ) :
    IsFiniteContinuousQuotient (pi1Res K F).ker (ElemTwo n) ↔ n ≤ 2 * genus K F :=
  isFiniteContinuousQuotient_elemTwo_iff_of_card (card_twoChars hF) n

end SectionConjecture.Standard.GeometricPi1
