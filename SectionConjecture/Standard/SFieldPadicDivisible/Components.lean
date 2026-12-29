import SectionConjecture.Standard.SUnitsDivisible
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# From divisibility of `S`-idèle classes to local divisibility

In the proof of Neukirch–Schmidt–Wingberg, Corollary 10.11.6, the short exact sequence
gives divisibility of the idèles. A unit in a single tensor factor extends by ones on
the other factors. Evaluation at an embedding then gives the desired local result.
The passage to a unit before division matters because a nonzero tensor can vanish
in some components.
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI TauCeti
open scoped TensorProduct

section Ideles

/-- In a short exact sequence of discrete modules, divisibility of both ends implies
divisibility of the middle. Lift a division in the quotient and correct the difference
by a division in the kernel. -/
private theorem exists_nsmul_eq_of_shortExact {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {D : ShortComplex (DiscreteMod G)} (h : D.ShortExact) {n : ℕ}
    (h₁ : ∀ a : D.X₁.obj.V, ∃ a', n • a' = a)
    (h₃ : ∀ c : D.X₃.obj.V, ∃ c', n • c' = c)
    (b : D.X₂.obj.V) : ∃ b', n • b' = b := by
  have hex := (ShortComplex.moduleCat_exact_iff _).mp
    ((h.exact.map (DiscreteMod.smooth G).ι).map
      (Rep.RepToAction ℤ G ⋙ Action.forget (ModuleCat.{0} ℤ) G))
  have := h.epi_g
  have hepi : Function.Surjective D.g.hom.hom :=
    (Rep.epi_iff_surjective ((DiscreteMod.smooth G).ι.map D.g)).mp (by infer_instance)
  obtain ⟨c, hc⟩ := h₃ (D.g.hom.hom b)
  obtain ⟨b', rfl⟩ := hepi c
  have hb : D.g.hom.hom (b - n • b') = 0 := by
    rw [map_sub, map_nsmul, hc, sub_self]
  obtain ⟨a, ha⟩ := hex (b - n • b') hb
  obtain ⟨a', rfl⟩ := h₁ a
  change D.f.hom.hom (n • a') = b - n • b' at ha
  exact ⟨D.f.hom.hom a' + b', by rw [smul_add, ← map_nsmul, ha, sub_add_cancel]⟩

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- The passage from classes to idèles in the proof of NSW Corollary 10.11.6. -/
theorem exists_nsmul_eq_of_ideleClassesS_divisible (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
    (hp : p ∈ S) (hdiv : ∀ c : (ideleClassesS K Kb S).obj.V, ∃ c', p • c' = c)
    (x : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)) :
    ∃ y : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S), p • y = x := by
  have hs : ∀ q : ℕ, q.Prime → q ∣ p → q ∈ S :=
    fun q hq h ↦ ((Nat.prime_dvd_prime_iff_eq hq Fact.out).mp h).symm ▸ hp
  exact exists_nsmul_eq_of_shortExact (shortExact_ideleClassesS K Kb S)
    (exists_nsmul_eq_of_unitsS K Kb S hs) hdiv x

end Ideles

section Projection

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter_prime_project {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

variable (K : Type) [Field K] (Kb : Type) [Field Kb] [Algebra K Kb] [CharZero Kb]

/-- Divisibility of the fixed `S`-idèles implies divisibility at a prime of `S` by projection to
its tensor factor, as in the proof of Neukirch–Schmidt–Wingberg, Corollary 10.11.6. -/
theorem exists_pow_eq_tensor_padic_of_idelesS_divisible (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
    (hp : p ∈ S)
    (hdiv : ∀ x : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S),
      ∃ y : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S), p • y = x)
    (t : Kb ⊗[ℚ] ℚ_[p]) (ht : IsUnit t)
    (hfix : ∀ σ ∈ ramKernel K Kb S, tensorGal K ℚ_[p] σ t = t) :
    ∃ v : Kb ⊗[ℚ] ℚ_[p], (∀ σ ∈ ramKernel K Kb S, tensorGal K ℚ_[p] σ v = v) ∧ v ^ p = t := by
  let j : S.filter Nat.Prime := ⟨p, Finset.mem_filter.mpr ⟨hp, Fact.out⟩⟩
  let w : SAdeleRing Kb S := (Pi.mulSingle j t, 1)
  have hj : w.1 j = t :=
    Pi.mulSingle_eq_same (M := fun i : S.filter Nat.Prime => Kb ⊗[ℚ] ℚ_[i]) j t
  have hother (i : S.filter Nat.Prime) (hi : i ≠ j) : w.1 i = 1 :=
    Pi.mulSingle_eq_of_ne (M := fun i : S.filter Nat.Prime => Kb ⊗[ℚ] ℚ_[i]) hi t
  have hw : IsUnit w := by
    refine Prod.isUnit_iff.mpr ⟨Pi.isUnit_iff.mpr fun i => ?_, isUnit_one⟩
    rcases eq_or_ne i j with rfl | hi
    · rw [hj]
      exact ht
    · rw [hother i hi]
      exact isUnit_one
  have hgal (σ : Gal(Kb/K)) (hσ : σ ∈ ramKernel K Kb S) :
      sAdeleGal Kb S K σ w = w := by
    refine Prod.ext (funext fun i => ?_) ?_
    · change tensorGal K ℚ_[i] σ (w.1 i) = w.1 i
      rcases eq_or_ne i j with rfl | hi
      · rw [hj]
        exact hfix σ hσ
      · rw [hother i hi, map_one]
    · exact map_one (tensorGal K ℝ σ)
  let H := FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)
  let x : H := ⟨Additive.ofMul hw.unit, (FixedPoints.mem_addSubgroup _ _ _).mpr fun σ =>
    Additive.toMul.injective (Units.ext (by
      change sAdeleGal Kb S K σ (hw.unit : SAdeleRing Kb S) = hw.unit
      rw [hw.unit_spec]
      exact hgal σ σ.2))⟩
  obtain ⟨y, hy⟩ := hdiv x
  let value (z : IdeleCoeff Kb S) : SAdeleRing Kb S :=
    ((Additive.toMul z : (SAdeleRing Kb S)ˣ) : SAdeleRing Kb S)
  refine ⟨(value y).1 j, fun σ hσ => ?_, ?_⟩
  · have h := (FixedPoints.mem_addSubgroup _ _ _).mp y.2 ⟨σ, hσ⟩
    exact congrArg (fun z : IdeleCoeff Kb S => (value z).1 j) h
  · have h := congrArg (fun z : H => value z) hy
    change value y ^ p = (hw.unit : SAdeleRing Kb S) at h
    rw [hw.unit_spec] at h
    exact (congrArg (fun z : SAdeleRing Kb S => z.1 j) h).trans hj

end Projection

/-- Write an annihilator of `a` as `X^m * q`, with `q(0) ≠ 0`. Then `a + q(a)` is a unit
and has the same image as `a` under any field evaluation where `a` is nonzero. -/
private theorem exists_unit_lift_of_algebraic {k A L : Type} [Field k] [CommRing A] [Field L]
    [Algebra k A] [Algebra k L] (φ : A →ₐ[k] L) (a : A)
    (ha : IsAlgebraic k a) (hφ : φ a ≠ 0) : ∃ t : A, IsUnit t ∧ φ t = φ a := by
  obtain ⟨p, hp, hpa⟩ := ha
  obtain ⟨q, hq, hnq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero] at hq hnq
  have hc : IsCoprime Polynomial.X q :=
    (Polynomial.irreducible_X.isCoprime_or_dvd q).resolve_right hnq
  have hx : IsCoprime (Polynomial.X + q) Polynomial.X := by
    simpa only [mul_one] using hc.symm.mul_add_left_left 1
  have hq' : IsCoprime (Polynomial.X + q) q := by
    simpa only [mul_one] using hc.add_mul_left_left 1
  have hu : IsCoprime (Polynomial.X + q) p := by
    rw [hq]
    exact hx.pow_right.mul_right hq'
  have hu' := hu.map (Polynomial.aeval (R := k) a).toRingHom
  change IsCoprime (Polynomial.aeval a (Polynomial.X + q)) (Polynomial.aeval a p) at hu'
  rw [hpa, isCoprime_zero_right] at hu'
  have hq0 : φ (Polynomial.aeval a q) = 0 := by
    rw [hq, map_mul, map_pow, Polynomial.aeval_X] at hpa
    have h := congrArg φ hpa
    simp only [map_mul, map_pow, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hφ)
  exact ⟨_, hu', by simp only [map_add, Polynomial.aeval_X, hq0, add_zero]⟩

/-- A nonzero element of the local field generated by the `S`-unramified constants
is the evaluation of a unit in the fixed tensor algebra. This is the component
comparison in Neukirch–Schmidt–Wingberg, Corollary 10.11.6, proof on p. 710. -/
theorem exists_unit_tensor_padic_of_mem_adjoin (K : Type) [Field K] [NumberField K]
    (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [CharZero Kb]
    (S : Set ℕ) (p : ℕ) [Fact p.Prime] (ι : Kb →ₐ[ℚ] AlgebraicClosure ℚ_[p])
    {x : AlgebraicClosure ℚ_[p]}
    (hx : x ∈ IntermediateField.adjoin ℚ_[p]
      (ι '' (IntermediateField.fixedField (ramKernel K Kb S) : Set Kb)))
    (hx0 : x ≠ 0) :
    let Ψ : Kb ⊗[ℚ] ℚ_[p] →ₐ[ℚ] AlgebraicClosure ℚ_[p] :=
      Algebra.TensorProduct.lift ι ((Algebra.ofId ℚ_[p] _).restrictScalars ℚ)
        fun _ _ ↦ Commute.all _ _
    ∃ t : Kb ⊗[ℚ] ℚ_[p], IsUnit t ∧
      (∀ σ ∈ ramKernel K Kb S, tensorGal K ℚ_[p] σ t = t) ∧ Ψ t = x := by
  intro Ψ
  let F := IntermediateField.fixedField (ramKernel K Kb S)
  let i : F →ₐ[ℚ] Kb := (F.val : F →+* Kb).toRatAlgHom
  let ψ : ℚ_[p] ⊗[ℚ] F →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ_[p] _) (ι.comp i) fun _ _ ↦ Commute.all _ _
  have hxψ : x ∈ ψ.range := by
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_toSubalgebra] at hx
    refine Algebra.adjoin_le ?_ hx
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨1 ⊗ₜ ⟨a, ha⟩, by simp [ψ, i]⟩
  obtain ⟨a, ha⟩ := hxψ
  have : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.trans ℚ K F
  obtain ⟨u, hu, hψu⟩ := exists_unit_lift_of_algebraic ψ a (Algebra.IsAlgebraic.isAlgebraic a)
    (ha.symm ▸ hx0)
  let j : ℚ_[p] ⊗[ℚ] F →ₐ[ℚ] Kb ⊗[ℚ] ℚ_[p] :=
    (Algebra.TensorProduct.map i (AlgHom.id ℚ ℚ_[p])).comp
      (Algebra.TensorProduct.comm ℚ ℚ_[p] F).toAlgHom
  refine ⟨j u, hu.map j.toRingHom, ?_, ?_⟩
  · intro σ hσ
    have he : (tensorGal K ℚ_[p] σ).toAlgHom.comp j = j := by
      apply Algebra.TensorProduct.ext'
      intro r b
      change tensorGal K ℚ_[p] σ ((b : Kb) ⊗ₜ[ℚ] r) = (b : Kb) ⊗ₜ[ℚ] r
      rw [tensorGal_tmul, (IntermediateField.mem_fixedField_iff _ _).mp b.2 σ hσ]
    exact AlgHom.congr_fun he u
  · have he : Ψ.comp j = ψ.restrictScalars ℚ := by
      apply Algebra.TensorProduct.ext'
      intro r b
      change Ψ ((b : Kb) ⊗ₜ[ℚ] r) = ψ (r ⊗ₜ[ℚ] b)
      simp [Ψ, ψ, i, Algebra.TensorProduct.lift_tmul, mul_comm]
    exact (AlgHom.congr_fun he u).trans (hψu.trans ha)

section Padic

variable {K : Type} [Field K] {Kb : Type} [Field Kb] [Algebra K Kb] [CharZero Kb]

/-- An element of `K̄ ⊗_ℚ A` fixed by a set `H` of automorphisms of `K̄` comes from `F ⊗_ℚ A`, for
a finite extension `F ⊆ K̄^H` of `K`: write it as `∑ cᵢ ⊗ aᵢ` in a `ℚ`-basis `(aᵢ)` of `A`, then
each `cᵢ` is fixed by `H`. -/
theorem exists_intermediateField_of_tensor_fixed [Algebra.IsAlgebraic K Kb]
    (H : Set Gal(Kb/K)) (A : Type) [CommRing A] [Algebra ℚ A] (u : Kb ⊗[ℚ] A)
    (hu : ∀ σ ∈ H, tensorGal K A σ u = u) :
    ∃ F : IntermediateField K Kb, FiniteDimensional K F ∧ (∀ σ ∈ H, ∀ x ∈ F, σ x = x) ∧
      ∃ w : F ⊗[ℚ] A,
        Algebra.TensorProduct.map (F.val : F →+* Kb).toRatAlgHom (AlgHom.id ℚ A) w = u := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ A
  let e := TensorProduct.equivFinsuppOfBasisRight (M := Kb) b
  have he (σ : Gal(Kb/K)) (t : Kb ⊗[ℚ] A) (i) : e (tensorGal K A σ t) i = σ (e t i) := by
    induction t using TensorProduct.inductionOn with
    | tmul a r =>
      rw [tensorGal_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_rat_smul]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  have hfix (σ) (hσ : σ ∈ H) (i) : σ (e u i) = e u i := by
    rw [← he, hu σ hσ]
  let s : Set Kb := ↑((e u).support.image (e u))
  refine ⟨IntermediateField.adjoin K s, IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, fun σ hσ x hx ↦ ?_, ?_⟩
  · let φ : IntermediateField.adjoin K s →ₐ[K] Kb :=
      (σ : Kb →ₐ[K] Kb).comp (IntermediateField.adjoin K s).val
    have : φ = (IntermediateField.adjoin K s).val := by
      refine IntermediateField.adjoin_algHom_ext K fun y hy ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hfix σ hσ i
    exact congrArg (fun f ↦ f ⟨x, hx⟩) this
  · refine ⟨∑ i ∈ (e u).support.attach,
      (⟨e u i, IntermediateField.subset_adjoin _ _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ i.2))⟩ :
          IntermediateField.adjoin K s) ⊗ₜ b i, ?_⟩
    have hval (x : IntermediateField.adjoin K s) :
        ((IntermediateField.adjoin K s).val : _ →+* Kb).toRatAlgHom x = x := rfl
    rw [map_sum]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hval]
    rw [Finset.sum_attach (e u).support (fun i ↦ e u i ⊗ₜ[ℚ] b i)]
    conv_rhs => rw [← e.symm_apply_apply u]
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum]

end Padic

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- Evaluation of a fixed tensor belongs to the field generated by the fixed constants. -/
theorem eval_tensor_mem_adjoin_padic_of_fixed (S : Set ℕ) (p : ℕ) [Fact p.Prime]
    (ι : Kb →ₐ[ℚ] AlgebraicClosure ℚ_[p]) (v : Kb ⊗[ℚ] ℚ_[p])
    (hfix : ∀ σ ∈ ramKernel K Kb S, tensorGal K ℚ_[p] σ v = v) :
    let Ψ : Kb ⊗[ℚ] ℚ_[p] →ₐ[ℚ] AlgebraicClosure ℚ_[p] :=
      Algebra.TensorProduct.lift ι ((Algebra.ofId ℚ_[p] _).restrictScalars ℚ)
        fun _ _ ↦ Commute.all _ _
    Ψ v ∈ IntermediateField.adjoin ℚ_[p]
      (ι '' (IntermediateField.fixedField (ramKernel K Kb S) : Set Kb)) := by
  intro Ψ
  have : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  obtain ⟨F, _, hF, w, rfl⟩ := exists_intermediateField_of_tensor_fixed
    (ramKernel K Kb S : Set Gal(Kb/K)) ℚ_[p] v hfix
  clear hfix
  induction w using TensorProduct.inductionOn with
  | tmul a r =>
    rw [Algebra.TensorProduct.map_tmul]
    change ι (a : Kb) * algebraMap ℚ_[p] _ r ∈ _
    refine mul_mem (IntermediateField.subset_adjoin _ _ ?_) (IntermediateField.algebraMap_mem _ _)
    exact ⟨_, (IntermediateField.mem_fixedField_iff _ _).mpr (fun σ hσ ↦ hF σ hσ _ a.2), rfl⟩
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

end SectionConjecture.Standard
