import SectionConjecture.PartI.SplitLocalStatements
import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.Standard.ConnectedEtale
import SectionConjecture.Standard.SplitPlace
import SectionConjecture.Standard.PadicFrobeniusLift
import SectionConjecture.Foundations.FiniteTypeFixedPoints

/-!
# A Frobenius element acting on `U` as `1 + p E` (#1209)

Draft §4, `lem:splitcount` (`splitlocal.tex` l.294–300): "Use a further fixed power so that the
linear part `D` is `1` modulo `p` (...). The map `D − 1` has nonzero determinant since the residual
abelian variety has only finitely many points over the corresponding finite field."

For `K₀/k` finite in `ℂ_p`, `exists_galoisTate_sub_mem` gives `σ ∈ Aut(ℂ_p/K₀)` preserving
`O_{ℂ_p}` such that, on `T = T_p J(ℂ_p)` with `L = ker(T → U)`:
* `σ t − t ∈ L + p T` for all `t` (`σ` is `1` on `U/pU`);
* `σ t − t ∈ L` implies `t ∈ L` (`σ − 1` is injective on `U`).

`σ` is a power `σ₀^m` of a Frobenius lift `σ₀` (`Standard.exists_padicComplex_frobeniusLift`),
which acts on the residue field `𝔽̄_p` of `O_{ℂ_p}` as `x ↦ x^q`, hence on `U = T_p 𝒜₀(𝔽̄_p)`
through `x ↦ x^q` (`GoodModel.tateReduction_map`). Its action on the finite group `𝒜₀[p](𝔽̄_p)` has
some finite order `m`, so `σ₀^m` is `1` on `U/pU`. A vector `u ∈ U` fixed by `σ₀^m` gives points of
`𝒜₀(𝔽̄_p)` fixed by `x ↦ x^{q^m}`, which are finite in number
(`GoodModel.finite_fixed_pointOf`), so `u` is killed by an integer and is `0`.

`exists_one_add_smul_matrix` turns the two properties into the matrix form of the draft for every
basis `φ : T → ℤ_p^f` of `U = T/L`: `σ` acts as `1 + p E` with `det E ≠ 0`.
-/

noncomputable section

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LocalCover
open scoped Pointwise

/-! ### Linear algebra -/

section LinearAlgebra

variable {p : ℕ} [Fact p.Prime]

/-- **Matrix form of a unipotent-mod-`p` action.** Let `g` be an endomorphism of a `ℤ_p`-module `T`
preserving a submodule `L`, with `g t − t ∈ L + p T` for all `t`, and such that `g t − t ∈ L` only
for `t ∈ L`. Then for every surjection `φ : T → ℤ_p^f` with kernel `L` there is a matrix `E` with
`det E ≠ 0` and `φ (g t) = φ t + p E (φ t)` for all `t`. -/
theorem exists_one_add_smul_matrix {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    (L : Submodule ℤ_[p] T) (g : T →ₗ[ℤ_[p]] T) (hgL : ∀ t ∈ L, g t ∈ L)
    (h1 : ∀ t, g t - t ∈ L ⊔ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] T))
    (h2 : ∀ t, g t - t ∈ L → t ∈ L) {f : ℕ} (φ : T →ₗ[ℤ_[p]] (Fin f → ℤ_[p]))
    (hφs : Function.Surjective φ) (hφk : LinearMap.ker φ = L) :
    ∃ E : Matrix (Fin f) (Fin f) ℤ_[p], E.det ≠ 0 ∧
      ∀ t, φ (g t) = φ t + (p : ℤ_[p]) • E.mulVec (φ t) := by
  classical
  -- `φ (g t − t) ∈ p ℤ_p^f`
  have hD (t : T) : ∃ s : T, φ (g t - t) = (p : ℤ_[p]) • φ s := by
    obtain ⟨l, hl, w, hw, hlw⟩ := Submodule.mem_sup.mp (h1 t)
    obtain ⟨s, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    refine ⟨s, ?_⟩
    have hl' : φ l = 0 := by rwa [← LinearMap.mem_ker, hφk]
    rw [← hlw, map_add, hl', zero_add, map_smul]
  choose t₀ ht₀ using fun j : Fin f => hφs (Pi.single j 1)
  choose s hs using fun j : Fin f => hD (t₀ j)
  let E : Matrix (Fin f) (Fin f) ℤ_[p] := Matrix.of fun i j => φ (s j) i
  have hE (t : T) : φ (g t - t) = (p : ℤ_[p]) • E.mulVec (φ t) := by
    set v := φ t with hv
    have hmem : t - ∑ j, v j • t₀ j ∈ L := by
      rw [← hφk, LinearMap.mem_ker, map_sub, map_sum]
      simp_rw [map_smul, ht₀]
      rw [← hv, sub_eq_zero]
      ext i
      simp [Pi.single_apply]
    have hzero : φ (g (t - ∑ j, v j • t₀ j) - (t - ∑ j, v j • t₀ j)) = 0 := by
      rw [← LinearMap.mem_ker, hφk]
      exact L.sub_mem (hgL _ hmem) hmem
    have hsplit : g t - t = (g (t - ∑ j, v j • t₀ j) - (t - ∑ j, v j • t₀ j)) +
        ∑ j, v j • (g (t₀ j) - t₀ j) := by
      simp only [map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [hsplit, map_add, hzero, zero_add, map_sum]
    simp_rw [map_smul, hs]
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, E,
      Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨E, fun hdet => ?_, fun t => ?_⟩
  · obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨t, rfl⟩ := hφs v
    apply hv0
    have hgt : g t - t ∈ L := by
      rw [← hφk, LinearMap.mem_ker, hE, hv, smul_zero]
    have := h2 t hgt
    rwa [← hφk, LinearMap.mem_ker] at this
  · rw [← hE, map_sub, add_sub_cancel]

end LinearAlgebra

/-! ### Tate modules -/

section Tate

variable {p : ℕ} {A : Type*} [AddCommGroup A]

/-- A point of `T_p A` whose first level vanishes is `p` times a point. -/
private theorem exists_eq_smul_of_proj_one_eq_zero [Fact p.Prime] {u : TauCeti.TateModule p A}
    (hu : TauCeti.TateModule.proj 1 u = 0) :
    ∃ v : TauCeti.TateModule p A, u = (p : ℤ_[p]) • v := by
  have hmem (n : ℕ) : (TauCeti.TateModule.proj (n + 1) u : A) ∈
      AddSubgroup.torsionBy A ((p ^ n : ℕ) : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    have h := TauCeti.TateModule.coe_proj_eq_pow_sub_nsmul (p := p) u (show 1 ≤ n + 1 by omega)
    rw [Nat.add_sub_cancel, hu, AddSubgroup.coe_zero] at h
    exact h.symm
  refine ⟨TauCeti.TateModule.mk (fun n => ⟨_, hmem n⟩) fun n => ?_, ?_⟩
  · apply Subtype.ext
    rw [TauCeti.tateModuleTransition_apply]
    have := congrArg Subtype.val (TauCeti.TateModule.proj_succ u (n + 1))
    rw [TauCeti.tateModuleTransition_apply] at this
    exact this
  · ext n : 1
    rw [Nat.cast_smul_eq_nsmul ℤ_[p], map_nsmul, TauCeti.TateModule.proj_mk]
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul]
    have := congrArg Subtype.val (TauCeti.TateModule.proj_succ u n)
    rw [TauCeti.tateModuleTransition_apply] at this
    exact this.symm

/-- Iterating the map induced on Tate modules commutes with projection. -/
private theorem proj_iterate_map (P : A →+ A) (m n : ℕ) (u : TauCeti.TateModule p A) :
    (TauCeti.TateModule.proj n ((TauCeti.TateModule.map (p := p) P)^[m] u) : A) =
      P^[m] (TauCeti.TateModule.proj n u : A) := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

end Tate

/-! ### The Galois action on `T` -/

section Galois

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {p : ℕ}
  [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra k Ω]

/-- `σ ↦ σ_T` is multiplicative. -/
private theorem galoisTate_mul_apply (σ τ : Ω ≃ₐ[k] Ω) (t : tate 𝒥 Ω p) :
    galoisTate 𝒥 p (σ * τ) t = galoisTate 𝒥 p σ (galoisTate 𝒥 p τ t) := by
  have h : ((σ * τ : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω) = (σ : Ω →ₐ[k] Ω).comp (τ : Ω →ₐ[k] Ω) :=
    AlgHom.ext fun _ => rfl
  have h' : (ofTC 𝒥.J).map ((σ : Ω →ₐ[k] Ω).comp (τ : Ω →ₐ[k] Ω)) =
      ((ofTC 𝒥.J).map (σ : Ω →ₐ[k] Ω)).comp ((ofTC 𝒥.J).map (τ : Ω →ₐ[k] Ω)) :=
    AddMonoidHom.ext fun P => SAV.AbVar.map_comp _ _ _ P
  simp only [galoisTate, TauCeti.TateModule.mapLinearMap_apply, h, h',
    TauCeti.TateModule.map_comp, AddMonoidHom.comp_apply]

/-- `1_T = 1`. -/
private theorem galoisTate_one_apply (t : tate 𝒥 Ω p) :
    galoisTate 𝒥 p (1 : Ω ≃ₐ[k] Ω) t = t := by
  have h : ((1 : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω) = AlgHom.id k Ω := AlgHom.ext fun _ => rfl
  have h' : (ofTC 𝒥.J).map (AlgHom.id k Ω) = AddMonoidHom.id _ :=
    AddMonoidHom.ext fun P => SAV.AbVar.map_id _ P
  simp only [galoisTate, TauCeti.TateModule.mapLinearMap_apply, h, h',
    TauCeti.TateModule.map_id, AddMonoidHom.id_apply]

/-- `(σ^m)_T = σ_T^m`. -/
private theorem galoisTate_pow_eq (σ : Ω ≃ₐ[k] Ω) (m : ℕ) :
    galoisTate 𝒥 p (σ ^ m) = galoisTate 𝒥 p σ ^ m := by
  induction m with
  | zero => ext t; rw [pow_zero, pow_zero, galoisTate_one_apply]; rfl
  | succ m ih => ext t; rw [pow_succ, pow_succ, galoisTate_mul_apply, ih]; rfl

end Galois

/-! ### The residue field of `O_{ℂ_p}` -/

section Residue

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- The maximal ideal of `O_{ℂ_p}` is the open unit ball. -/
private theorem mem_maximalIdeal_padicComplexInt_iff (a : PadicComplexInt p) :
    a ∈ IsLocalRing.maximalIdeal (PadicComplexInt p) ↔ ‖(a : ℂ_[p])‖ < 1 := by
  have ha := (Standard.mem_padicComplexInt_iff (a : ℂ_[p])).mp a.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hu
    refine lt_of_le_of_ne ha fun h1 => hu ?_
    have hx0 : (a : ℂ_[p]) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hinv : (a : ℂ_[p])⁻¹ ∈ PadicComplexInt p := by
      rw [Standard.mem_padicComplexInt_iff, norm_inv, h1, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
  · rintro hlt ⟨u, hu⟩
    have h2 := (Standard.mem_padicComplexInt_iff _).mp (↑u⁻¹ : PadicComplexInt p).2
    have h3 : ((u : PadicComplexInt p) : ℂ_[p]) * ((↑u⁻¹ : PadicComplexInt p) : ℂ_[p]) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one, hu] at h4
    have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (a : ℂ_[p]))
    linarith

/-- An automorphism with `σ x ≡ x^q` on `O_{ℂ_p}` acts on its residue field as `y ↦ y^q`. -/
private theorem residueAut_eq_pow {σ : ℂ_[p] ≃ₐ[k] ℂ_[p]}
    (hσ : ∀ x, σ x ∈ PadicComplexInt p ↔ x ∈ PadicComplexInt p) {q : ℕ}
    (hq : ∀ x ∈ PadicComplexInt p, ‖σ x - x ^ q‖ < 1)
    (y : IsLocalRing.ResidueField (PadicComplexInt p)) : residueAut σ hσ y = y ^ q := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  rw [IsLocalRing.ResidueField.map_residue, ← map_pow, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_padicComplexInt_iff]
  exact hq x x.2

variable [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **A Frobenius lift over `K₀`** (`Standard.exists_padicComplex_frobeniusLift`): for `K₀/k`
finite in `ℂ_p`, an automorphism `σ` of `ℂ_p` over `K₀` preserving `O_{ℂ_p}`, and `q ≥ 2` with
`σ x ≡ x^q` modulo the maximal ideal of `O_{ℂ_p}`. -/
theorem exists_frobeniusLift_padicComplex (K₀ : IntermediateField k ℂ_[p])
    (hK₀ : FiniteDimensional k K₀) :
    ∃ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ x ∈ K₀, σ x = x) ∧
      (∀ x, σ x ∈ PadicComplexInt p ↔ x ∈ PadicComplexInt p) ∧
      ∃ q : ℕ, 2 ≤ q ∧ ∀ x ∈ PadicComplexInt p, ‖σ x - x ^ q‖ < 1 := by
  have h1 : FiniteDimensional ℚ_[p] K₀ := Module.Finite.trans k K₀
  have : FiniteDimensional ℚ_[p] (K₀.restrictScalars ℚ_[p]) := h1
  obtain ⟨σ, hσK, hσn, q, hq2, hq⟩ :=
    Standard.exists_padicComplex_frobeniusLift p (K₀.restrictScalars ℚ_[p])
  refine ⟨{ σ.toRingEquiv with commutes' := fun c => hσK _ (K₀.algebraMap_mem c) },
    fun x hx => hσK x hx, fun x => ?_, q, hq2, fun x hx => hq x ?_⟩
  · change σ x ∈ PadicComplexInt p ↔ x ∈ PadicComplexInt p
    rw [Standard.mem_padicComplexInt_iff, Standard.mem_padicComplexInt_iff, hσn]
  · exact (Standard.mem_padicComplexInt_iff x).mp hx

end Residue

/-! ### Points of the special fibre -/

section Points

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {κ : Type} [Field κ] {g : O →+* κ}

/-- A power of an endomorphism of `κ` over `O` is again over `O`. -/
private theorem pow_comp_eq {τ : κ →+* κ} (hτ : τ.comp g = g) (m : ℕ) : (τ ^ m).comp g = g := by
  induction m with
  | zero => exact RingHom.id_comp g
  | succ m ih => rw [pow_succ, RingHom.mul_def, RingHom.comp_assoc, hτ, ih]

/-- Iterating the action of `τ` on points is the action of `τ ^ m`. -/
private theorem pointMap_iterate (τ : κ →+* κ) (hτ : τ.comp g = g) (m : ℕ) (x : 𝒜.PointOf g) :
    (𝒜.pointMap τ hτ)^[m] x = 𝒜.pointMap (τ ^ m) (pow_comp_eq hτ m) x := by
  induction m generalizing x with
  | zero => exact (pointMap_id 𝒜 _ x).symm
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, pointMap_pointMap]
    rfl

end Points

/-! ### The Frobenius element -/

section Main

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **A Frobenius element acting on `U` as `1 + p E` with `E` injective** (`lem:splitcount`, draft
§4 l.294–300). For `K₀/k` finite in `ℂ_p` there is `σ ∈ Aut(ℂ_p/K₀)` preserving `O_{ℂ_p}` such that
`σ t − t ∈ L + p T` for all `t ∈ T`, and `σ t − t ∈ L` only for `t ∈ L`.

`σ = σ₀^m` for a Frobenius lift `σ₀` (`exists_frobeniusLift_padicComplex`) and `m ≥ 1` with `σ₀^m`
trivial on the finite group `𝒜₀[p](𝔽̄_p)`. A vector of `U` fixed by `σ` gives points of
`𝒜₀(𝔽̄_p)` fixed by `x ↦ x^{q^m}`, a finite set (`GoodModel.finite_fixed_pointOf`), so it is
killed by an integer, hence `0`. -/
theorem exists_galoisTate_sub_mem
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (K₀ : IntermediateField k ℂ_[p]) (hK₀ : FiniteDimensional k K₀) :
    ∃ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ x ∈ K₀, σ x = x) ∧
      (∀ x, σ x ∈ PadicComplexInt p ↔ x ∈ PadicComplexInt p) ∧
      (∀ t, galoisTate 𝒥 p σ t - t ∈ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p ⊔
        (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p))) ∧
      (∀ t, galoisTate 𝒥 p σ t - t ∈ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p →
        t ∈ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) := by
  classical
  obtain ⟨σ₀, hσ₀K, hσ₀O, q, hq2, hq⟩ := exists_frobeniusLift_padicComplex K₀ hK₀
  set 𝒜 := 𝒢.jac with h𝒜
  set L := connected 𝒥 z 𝒢 (comap_padicComplexInt p) p with hL
  set red := 𝒜.tateReduction (comap_padicComplexInt p) p with hred_def
  set G := 𝒜.PointOf (residueMap (comap_padicComplexInt (k := k) p)) with hG
  set τ₀ := residueAut σ₀ hσ₀O with hτ₀_def
  have hτ₀ : ∀ y, τ₀ y = y ^ q := residueAut_eq_pow hσ₀O hq
  have hτ₀g := residueAut_comp_residueMap (comap_padicComplexInt (k := k) p) σ₀ hσ₀O
  set P := 𝒜.pointMap τ₀ hτ₀g with hP
  set Φ : Module.End ℤ_[p] (𝒜.SpecialTate (comap_padicComplexInt p) p) :=
    TauCeti.TateModule.mapLinearMap P with hΦ
  set g := galoisTate 𝒥 p σ₀ with hg
  have hσ₀O' : ∀ x, σ₀⁻¹ x ∈ PadicComplexInt p ↔ x ∈ PadicComplexInt p := by
    intro x
    rw [← hσ₀O (σ₀⁻¹ x), AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  set g' := galoisTate 𝒥 p σ₀⁻¹ with hg'
  have hgg' : g' * g = 1 := by
    ext t
    rw [Module.End.mul_apply, hg', hg, ← galoisTate_mul_apply, inv_mul_cancel,
      galoisTate_one_apply]
    rfl
  have hg'g : g * g' = 1 := by
    ext t
    rw [Module.End.mul_apply, hg', hg, ← galoisTate_mul_apply, mul_inv_cancel,
      galoisTate_one_apply]
    rfl
  have hg'L : ∀ t ∈ L, g' t ∈ L := fun t ht => 𝒜.map_mem_connectedTate _ p σ₀⁻¹ hσ₀O' ht
  have hpowL : ∀ (h : Module.End ℤ_[p] (tate 𝒥 ℂ_[p] p)), (∀ t ∈ L, h t ∈ L) →
      ∀ n, ∀ t ∈ L, (h ^ n) t ∈ L := by
    intro h hh n
    induction n with
    | zero => intro t ht; exact ht
    | succ n ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hh t ht)
  have hmemL : ∀ t, t ∈ L ↔ red t = 0 := fun t => Iff.rfl
  have hred : ∀ t, red (g t) = Φ (red t) := fun t => 𝒜.tateReduction_map _ p σ₀ hσ₀O t
  have hredpow : ∀ n t, red ((g ^ n) t) = (Φ ^ n) (red t) := by
    intro n
    induction n with
    | zero => intro t; rfl
    | succ n ih =>
      intro t
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hred]
  have hsurj := Standard.tateReduction_surjective 𝒜 (comap_padicComplexInt (k := k) p) p
  have hfree := Standard.free_specialTate 𝒜 (comap_padicComplexInt (k := k) p) p
  have hΦproj : ∀ n j u, (TauCeti.TateModule.proj j ((Φ ^ n) u) : G) =
      (⇑P)^[n] (TauCeti.TateModule.proj j u : G) := by
    intro n j u
    rw [Module.End.pow_apply]
    exact proj_iterate_map P n j u
  -- the action on the finite group `𝒜₀[p](𝔽̄_p)` has finite order
  have hfin1 : Finite (TauCeti.TateModuleLevel p G 1) := by
    apply Nat.finite_of_card_ne_zero
    rw [Standard.card_tateModuleLevel_special 𝒜 (comap_padicComplexInt (k := k) p) p 1]
    exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  set P₁ := TauCeti.TateModule.levelMap (p := p) P 1 with hP₁
  obtain ⟨a, b, hab, heq⟩ : ∃ a b : ℕ, a < b ∧ (⇑P₁)^[a] = (⇑P₁)^[b] := by
    obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⇑P₁)^[n])
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  have hP₁iter : ∀ n (y : TauCeti.TateModuleLevel p G 1),
      ((⇑P₁)^[n] y : G) = (⇑P)^[n] (y : G) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      rfl
  set m := b - a with hm
  have hm1 : 1 ≤ m := by omega
  have hbam : b = a + m := by omega
  -- `σ₀ ^ m` is `1` on `U/pU`
  have hP1 : ∀ t, (g ^ m) t - t ∈ L ⊔ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p)) := by
    intro t
    have h0 : TauCeti.TateModule.proj 1 ((Φ ^ a) (red t) - (Φ ^ b) (red t)) = 0 := by
      apply Subtype.ext
      rw [map_sub, AddSubgroup.coe_sub, hΦproj, hΦproj, ← hP₁iter, ← hP₁iter, heq, sub_self]
      rfl
    obtain ⟨v, hv⟩ := exists_eq_smul_of_proj_one_eq_zero h0
    obtain ⟨w, rfl⟩ := hsurj v
    have hmem : (g ^ a) t - (g ^ b) t - (p : ℤ_[p]) • w ∈ L := by
      rw [hmemL, map_sub, map_sub, hredpow, hredpow, map_smul, hv, sub_self]
    have hcomm : Commute g' g := hgg'.trans hg'g.symm
    have hga : ∀ x, (g' ^ a) ((g ^ a) x) = x := by
      intro x
      rw [← Module.End.mul_apply, ← hcomm.mul_pow, hgg', one_pow]
      rfl
    have hmem' := hpowL g' hg'L a _ hmem
    rw [map_sub, map_sub, hga, hbam, pow_add, Module.End.mul_apply, hga, map_smul] at hmem'
    refine Submodule.mem_sup.mpr ⟨-(t - (g ^ m) t - (p : ℤ_[p]) • (g' ^ a) w), L.neg_mem hmem',
      (p : ℤ_[p]) • -((g' ^ a) w),
      Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top, ?_⟩
    rw [smul_neg]
    abel
  -- `Φ ^ m` has no nonzero fixed vector in `U`
  have hτpow : ∀ n y, (τ₀ ^ n) y = y ^ q ^ n := by
    intro n y
    rw [RingHom.coe_pow]
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, hτ₀, ← pow_mul, ← pow_succ]
  have hτmg := pow_comp_eq hτ₀g m
  have hfixfin : {y | (τ₀ ^ m) y = y}.Finite := by
    have hN : 1 < q ^ m := one_lt_pow₀ (by omega) (by omega)
    refine ((Polynomial.X ^ (q ^ m) - Polynomial.X :
      Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))).roots.toFinset.finite_toSet).subset
        ?_
    intro y hy
    have hy' : (τ₀ ^ m) y = y := hy
    rw [hτpow] at hy'
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hN)]
    simp [hy']
  have hHfin := 𝒜.finite_fixed_pointOf _ (τ₀ ^ m) hτmg hfixfin
  set Q := 𝒜.pointMap (τ₀ ^ m) hτmg with hQ
  set H := AddMonoidHom.eqLocus Q (AddMonoidHom.id G) with hH
  have hHfin' : Finite H := (hHfin.subset fun x hx => hx).to_subtype
  have hP2 : ∀ t, (g ^ m) t - t ∈ L → t ∈ L := by
    intro t ht
    rw [hmemL, map_sub, hredpow, sub_eq_zero] at ht
    rw [hmemL]
    have hu : ∀ j, (TauCeti.TateModule.proj j (red t) : G) ∈ H := by
      intro j
      show Q (TauCeti.TateModule.proj j (red t) : G) = (TauCeti.TateModule.proj j (red t) : G)
      rw [hQ, ← pointMap_iterate 𝒜 τ₀ hτ₀g m, ← hP, ← hΦproj, ht]
    have hNu : Nat.card H • red t = 0 := by
      ext j : 1
      apply Subtype.ext
      rw [map_nsmul, AddSubgroup.coe_nsmul, map_zero, AddSubgroup.coe_zero]
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨_, hu j⟩ : H)))
    have hN : (Nat.card H : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p]] at hNu
    exact (smul_eq_zero.mp hNu).resolve_left hN
  have hiterO : ∀ n x, (⇑σ₀)^[n] x ∈ PadicComplexInt p ↔ x ∈ PadicComplexInt p := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply, ih, hσ₀O]
  refine ⟨σ₀ ^ m, fun x hx => ?_, fun x => ?_, fun t => ?_, fun t ht => ?_⟩
  · rw [AlgEquiv.coe_pow]
    exact Function.iterate_fixed (hσ₀K x hx) m
  · rw [AlgEquiv.coe_pow]
    exact hiterO m x
  · rw [galoisTate_pow_eq]
    exact hP1 t
  · rw [galoisTate_pow_eq] at ht
    exact hP2 t ht

end Main

end SectionConjecture.SplitLocal
