import SectionConjecture.Standard.AbelIso
import SectionConjecture.Standard.MultiplicativeTate
import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist

/-!
# The Weil pairing of Abel data on Tate modules

For Abel data `ab : AbelIso hF M` over an algebraically closed field `Ω` of characteristic zero:

* `AbelIso.tateForm`: the pairing `T_pM × T_pM → ℤ_p(1)`, `(x, y) ↦ (e_{p^m}(x_m, y_m))_m`;
* `AbelIso.tateForm_map`: for `M = A(Ω)` with `A` an abelian variety over a subfield `K` and Abel
  sums equivariant under `Aut(Ω/K)`, `e(σ x, σ y) = χ(σ) e(x, y)` with `χ` the cyclotomic character;
* `AbelIso.tateForm_eq_zero_of_mem_multTate`: over `ℂ_p`, the connected part `L` of the Tate module
  of an abelian variety with good reduction is orthogonal to `T_mult`;
* `AbelIso.exists_forall_mem_weilPairing_eq_zero`: `e_p` separates a subgroup `H` of a finite
  `M[p]` from the points outside `H`.

`GaloisAbelData.tatePairing` (`Standard/TatePairing.lean`) is the same construction for an algebraic
closure of `K`; here `Ω` can be larger, for example `ℂ_p`. That file is not imported, since it
brings in the Galois cohomology of `Standard/TateDuality.lean`.
-/

open TauCeti TauCeti.Divisor SectionConjecture.WeilPairing SectionConjecture.AbelKummer

namespace SectionConjecture.Standard.AbelIso

noncomputable section

section Form

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {hF : IsFunctionField Ω F}
  [IsAlgClosed Ω] {M : Type*} [AddCommGroup M] (ab : AbelIso hF M)

theorem weilPairing_add_swap (n : ℕ) [NeZero (n : Ω)] (x y : AddSubgroup.torsionBy M (n : ℤ)) :
    ab.weilPairing n x y + ab.weilPairing n y x = 0 :=
  WeilPairing.weilPairing_add_swap _ _

theorem weilPairing_eq_zero_comm (n : ℕ) [NeZero (n : Ω)]
    {x y : AddSubgroup.torsionBy M (n : ℤ)} :
    ab.weilPairing n x y = 0 ↔ ab.weilPairing n y x = 0 :=
  WeilPairing.weilPairing_eq_zero_iff_comm

/-- `e_n(x, y)` depends on `n` only through its value. -/
theorem weilPairing_eq_zero_of_eq {n N : ℕ} (h : N = n) [NeZero (n : Ω)] [NeZero (N : Ω)]
    {x y : AddSubgroup.torsionBy M (n : ℤ)} {x' y' : AddSubgroup.torsionBy M (N : ℤ)}
    (hx : (x' : M) = x) (hy : (y' : M) = y) (h0 : ab.weilPairing N x' y' = 0) :
    ab.weilPairing n x y = 0 := by
  subst h
  rwa [Subtype.ext hx, Subtype.ext hy] at h0

/-- **`e_p` separates subgroups of `M[p]` from points** (`splitlocal.tex` l.98–104): if `M[p]` is
finite and `t ∉ H ⊆ M[p]`, some `P ∈ M[p]` is orthogonal to `H` and not to `t`. Indeed
`P ↦ e_p(·, P)` embeds the finite `𝔽_p`-vector space `M[p]` into its dual, so it is onto the
dual. -/
theorem exists_forall_mem_weilPairing_eq_zero (p : ℕ) [Fact p.Prime] [NeZero (p : Ω)]
    [Finite (AddSubgroup.torsionBy M (p : ℤ))] (H : AddSubgroup (AddSubgroup.torsionBy M (p : ℤ)))
    {t : AddSubgroup.torsionBy M (p : ℤ)} (ht : t ∉ H) :
    ∃ P, (∀ x ∈ H, ab.weilPairing p x P = 0) ∧ ab.weilPairing p t P ≠ 0 := by
  let V := AddSubgroup.torsionBy M (p : ℤ)
  let : Module (ZMod p) V := AddSubgroup.torsionBy.zmodModule
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hcard : Nat.card (Additive (rootsOfUnity p Ω)) = p :=
    (Nat.card_congr Additive.toMul).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω p)
  let i : Additive (rootsOfUnity p Ω) ≃+ ZMod p :=
    (zmodAddCyclicAddEquiv inferInstance).symm.trans (ZMod.ringEquivCongr hcard).toAddEquiv
  let B : V →ₗ[ZMod p] Module.Dual (ZMod p) V := AddMonoidHom.toZModLinearMap p
    { toFun := fun P ↦ AddMonoidHom.toZModLinearMap p
        (i.toAddMonoidHom.comp ((ab.weilPairing p).flip P))
      map_zero' := by ext; simp
      map_add' := fun P Q ↦ by ext; simp }
  have hB (P x : V) : B P x = i (ab.weilPairing p x P) := rfl
  have hinj : Function.Injective B := (injective_iff_map_eq_zero B).2 fun P hP ↦
    ab.weilPairing_nondegenerate p P fun y ↦ (ab.weilPairing_eq_zero_comm p).1 <|
      i.injective (by rw [← hB, hP, map_zero, LinearMap.zero_apply])
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ZMod p) (V := V)).symm).1 hinj
  obtain ⟨f, hft, hfH⟩ := Submodule.exists_le_ker_of_notMem
    (p := AddSubgroup.toZModSubmodule p H) (v := t) ht
  obtain ⟨P, rfl⟩ := hsurj f
  exact ⟨P, fun x hx ↦ i.injective (by rw [← hB, map_zero]; exact hfH hx),
    fun h ↦ hft (by rw [hB, h, map_zero])⟩

variable [CharZero Ω] (p : ℕ) [Fact p.Prime]

/-- The Weil pairing `e_{p^m}` on `M[p^m]`, with values in `Ωˣ[p^m]`. -/
def tateLevel (m : ℕ) :
    TateModuleLevel p M m →+ TateModuleLevel p M m →+ TateModuleLevel p (Additive Ωˣ) m :=
  haveI := neZero_pow Ω (Kb := Ω) p m
  (ab.weilPairing (p ^ m)).compr₂
    (PadicTateTwist.levelAddEquivRootsOfUnity (p := p) (K := Ω) m).symm.toAddMonoidHom

theorem tateLevel_apply (m : ℕ) [NeZero ((p ^ m : ℕ) : Ω)] (x y : TateModuleLevel p M m) :
    ab.tateLevel p m x y =
      (PadicTateTwist.levelAddEquivRootsOfUnity m).symm (ab.weilPairing (p ^ m) x y) :=
  rfl

theorem tateLevel_compat (m : ℕ) (x y : TateModuleLevel p M (m + 1)) :
    tateModuleTransition p (Additive Ωˣ) m (ab.tateLevel p (m + 1) x y) =
      ab.tateLevel p m (tateModuleTransition p _ m x) (tateModuleTransition p _ m y) := by
  have := neZero_pow Ω (Kb := Ω) p m
  have := neZero_pow Ω (Kb := Ω) p (m + 1)
  apply Subtype.ext
  rw [tateModuleTransition_apply, ← AddSubgroup.coe_nsmul, ← map_nsmul, tateLevel_apply,
    tateLevel_apply, PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm,
    PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm]
  refine congrArg Additive.ofMul ?_
  exact ab.weilPairing_mul_left (pow_succ' p m) x (p • y) _ _
    (tateModuleTransition_apply p _ m x) (by simp)

/-- **The Weil pairing on Tate modules** `T_pM × T_pM → ℤ_p(1)`, `(x, y) ↦ (e_{p^m}(x_m, y_m))_m`,
for Abel data with values in `M`. -/
def tateForm : TateModule p M →ₗ[ℤ_[p]] TateModule p M →ₗ[ℤ_[p]] PadicTateTwist p Ω :=
  LinearMap.mk₂ ℤ_[p]
    (fun x y ↦ TateModule.mk (fun m ↦ ab.tateLevel p m (TateModule.proj m x) (TateModule.proj m y))
      fun m ↦ by rw [tateLevel_compat, TateModule.proj_succ, TateModule.proj_succ])
    (fun x₁ x₂ y ↦ TateModule.ext fun m ↦ by
      simp only [TateModule.proj_mk, map_add, AddMonoidHom.add_apply])
    (fun c x y ↦ TateModule.ext fun m ↦ by
      simp only [TateModule.proj_mk, TateModule.proj_smul]
      exact ZMod.map_smul ((ab.tateLevel p m).flip (TateModule.proj m y)) _ _)
    (fun x y₁ y₂ ↦ TateModule.ext fun m ↦ by simp only [TateModule.proj_mk, map_add])
    (fun c x y ↦ TateModule.ext fun m ↦ by
      simp only [TateModule.proj_mk, TateModule.proj_smul]
      exact ZMod.map_smul (ab.tateLevel p m (TateModule.proj m x)) _ _)

theorem proj_tateForm (m : ℕ) (x y : TateModule p M) :
    TateModule.proj m (ab.tateForm p x y) =
      ab.tateLevel p m (TateModule.proj m x) (TateModule.proj m y) :=
  rfl

/-- If `e(x, y) = 0` in `ℤ_p(1)`, then `e_{p^m}(x_m, y_m) = 0` for every `m`. -/
theorem weilPairing_proj_eq_zero {x y : TateModule p M} (h : ab.tateForm p x y = 0) (m : ℕ)
    [NeZero ((p ^ m : ℕ) : Ω)] :
    ab.weilPairing (p ^ m) (TateModule.proj m x) (TateModule.proj m y) = 0 := by
  apply (PadicTateTwist.levelAddEquivRootsOfUnity (p := p) (K := Ω) m).symm.injective
  rw [← tateLevel_apply, ← proj_tateForm, h, map_zero, map_zero]

end Form

section Equivariance

variable {K Ω F : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero Ω]
  [Field F] [Algebra Ω F] {hF : IsFunctionField Ω F} {A : SAV.AbVar K}
  (ab : AbelIso hF (A.Point Ω)) (p : ℕ) [Fact p.Prime]

/-- **The Weil pairing on Tate modules is equivariant**: if the Abel sums of degree-zero divisors
are equivariant under `σ ∈ Aut(Ω/K)`, extended to `F` by `τ`, then
`e(σ x, σ y) = χ(σ) e(x, y)`. -/
theorem tateForm_map (σ : Ω ≃ₐ[K] Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c))
    (hab : ∀ D, degree D = 0 → abelSum ab.α (transport σ.toRingEquiv τ hτ D) =
      A.map (σ : Ω →ₐ[K] Ω) (abelSum ab.α D)) (x y : TateModule p (A.Point Ω)) :
    ab.tateForm p (TateModule.mapLinearMap (A.map (σ : Ω →ₐ[K] Ω)) x)
        (TateModule.mapLinearMap (A.map (σ : Ω →ₐ[K] Ω)) y) =
      (cycloChar K Ω p σ : ℤ_[p]) • ab.tateForm p x y := by
  refine Eq.trans ?_ (PadicTateTwist.galoisRepresentation_apply_eq_smul σ (ab.tateForm p x y))
  refine TateModule.ext fun m ↦ Subtype.ext <| Additive.toMul.injective <| Units.ext ?_
  have := neZero_pow Ω (Kb := Ω) p m
  rw [PadicTateTwist.coe_tateModuleProj_galoisRepresentation]
  exact congrArg Units.val (ab.weilPairing_transport (p ^ m) σ.toRingEquiv τ hτ
    (A.map (σ : Ω →ₐ[K] Ω)) hab (TateModule.proj m x) (TateModule.proj m y))

end Equivariance

section Padic

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K] [Algebra K ℂ_[p]] [IsScalarTower ℚ_[p] K ℂ_[p]]

/-- **`T_mult` is orthogonal to the connected part** (`splitlocal.tex` l.98–104). For an abelian
variety `A` with good reduction over a finite extension `K` of `ℚ_p`, and Abel data with values in
`A(ℂ_p)` whose Abel sums are equivariant under `Aut(ℂ_p/K)`, the Weil pairing vanishes on
`L × T_mult`: for `t ∈ T_mult` and `τ` in the inertia group,
`χ(τ) e(τ x, t) = e(τ x, τ t) = χ(τ) e(x, t)`, so `e(·, t)` is invariant under inertia and vanishes
on `L` by Tate's theorem (`eq_zero_of_mem_connectedTate_of_inertia`). -/
theorem tateForm_eq_zero_of_mem_multTate {A : SAV.AbVar K} {O : ValuationSubring K}
    (𝒜 : A.GoodModel O) (hO : (PadicComplexInt p).comap (algebraMap K ℂ_[p]) = O)
    {F : Type} [Field F] [Algebra ℂ_[p] F] {hF : IsFunctionField ℂ_[p] F}
    (ab : AbelIso hF (A.Point ℂ_[p])) (aut : (ℂ_[p] ≃ₐ[K] ℂ_[p]) → F ≃+* F)
    (haut : ∀ σ c, aut σ (algebraMap ℂ_[p] F c) = algebraMap ℂ_[p] F (σ c))
    (hab : ∀ σ D, degree D = 0 →
      abelSum ab.α (transport σ.toRingEquiv (aut σ) (haut σ) D) =
        A.map (σ : ℂ_[p] →ₐ[K] ℂ_[p]) (abelSum ab.α D))
    {x t : TateModule p (A.Point ℂ_[p])} (hx : x ∈ 𝒜.connectedTate hO p)
    (ht : t ∈ multTate A (PadicComplexInt p) p) : ab.tateForm p x t = 0 := by
  obtain ⟨i⟩ := PadicTateTwist.nonempty_linearEquiv p ℂ_[p]
  refine i.map_eq_zero_iff.1 (eq_zero_of_mem_connectedTate_of_inertia p A 𝒜 hO
    (i.toLinearMap.comp ((ab.tateForm p).flip t)) (fun τ hτ y _ ↦ congrArg i ?_) hx)
  set σ : ℂ_[p] ≃ₐ[K] ℂ_[p] := τ.1
  have hσ : σ ∈ geomInertia K (PadicComplexInt p) := Subgroup.subset_normalClosure ⟨τ, hτ, rfl⟩
  have h := ab.tateForm_map p σ (aut σ) (haut σ) (hab σ) y t
  rw [mem_multTate.mp ht σ hσ, map_smul] at h
  exact smul_left_cancel (cycloChar K ℂ_[p] p σ) h

end Padic

end

end SectionConjecture.Standard.AbelIso
