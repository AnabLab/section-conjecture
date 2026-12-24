import SectionConjecture.Standard.CocycleRepresentatives
import SectionConjecture.Standard.LocalKummer
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# `H¹(G_L, T_pA)` is finitely generated over `ℤ_p`

Let `A` be an abelian variety over a field `k` of characteristic zero, `L ⊇ k` a field and `p` a
prime. If `H¹(G_L, A[p])` is finite, then `H¹(G_L, T_pA)` is a finitely generated `ℤ_p`-module
(`finite_tateRep_H1_of_finite`). For a nonarchimedean local field `L` of characteristic zero the
hypothesis holds by TauCeti's finiteness of the local Galois cohomology of finite modules
(`TauCeti.ClassFieldTheory.finite_continuousCohomology_of_le_one`), which gives
`finite_tateRep_H1_of_isNonarchimedeanLocalField`.

The argument is Nakayama's lemma for `p`-adically complete modules, on cocycles. Choose finitely
many continuous cocycles `s_i` whose reductions represent every class of `H¹(G_L, A[p])` that comes
from `T_pA`. For every continuous cocycle `z`, the cocycle `z - s_i - d t` takes values in
`p T_pA = ker(T_pA → A[p])` for suitable `i` and `t ∈ T_pA`, so it is `p` times a continuous
cocycle. So the map `(c, t) ↦ ∑ c_i s_i + d t` from `ℤ_p^ι × T_pA` to the continuous cocycles is
onto modulo `p`. Its source is `p`-adically complete and its target `p`-adically separated, so it
is onto (`surjective_of_mkQ_comp_surjective`), and the classes of the `s_i` span `H¹(G_L, T_pA)`.

In `T_pA` the `p`-adic filtration is the filtration by the kernels of the projections
`T_pA → A[p^n]` (`proj_eq_zero_iff`).

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), §2.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §2.7.
-/

open TauCeti SAV IsLocalRing

namespace SectionConjecture.Standard

noncomputable section

/-! ### The `p`-adic filtration of a `ℤ_p`-module -/

section Padic

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

/-- The `n`-th step of the adic filtration of a `ℤ_p`-module consists of the multiples of `p^n`. -/
theorem mem_maximalIdeal_pow_smul_top_iff (n : ℕ) (x : M) :
    x ∈ ((maximalIdeal ℤ_[p]) ^ n • ⊤ : Submodule ℤ_[p] M) ↔ ∃ y, (p : ℤ_[p]) ^ n • y = x := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem smodEq_maximalIdeal_pow_iff (n : ℕ) (x y : M) :
    x ≡ y [SMOD ((maximalIdeal ℤ_[p]) ^ n • ⊤ : Submodule ℤ_[p] M)] ↔
      ∃ z, (p : ℤ_[p]) ^ n • z = x - y := by
  rw [SModEq.sub_mem, mem_maximalIdeal_pow_smul_top_iff]

/-- A product of `p`-adically precomplete modules is `p`-adically precomplete. -/
theorem isPrecomplete_prod {N : Type*} [AddCommGroup N] [Module ℤ_[p] N]
    [hM : IsPrecomplete (maximalIdeal ℤ_[p]) M] [hN : IsPrecomplete (maximalIdeal ℤ_[p]) N] :
    IsPrecomplete (maximalIdeal ℤ_[p]) (M × N) := by
  refine ⟨fun f hf ↦ ?_⟩
  obtain ⟨L₁, hL₁⟩ := hM.prec (f := fun n ↦ (f n).1) fun {m n} h ↦ by
    obtain ⟨z, hz⟩ := (smodEq_maximalIdeal_pow_iff _ _ _).1 (hf h)
    exact (smodEq_maximalIdeal_pow_iff _ _ _).2 ⟨z.1, by simpa using congrArg Prod.fst hz⟩
  obtain ⟨L₂, hL₂⟩ := hN.prec (f := fun n ↦ (f n).2) fun {m n} h ↦ by
    obtain ⟨z, hz⟩ := (smodEq_maximalIdeal_pow_iff _ _ _).1 (hf h)
    exact (smodEq_maximalIdeal_pow_iff _ _ _).2 ⟨z.2, by simpa using congrArg Prod.snd hz⟩
  refine ⟨(L₁, L₂), fun n ↦ ?_⟩
  obtain ⟨z₁, hz₁⟩ := (smodEq_maximalIdeal_pow_iff _ _ _).1 (hL₁ n)
  obtain ⟨z₂, hz₂⟩ := (smodEq_maximalIdeal_pow_iff _ _ _).1 (hL₂ n)
  exact (smodEq_maximalIdeal_pow_iff _ _ _).2 ⟨(z₁, z₂), Prod.ext (by simpa using hz₁)
    (by simpa using hz₂)⟩

/-- `ℤ_p^ι` is `p`-adically precomplete. -/
theorem isPrecomplete_pi (ι : Type*) : IsPrecomplete (maximalIdeal ℤ_[p]) (ι → ℤ_[p]) := by
  refine ⟨fun f hf ↦ ?_⟩
  have h (i : ι) := (inferInstance : IsPrecomplete (maximalIdeal ℤ_[p]) ℤ_[p]).prec
    (f := fun n ↦ f n i) fun {m n} hmn ↦ by
      obtain ⟨z, hz⟩ := (smodEq_maximalIdeal_pow_iff _ _ _).1 (hf hmn)
      exact (smodEq_maximalIdeal_pow_iff _ _ _).2 ⟨z i, by simpa using congrFun hz i⟩
  choose L hL using h
  refine ⟨L, fun n ↦ (smodEq_maximalIdeal_pow_iff _ _ _).2 ?_⟩
  choose z hz using fun i ↦ (smodEq_maximalIdeal_pow_iff _ _ _).1 (hL i n)
  exact ⟨z, funext fun i ↦ by simpa using hz i⟩

end Padic

/-! ### The `p`-adic filtration of a Tate module -/

namespace TateModule

variable {p : ℕ} [Fact p.Prime] {B : Type*} [AddCommGroup B]

theorem natCast_pow_smul (n : ℕ) (y : TateModule p B) :
    (p : ℤ_[p]) ^ n • y = (p ^ n : ℕ) • y := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]

/-- The kernel of `T_p B → B[p^n]` consists of the multiples of `p^n`. -/
theorem proj_eq_zero_iff (n : ℕ) (x : TateModule p B) :
    TateModule.proj n x = 0 ↔ ∃ y, (p : ℤ_[p]) ^ n • y = x := by
  constructor
  · intro hx
    have hmem (m : ℕ) : (TateModule.proj (m + n) x : B) ∈
        AddSubgroup.torsionBy B ((p ^ m : ℕ) : ℤ) := by
      apply AddSubgroup.torsionBy.nsmul_iff.mpr
      rw [add_comm, ← TateModule.coe_proj_eq_pow_nsmul, hx]
      rfl
    refine ⟨TateModule.mk (fun m ↦ ⟨_, hmem m⟩) fun m ↦ Subtype.ext ?_, ?_⟩
    · have h := congrArg Subtype.val (TateModule.proj_succ x (m + n))
      rw [tateModuleTransition_apply] at h
      rw [tateModuleTransition_apply]
      change p • (TateModule.proj (m + 1 + n) x : B) = (TateModule.proj (m + n) x : B)
      rw [show m + 1 + n = m + n + 1 by omega]
      exact h
    · rw [natCast_pow_smul]
      refine TateModule.ext fun m ↦ Subtype.ext ?_
      rw [map_nsmul, AddSubgroup.coe_nsmul]
      change p ^ n • (TateModule.proj (m + n) x : B) = _
      rw [TateModule.coe_proj_eq_pow_nsmul x m n, add_comm]
  · rintro ⟨y, rfl⟩
    rw [natCast_pow_smul, map_nsmul]
    exact AddSubgroup.torsionBy.nsmul _

theorem eq_zero_of_p_smul_eq_zero {y : TateModule p B} (hy : (p : ℤ_[p]) • y = 0) : y = 0 := by
  refine TateModule.ext fun m ↦ ?_
  have h := TateModule.proj_succ y m
  rw [← h, map_zero]
  apply Subtype.ext
  rw [tateModuleTransition_apply, ← AddSubgroup.coe_nsmul, ← map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℤ_[p], hy, map_zero]
  rfl

/-- The Tate module is `p`-adically precomplete. -/
instance isPrecomplete : IsPrecomplete (maximalIdeal ℤ_[p]) (TateModule p B) := by
  refine ⟨fun f hf ↦ ?_⟩
  have hproj {m n : ℕ} (h : m ≤ n) : TateModule.proj m (f m) = TateModule.proj m (f n) := by
    obtain ⟨z, hz⟩ := (smodEq_maximalIdeal_pow_iff _ _ _).1 (hf h)
    rw [← sub_eq_zero, ← map_sub, proj_eq_zero_iff]
    exact ⟨z, hz⟩
  refine ⟨TateModule.mk (fun k ↦ TateModule.proj k (f k)) fun k ↦ ?_, fun n ↦ ?_⟩
  · rw [hproj k.le_succ, TateModule.proj_succ]
  · refine (smodEq_maximalIdeal_pow_iff _ _ _).2 ((proj_eq_zero_iff _ _).1 ?_)
    rw [map_sub, TateModule.proj_mk, sub_self]

end TateModule

/-! ### Linearity of cocycle classes -/

section Linear

variable {R G : Type*} [CommRing R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {X : TopRep R G} (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2)

theorem cocycleClass_smul (r : R) (c : contZ1 X) :
    cocycleClass hX (r • c) = r • cocycleClass hX c := by
  have h : toKer hX (r • c) = r • toKer hX c :=
    Subtype.ext (Subtype.ext (ContinuousMap.ext fun g ↦ ContinuousMap.ext fun h ↦ by
      change X.ρ g (((r • c : contZ1 X) : G → X) (g⁻¹ * h)) = r • X.ρ g ((c : G → X) (g⁻¹ * h))
      simp))
  rw [cocycleClass_apply, cocycleClass_apply, h, map_smul, map_smul]

/-- `cocycleClass` as a linear map. -/
def cocycleClassₗ : contZ1 X →ₗ[R] continuousCohomology 1 X where
  toFun := cocycleClass hX
  map_add' := map_add _
  map_smul' := cocycleClass_smul hX

/-- Coboundaries `g ↦ g • t - t`, as a linear map into the continuous cocycles. -/
def coboundaryₗ : X →ₗ[R] contZ1 X where
  toFun t := ⟨_, coboundary_mem_contZ1 hX t⟩
  map_add' t u := Subtype.ext (funext fun g ↦ by
    change X.ρ g (t + u) - (t + u) = (X.ρ g t - t) + (X.ρ g u - u)
    rw [map_add]; abel)
  map_smul' r t := Subtype.ext (funext fun g ↦ by
    change X.ρ g (r • t) - r • t = r • (X.ρ g t - t)
    rw [map_smul, smul_sub])

end Linear

/-! ### Finite generation from finiteness modulo `p` -/

variable {k : Type} [Field k] {A : AbVar k} {L : Type} [Field L] [Algebra k L]
  {p : ℕ} [Fact p.Prime]

local notation "G" => Field.absoluteGaloisGroup L

/-- A continuous cocycle with values in `p T_pA` is `p` times a continuous cocycle. -/
theorem exists_p_smul_eq_of_proj_one_eq_zero (u : contZ1 (tateRep A L p))
    (hu : ∀ g, TateModule.proj 1 ((u : G → tateRep A L p) g : TateMod A L p) = 0) :
    ∃ w : contZ1 (tateRep A L p), (p : ℤ_[p]) • w = u := by
  choose w₀ hw₀ using fun g ↦ (TateModule.proj_eq_zero_iff 1 _).1 (hu g)
  let w : G → tateRep A L p := w₀
  have hw (g : G) : (p : ℤ_[p]) • w g = (u : G → tateRep A L p) g := by
    have h := hw₀ g
    rw [pow_one] at h
    exact h
  have hlev (m : ℕ) (g : G) : (TateModule.proj m (w g) : A.Point (AlgebraicClosure L)) =
      TateModule.proj (m + 1) ((u : G → tateRep A L p) g : TateMod A L p) := by
    rw [← hw g, ← TateModule.proj_succ, tateModuleTransition_apply, ← AddSubgroup.coe_nsmul,
      ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    rfl
  have hcont : Continuous w := by
    refine TateModule.continuous_iff.2 fun m ↦ ?_
    refine IsLocallyConstant.desc _ (Subtype.val) ?_ Subtype.val_injective
    have := ((TateModule.isLocallyConstant_proj (p := p)
      (A := A.Point (AlgebraicClosure L)) (m + 1)).comp_continuous
        ((mem_contZ1_iff.mp u.2).1)).comp Subtype.val
    convert this using 1
    funext g
    exact hlev m g
  refine ⟨⟨w, hcont, fun g h ↦ TateModule.eq_zero_of_p_smul_eq_zero ?_ |> sub_eq_zero.mp⟩, ?_⟩
  · change (p : ℤ_[p]) • (w (g * h) - (w g + (tateRep A L p).ρ g (w h))) = 0
    rw [smul_sub, smul_add, ← map_smul]
    change (p : ℤ_[p]) • w (g * h) - ((p : ℤ_[p]) • w g +
      (tateRep A L p).ρ g ((p : ℤ_[p]) • w h)) = 0
    rw [hw, hw, hw, sub_eq_zero]
    exact (mem_contZ1_iff.mp u.2).2 g h
  · exact Subtype.ext (funext hw)

/-- **Finite generation of `H¹(G_L, T_pA)` from a finite set of cocycles modulo `p`.** If finitely
many continuous cocycles `s_i` represent, up to coboundaries, every continuous cocycle modulo `p`,
then their classes span `H¹(G_L, T_pA)`. -/
theorem finite_tateRep_H1_of_forall_exists {ι : Type} [Finite ι] (s : ι → contZ1 (tateRep A L p))
    (hs : ∀ z : contZ1 (tateRep A L p), ∃ i, ∃ t : tateRep A L p, ∀ g,
      TateModule.proj 1 (((z : G → tateRep A L p) g - (s i : G → tateRep A L p) g -
        ((tateRep A L p).ρ g t - t) : tateRep A L p) : TateMod A L p) = 0) :
    Module.Finite ℤ_[p] (continuousCohomology 1 (tateRep A L p)) := by
  have := Fintype.ofFinite ι
  have hT := continuous_tateRep A L p
  have : IsPrecomplete (maximalIdeal ℤ_[p]) (ι → ℤ_[p]) := isPrecomplete_pi ι
  have : IsPrecomplete (maximalIdeal ℤ_[p]) ((ι → ℤ_[p]) × tateRep A L p) :=
    isPrecomplete_prod (M := ι → ℤ_[p]) (N := TateMod A L p)
      (hN := TateModule.isPrecomplete (p := p) (B := A.Point (AlgebraicClosure L)))
  have : IsHausdorff (maximalIdeal ℤ_[p]) (contZ1 (tateRep A L p)) := by
    refine ⟨fun x hx ↦ Subtype.ext (funext fun g ↦ TateModule.ext fun n ↦ ?_)⟩
    obtain ⟨y, hy⟩ := (smodEq_maximalIdeal_pow_iff n x 0).1 (hx n)
    rw [sub_zero] at hy
    refine (TateModule.proj_eq_zero_iff (B := A.Point (AlgebraicClosure L)) n _).2
      ⟨(y : G → tateRep A L p) g, ?_⟩
    rw [← hy]
    rfl
  let f : ((ι → ℤ_[p]) × tateRep A L p) →ₗ[ℤ_[p]] contZ1 (tateRep A L p) :=
    (Fintype.linearCombination ℤ_[p] s).comp (LinearMap.fst _ _ _) +
      (coboundaryₗ hT).comp (LinearMap.snd _ _ _)
  have hf : Function.Surjective f := by
    refine surjective_of_mkQ_comp_surjective (I := maximalIdeal ℤ_[p]) fun y ↦ ?_
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨i, t, ht⟩ := hs z
    classical
    have hfi : f (Pi.single i 1, t) = s i + coboundaryₗ hT t := by
      simp [f, Fintype.linearCombination_apply_single]
    obtain ⟨w, hw⟩ := exists_p_smul_eq_of_proj_one_eq_zero (z - f (Pi.single i 1, t)) fun g ↦ by
      rw [hfi]
      refine Eq.trans (congrArg (TateModule.proj (p := p) (A := A.Point (AlgebraicClosure L)) 1)
        ?_) (ht g)
      change (z : G → tateRep A L p) g - ((s i : G → tateRep A L p) g +
        ((tateRep A L p).ρ g t - t)) = _
      abel
    refine ⟨(Pi.single i 1, t), ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, ← neg_mem_iff, neg_sub, ← hw]
    · exact Submodule.smul_mem_smul (by
        rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _)
        Submodule.mem_top
  refine Module.Finite.of_surjective
    ((cocycleClassₗ hT).comp (Fintype.linearCombination ℤ_[p] s)) fun x ↦ ?_
  obtain ⟨z, rfl⟩ := cocycleClass_surjective hT x
  obtain ⟨⟨c, t⟩, rfl⟩ := hf z
  refine ⟨c, ?_⟩
  change cocycleClassₗ hT _ = cocycleClassₗ hT (_ + _)
  rw [map_add]
  change _ = _ + cocycleClass hT ⟨_, coboundary_mem_contZ1 hT t⟩
  rw [cocycleClass_coboundary, add_zero]
  rfl

/-! ### The level `A[p]` as a discrete Galois module -/

section Level

variable (A L p)

/-- `A[p](L̄)`, with the discrete topology. -/
def TorsLevel : Type := TateModuleLevel p (A.Point (AlgebraicClosure L)) 1

instance : AddCommGroup (TorsLevel A L p) :=
  inferInstanceAs (AddCommGroup (TateModuleLevel p (A.Point (AlgebraicClosure L)) 1))

instance : Module (ZMod (p ^ 1)) (TorsLevel A L p) :=
  inferInstanceAs (Module (ZMod (p ^ 1)) (TateModuleLevel p (A.Point (AlgebraicClosure L)) 1))

instance : TopologicalSpace (TorsLevel A L p) := ⊥

instance : DiscreteTopology (TorsLevel A L p) := ⟨rfl⟩

instance : IsTopologicalAddGroup (TorsLevel A L p) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

instance : ContinuousSMul (ZMod (p ^ 1)) (TorsLevel A L p) := ⟨continuous_of_discreteTopology⟩

/-- The action of `σ ∈ G_L` on `A[p]`. -/
def torsAction (σ : G) : TorsLevel A L p →L[ZMod (p ^ 1)] TorsLevel A L p :=
  ⟨(TateModule.levelMap (p := p) (A.act (K := L) σ) 1).toZModLinearMap (p ^ 1),
    continuous_of_discreteTopology⟩

/-- **`A[p](L̄)` as a discrete representation** of `G_L` over `ℤ/p`. -/
def torsRep : TopRep (ZMod (p ^ 1)) G :=
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun := torsAction A L p
      map_one' := ContinuousLinearMap.ext fun _ ↦ Subtype.ext (A.act_one (K := L) _)
      map_mul' σ τ := ContinuousLinearMap.ext fun _ ↦ Subtype.ext (A.act_mul (K := L) σ τ _) })

instance : DiscreteTopology (torsRep A L p) := inferInstanceAs (DiscreteTopology (TorsLevel A L p))

instance [CharZero k] : Finite (torsRep A L p) := by
  have hp := (Fact.out : p.Prime).pos
  have : Finite {x : A.Point (AlgebraicClosure L) // (p ^ 1 : ℕ) • x = 0} :=
    (PowAPI.finite A (AlgebraicClosure L) (pow_pos hp 1)).to_subtype
  exact Finite.of_injective
    (fun x : TateModuleLevel p (A.Point (AlgebraicClosure L)) 1 ↦
      (⟨x.val, AddSubgroup.torsionBy.nsmul_iff.mp x.property⟩ :
        {x : A.Point (AlgebraicClosure L) // (p ^ 1 : ℕ) • x = 0}))
    (fun _ _ e ↦ Subtype.ext (congrArg Subtype.val e))

omit [Fact p.Prime] in
theorem isLocallyConstant_torsRep (x : torsRep A L p) :
    IsLocallyConstant fun σ : G ↦ (torsRep A L p).ρ σ x :=
  IsLocallyConstant.desc (fun σ : G ↦ ((torsRep A L p).ρ σ x :
      TateModuleLevel p (A.Point (AlgebraicClosure L)) 1)) Subtype.val
    (A.continuous_action (K := L) (x : TateModuleLevel p (A.Point (AlgebraicClosure L)) 1).val)
    Subtype.val_injective

omit [Fact p.Prime] in
/-- The action of `G_L` on `A[p]` is jointly continuous. -/
theorem continuous_torsRep :
    Continuous fun q : G × torsRep A L p ↦ (torsRep A L p).ρ q.1 q.2 :=
  continuous_prod_of_discrete_right.2 fun x ↦ (isLocallyConstant_torsRep A L p x).continuous

omit [Fact p.Prime] in
/-- `A[p]` is a smooth discrete `G_L`-module. -/
theorem isSmoothDiscrete_torsRep : IsSmoothDiscrete (ZMod (p ^ 1)) (torsRep A L p) where
  discreteTopology := inferInstance
  stabilizer_isOpen x := (isLocallyConstant_torsRep A L p x).isOpen_fiber x

/-- The reduction `T_pA → A[p]`, the projection to the first level. -/
def red : tateRep A L p →+ torsRep A L p := TateModule.proj 1

theorem isLocallyConstant_red : IsLocallyConstant (red A L p) :=
  TateModule.isLocallyConstant_proj 1

theorem red_ρ (σ : G) (x : tateRep A L p) :
    red A L p ((tateRep A L p).ρ σ x) = (torsRep A L p).ρ σ (red A L p x) :=
  rfl

/-- Reduction modulo `p` of a continuous cocycle with values in `T_pA`. -/
def reduceZ1 : contZ1 (tateRep A L p) →+ contZ1 (torsRep A L p) where
  toFun z := ⟨fun g ↦ red A L p ((z : G → tateRep A L p) g),
    IsLocallyConstant.continuous
      ((isLocallyConstant_red A L p).comp_continuous (mem_contZ1_iff.mp z.2).1),
    fun g h ↦ by
      dsimp only
      rw [(mem_contZ1_iff.mp z.2).2 g h, map_add, red_ρ]⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero (red A L p))
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add (red A L p) _ _)

variable {A L p}

/-- **Finite generation of `H¹(G_L, T_pA)` from the finiteness of `H¹(G_L, A[p])`.** -/
theorem finite_tateRep_H1_of_finite [CharZero k]
    (hfin : Finite (continuousCohomology 1 (torsRep A L p))) :
    Module.Finite ℤ_[p] (continuousCohomology 1 (tateRep A L p)) := by
  let Φ := (cocycleClass (continuous_torsRep A L p)).comp (reduceZ1 A L p)
  refine finite_tateRep_H1_of_forall_exists (ι := Set.range Φ) (fun i ↦ i.2.choose)
    fun z ↦ ⟨⟨Φ z, z, rfl⟩, ?_⟩
  set s := (⟨Φ z, z, rfl⟩ : Set.range Φ).2.choose
  have hs : Φ s = Φ z := (⟨Φ z, z, rfl⟩ : Set.range Φ).2.choose_spec
  have h0 : cocycleClass (continuous_torsRep A L p) (reduceZ1 A L p (z - s)) = 0 := by
    change Φ (z - s) = 0
    rw [map_sub, hs, sub_self]
  obtain ⟨tb, htb⟩ := coboundary_of_cocycleClass_eq_zero _ _ h0
  obtain ⟨r, hr⟩ := AV.tate_card A (AlgebraicClosure L) p
  obtain ⟨t, ht'⟩ : ∃ t : tateRep A L p, red A L p t = tb := TateModule.proj_surjective
    (TateModule.tateModuleTransition_surjective_of_natCard (Fact.out : p.Prime).ne_zero hr) 1 tb
  refine ⟨t, fun g ↦ ?_⟩
  change red A L p ((z : G → tateRep A L p) g - (s : G → tateRep A L p) g -
    ((tateRep A L p).ρ g t - t)) = 0
  rw [map_sub, map_sub (red A L p) ((tateRep A L p).ρ g t), red_ρ, ht']
  exact sub_eq_zero.2 (htb g)

/-- **`H¹(G_L, T_pA)` is finitely generated over `ℤ_p`** for a nonarchimedean local field `L` of
characteristic zero: `H¹(G_L, A[p])` is finite by TauCeti's
`TauCeti.ClassFieldTheory.finite_continuousCohomology_of_le_one`. -/
theorem finite_tateRep_H1_of_isNonarchimedeanLocalField [CharZero k] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L] :
    Module.Finite ℤ_[p] (continuousCohomology 1 (tateRep A L p)) :=
  finite_tateRep_H1_of_finite (TauCeti.ClassFieldTheory.finite_continuousCohomology_of_le_one
    (n := p ^ 1) (Nat.cast_ne_zero.2 (pow_ne_zero 1 (Fact.out : p.Prime).ne_zero))
    (torsRep A L p) (isSmoothDiscrete_torsRep A L p) le_rfl)

end Level

end

end SectionConjecture.Standard
