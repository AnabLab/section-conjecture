import SectionConjecture.Standard.GaloisLocalization
import SectionConjecture.Standard.LocalKummer
import SectionConjecture.Standard.TateLogarithms

/-!
# Localization of classes with coefficients in the Tate module

Let `A` be an abelian variety over a field `K` with algebraic closure `K̄`, and `p` a prime. The
Tate module `T_pA(K̄) = lim A[p^n](K̄)` is a topological `ℤ_p`-representation of `Gal(K̄/K)`
(`globalTateRep`, jointly continuous by `continuous_globalTateRep`).

For a field `L` over `K`, for instance a completion `K_v`, and an embedding `ι : K̄ → L̄` over `K`,
the map `A.map ι` induces `T_pA(K̄) → T_pA(L̄)`, equivariant along the decomposition map
`decompHom ι : G_L → Gal(K̄/K)` (`tateComparison ι`). Restriction along `decompHom ι` followed by
this coefficient map is the localization

`locTate ι n : Hⁿ(Gal(K̄/K), T_pA(K̄)) ⟶ Hⁿ(G_L, T_pA(L̄))`,

whose target in degree one holds the local Kummer image `kummerImage A L p`
(`Standard/LocalKummer.lean`). The condition "`loc_v c` is in the integral Kummer image of
`J(K_v)^∧_p`" of Lemma 5.3 (`lem:kcost`, `splitglobal.tex` l.472–474) reads
`locTate ι 1 c ∈ kummerImage J K_v p`. This is item A10 (#577) of the list in #557.

For `K` of characteristic zero, the **global Kummer map** `globalKummer A Kb p : A(K) →+
H¹(Gal(K̄/K), T_pA(K̄))` sends `P` to the class of `σ ↦ (σ Q_n - Q_n)_n` for a division tower of
`P` in `A(K̄)`. It is compatible with the local one: `locTate ι 1 (globalKummer A Kb p P)` is the
local Kummer class of the image of `P` in `A(L)` (`locTate_globalKummer`), so the `ℤ_p`-span of the
global Kummer image localizes into the local Kummer image (`locTate_mem_kummerImage`). The
compatibility uses the naturality of cocycle classes, `map_cocycleClass`
(`Standard/ContinuousCocycles.lean`).

openai/math proves that `σ ↦ σ P` is locally constant on `Gal(AlgebraicClosure K/K)`
(`SAV.AbVar.continuous_action`); `isLocallyConstant_map_apply` is the same argument for `Gal(K̄/K)`
and any algebraic closure `K̄`, the one `GalS` is built on.
-/

open TauCeti SAV CategoryTheory Filter Topology

namespace SectionConjecture.Standard

noncomputable section

variable {K : Type} [Field K] (A : AbVar K) (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] (p : ℕ) [Fact p.Prime]

section Continuity

/-- In the Krull topology, `σ ↦ σ x` is locally constant. -/
theorem eventually_apply_eq_gal (τ : Gal(Kb/K)) (x : Kb) :
    ∀ᶠ σ : Gal(Kb/K) in 𝓝 τ, σ x = τ x := by
  have h1 : ∀ᶠ σ : Gal(Kb/K) in 𝓝 1, σ x = x := by
    refine (krullTopology_mem_nhds_one_iff ..).mpr ⟨IntermediateField.adjoin K {x},
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x), ?_⟩
    exact fun σ h ↦ (IntermediateField.mem_fixingSubgroup_iff ..).mp h x
      (IntermediateField.mem_adjoin_simple_self K x)
  have : Tendsto (fun σ ↦ τ⁻¹ * σ) (𝓝 τ) (𝓝 1) := by
    simpa using (continuous_id'.const_mul τ⁻¹).tendsto τ
  filter_upwards [this.eventually h1] with σ h
  calc σ x = (τ * (τ⁻¹ * σ)) x := by rw [mul_inv_cancel_left]
    _ = τ x := by rw [AlgEquiv.mul_apply, h]

variable {A Kb} in
/-- Points over `K̄` have open stabilizers in `Gal(K̄/K)`. -/
theorem isLocallyConstant_map_apply (P : A.Point Kb) :
    IsLocallyConstant fun σ : Gal(Kb/K) ↦ A.map σ.toAlgHom P := by
  obtain ⟨R, _, _, i, f, _, hf⟩ := point_in_patch (X := A.sch) (Additive.toMul P)
  obtain ⟨S, hS⟩ := (finiteType_patch i).out
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun τ ↦ ?_
  have h : ∀ᶠ σ : Gal(Kb/K) in 𝓝 τ, ∀ x ∈ S, σ (f x) = τ (f x) :=
    (eventually_all_finset S).mpr fun _ _ ↦ eventually_apply_eq_gal Kb τ _
  filter_upwards [h] with σ hσ
  have heq : σ.toAlgHom.comp f = τ.toAlgHom.comp f := AlgHom.ext_of_adjoin_eq_top hS hσ
  change Additive.ofMul (specMap σ.toAlgHom ≫ Additive.toMul P) =
    Additive.ofMul (specMap τ.toAlgHom ≫ Additive.toMul P)
  rw [← hf, ← Category.assoc, ← Category.assoc, ← specMap_comp, ← specMap_comp, heq]

end Continuity

/-- The action of `σ ∈ Gal(K̄/K)` on `T_pA(K̄)`. -/
def globalTateAction (σ : Gal(Kb/K)) :
    TateModule p (A.Point Kb) →L[ℤ_[p]] TateModule p (A.Point Kb) where
  toLinearMap := TateModule.mapLinearMap (A.map σ.toAlgHom)
  cont := TateModule.continuous_iff.2 fun n ↦
    (TateModule.isLocallyConstant_proj n).comp (TateModule.levelMap (A.map σ.toAlgHom) n)

/-- **The Tate module `T_pA(K̄)` as a topological representation** of `Gal(K̄/K)` over `ℤ_p`. -/
def globalTateRep : TopRep ℤ_[p] Gal(Kb/K) :=
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun := globalTateAction A Kb p
      map_one' := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (A.map_id _)
      map_mul' σ τ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (A.map_comp σ.toAlgHom τ.toAlgHom _) })

variable {A Kb p}

omit [IsAlgClosure K Kb] in
/-- The action on `T_pA(K̄)` is levelwise the action on points. -/
theorem proj_globalTateRep (σ : Gal(Kb/K)) (x : globalTateRep A Kb p) (n : ℕ) :
    (TateModule.proj n ((globalTateRep A Kb p).ρ σ x) : A.Point Kb) =
      A.map σ.toAlgHom (TateModule.proj n (x : TateModule p (A.Point Kb))) :=
  rfl

/-- For `K̄ = AlgebraicClosure K`, the action on `T_pA(K̄)` is `integralTateRep`, the Galois module
of the statement of Theorem 5.1 (#594). -/
theorem globalTateRep_eq_integralTateRep (σ : Gal(AlgebraicClosure K / K)) :
    ((globalTateRep A (AlgebraicClosure K) p).ρ σ).toLinearMap = integralTateRep A p σ :=
  rfl

variable (A Kb p)

/-- The action of `Gal(K̄/K)` on `T_pA(K̄)` is jointly continuous. -/
theorem continuous_globalTateRep :
    Continuous fun q : Gal(Kb/K) × globalTateRep A Kb p ↦ (globalTateRep A Kb p).ρ q.1 q.2 := by
  refine TateModule.continuous_iff.2 fun n ↦ (IsLocallyConstant.iff_eventually_eq _).2 ?_
  rintro ⟨σ, x⟩
  filter_upwards [((isLocallyConstant_map_apply
      (TateModule.proj n (x : TateModule p (A.Point Kb)) : A.Point Kb)).eventually_eq
        σ).prodMk_nhds ((TateModule.isLocallyConstant_proj n).eventually_eq x)] with q hq
  apply Subtype.ext
  rw [proj_globalTateRep, proj_globalTateRep, hq.2]
  exact hq.1

variable {A Kb p} {L : Type} [Field L] [Algebra K L]

/-- `A.map ι` is equivariant along the decomposition map of `ι`. -/
theorem act_map_decompHom (ι : Kb →ₐ[K] AlgebraicClosure L) (σ : Field.absoluteGaloisGroup L)
    (P : A.Point Kb) :
    A.act (K := L) σ (A.map ι P) = A.map ι (A.map (decompHom ι σ).toAlgHom P) := by
  change A.map ((AlgEquiv.toAlgHom σ).restrictScalars K) (A.map ι P) = _
  rw [← A.map_comp, ← A.map_comp, show ι.comp (decompHom ι σ).toAlgHom =
    ((AlgEquiv.toAlgHom σ).restrictScalars K).comp ι from
      AlgHom.ext fun y ↦ decompHom_spec ι σ y]

/-- **The comparison** `T_pA(K̄) → T_pA(L̄)` induced by `ι : K̄ → L̄`, a morphism of
representations of `G_L` when `Gal(K̄/K)` acts through the decomposition map of `ι`. -/
def tateComparison (ι : Kb →ₐ[K] AlgebraicClosure L) :
    TopRep.res (decompHom ι : Field.absoluteGaloisGroup L →* Gal(Kb/K)) (globalTateRep A Kb p) ⟶
      tateRep A L p :=
  TopRep.ofHom
    { toLinearMap := TateModule.mapLinearMap (A.map ι)
      cont := TateModule.continuous_iff.2 fun n ↦
        (TateModule.isLocallyConstant_proj n).comp (TateModule.levelMap (A.map ι) n)
      isIntertwining' σ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (act_map_decompHom ι σ _).symm }

/-- The comparison is levelwise `A.map ι`. -/
theorem proj_tateComparison (ι : Kb →ₐ[K] AlgebraicClosure L) (x : globalTateRep A Kb p)
    (n : ℕ) :
    (TateModule.proj n ((tateComparison ι).hom x) : A.Point (AlgebraicClosure L)) =
      A.map ι (TateModule.proj n (x : TateModule p (A.Point Kb))) :=
  rfl

/-- **Localization with Tate-module coefficients**
`Hⁿ(Gal(K̄/K), T_pA(K̄)) ⟶ Hⁿ(G_L, T_pA(L̄))`: restriction along the decomposition map of `ι`,
followed by `tateComparison ι`. In degree one its target holds the local Kummer image. -/
abbrev locTate (ι : Kb →ₐ[K] AlgebraicClosure L) (n : ℕ) :
    continuousCohomology n (globalTateRep A Kb p) ⟶ continuousCohomology n (tateRep A L p) :=
  ContinuousCohomology.map (decompHom ι) (tateComparison ι) n


section GlobalKummer

variable (A Kb p)

/-- Division towers of `Gal(K̄/K)`-fixed points: sequences `(Q_n)` in `A(K̄)` with
`p Q_{n+1} = Q_n` and `Q_0` fixed by `Gal(K̄/K)`. -/
def globalKummerTowers : AddSubgroup (ℕ → A.Point Kb) where
  carrier := {Q | (∀ n, p • Q (n + 1) = Q n) ∧ ∀ σ : Gal(Kb/K), A.map σ.toAlgHom (Q 0) = Q 0}
  add_mem' {Q R} hQ hR := ⟨fun n ↦ by simp [smul_add, hQ.1 n, hR.1 n],
    fun σ ↦ by simp [map_add, hQ.2 σ, hR.2 σ]⟩
  zero_mem' := ⟨fun n ↦ by simp, fun σ ↦ by simp⟩
  neg_mem' {Q} hQ := ⟨fun n ↦ by simp [hQ.1 n], fun σ ↦ by simp [hQ.2 σ]⟩

variable {A Kb p}

omit [Fact p.Prime] [IsAlgClosure K Kb] in
/-- `Q_n` is a `p^n`-th division point of `Q_0`. -/
theorem pow_smul_globalKummerTower (Q : globalKummerTowers A Kb p) (n : ℕ) :
    p ^ n • (Q : ℕ → A.Point Kb) n = (Q : ℕ → A.Point Kb) 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, Q.2.1 n, ih]

/-- The `n`-th component `σ Q_n - Q_n` of the global Kummer cocycle. -/
def globalKummerLevel (Q : globalKummerTowers A Kb p) (σ : Gal(Kb/K)) (n : ℕ) :
    TateModuleLevel p (A.Point Kb) n :=
  ⟨A.map σ.toAlgHom ((Q : ℕ → A.Point Kb) n) - (Q : ℕ → A.Point Kb) n, by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    rw [smul_sub, ← map_nsmul, pow_smul_globalKummerTower, Q.2.2 σ, sub_self]⟩

/-- The Kummer cocycle `σ ↦ (σ Q_n - Q_n)_n` of a global division tower. -/
def globalKummerCocycle : globalKummerTowers A Kb p →+ contZ1 (globalTateRep A Kb p) where
  toFun Q := ⟨fun σ ↦ (TateModule.mk (globalKummerLevel Q σ) fun n ↦ Subtype.ext (by
      change p • (A.map σ.toAlgHom _ - _) = A.map σ.toAlgHom _ - _
      rw [smul_sub, ← map_nsmul, Q.2.1 n]) : TateModule p (A.Point Kb)), by
    refine ⟨TateModule.continuous_iff.2 fun n ↦ ?_, fun σ τ ↦ ?_⟩
    · refine IsLocallyConstant.desc _ (Subtype.val) ?_ Subtype.val_injective
      exact (isLocallyConstant_map_apply ((Q : ℕ → A.Point Kb) n)).comp
        (· - (Q : ℕ → A.Point Kb) n)
    · refine TateModule.ext fun n ↦ Subtype.ext ?_
      change A.map (σ * τ).toAlgHom _ - _ =
        (A.map σ.toAlgHom _ - _) + A.map σ.toAlgHom (A.map τ.toAlgHom _ - _)
      rw [show A.map (σ * τ).toAlgHom _ = A.map σ.toAlgHom (A.map τ.toAlgHom _) from
        A.map_comp σ.toAlgHom τ.toAlgHom _, map_sub]
      abel⟩
  map_zero' := by
    refine Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext ?_)
    change A.map σ.toAlgHom 0 - 0 = 0
    simp
  map_add' Q R := by
    refine Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext ?_)
    change A.map σ.toAlgHom (_ + _) - (_ + _) =
      (A.map σ.toAlgHom _ - _) + (A.map σ.toAlgHom _ - _)
    rw [map_add]
    abel

/-- The class of the Kummer cocycle of a global division tower. -/
def globalKummerTowerClass :
    globalKummerTowers A Kb p →+ continuousCohomology 1 (globalTateRep A Kb p) :=
  (cocycleClass (continuous_globalTateRep A Kb p)).comp globalKummerCocycle

/-- The global Kummer class depends only on the point `Q_0`. -/
theorem globalKummerTowerClass_eq {Q R : globalKummerTowers A Kb p}
    (h : (Q : ℕ → A.Point Kb) 0 = (R : ℕ → A.Point Kb) 0) :
    globalKummerTowerClass Q = globalKummerTowerClass R := by
  let t : globalTateRep A Kb p := (TateModule.mk (fun n ↦
      ⟨(Q : ℕ → A.Point Kb) n - (R : ℕ → A.Point Kb) n, by
        apply AddSubgroup.torsionBy.nsmul_iff.mpr
        rw [smul_sub, pow_smul_globalKummerTower, pow_smul_globalKummerTower, h, sub_self]⟩)
    fun n ↦ Subtype.ext (by
      change p • (_ - _) = _ - _
      rw [smul_sub, Q.2.1 n, R.2.1 n]) : TateModule p (A.Point Kb))
  have hc : globalKummerCocycle Q - globalKummerCocycle R =
      ⟨_, coboundary_mem_contZ1 (continuous_globalTateRep A Kb p) t⟩ := by
    refine Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext ?_)
    change (A.map σ.toAlgHom _ - _) - (A.map σ.toAlgHom _ - _) =
      A.map σ.toAlgHom (_ - _) - (_ - _)
    rw [map_sub]
    abel
  rw [← sub_eq_zero]
  simp only [globalKummerTowerClass, AddMonoidHom.comp_apply]
  rw [← map_sub (cocycleClass (continuous_globalTateRep A Kb p)), hc, cocycleClass_coboundary]

/-- The image under `ι : K̄ → L̄` of a global division tower, a division tower over `L`. -/
def mapKummerTower (ι : Kb →ₐ[K] AlgebraicClosure L) (Q : globalKummerTowers A Kb p) :
    kummerTowers A L p :=
  ⟨fun n ↦ A.map ι ((Q : ℕ → A.Point Kb) n), fun n ↦ by rw [← map_nsmul, Q.2.1 n],
    fun σ ↦ by rw [act_map_decompHom, Q.2.2]⟩

/-- **Localization of global Kummer classes of towers**: `locTate ι` sends the class of a global
division tower to the class of its image under `ι`. -/
theorem locTate_globalKummerTowerClass (ι : Kb →ₐ[K] AlgebraicClosure L)
    (Q : globalKummerTowers A Kb p) :
    locTate ι 1 (globalKummerTowerClass Q) = kummerTowerClass (mapKummerTower ι Q) := by
  simp only [globalKummerTowerClass, kummerTowerClass, AddMonoidHom.comp_apply]
  rw [map_cocycleClass (decompHom ι) (tateComparison ι) (continuous_globalTateRep A Kb p)
    (continuous_tateRep A L p)]
  congr 1
  refine Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext ?_)
  change A.map ι (A.map (decompHom ι σ).toAlgHom _ - _) =
    A.act (K := L) σ (A.map ι _) - A.map ι _
  rw [map_sub, act_map_decompHom]

variable [CharZero K]

variable (A Kb p) in
/-- A chosen division tower `Q_0 = P`, `p Q_{n+1} = Q_n` of a point `P ∈ A(K̄)`. -/
def globalDivTower (P : A.Point Kb) : ℕ → A.Point Kb
  | 0 => P
  | n + 1 =>
    haveI : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
    (PowAPI.surj A Kb (Fact.out : p.Prime).pos (globalDivTower P n)).choose

theorem globalDivTower_mem (P : A.Point K) :
    globalDivTower A Kb p (A.map (Algebra.ofId K Kb) P) ∈ globalKummerTowers A Kb p :=
  haveI : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  ⟨fun _ ↦ (PowAPI.surj A Kb (Fact.out : p.Prime).pos _).choose_spec, fun σ ↦ by
    change A.map σ.toAlgHom (A.map (Algebra.ofId K Kb) P) = A.map (Algebra.ofId K Kb) P
    rw [← A.map_comp, Subsingleton.elim (σ.toAlgHom.comp (Algebra.ofId K Kb))]⟩

variable (A Kb p) in
/-- **The global Kummer map** `A(K) → H¹(Gal(K̄/K), T_pA(K̄))`: `P` goes to the class of
`σ ↦ (σ Q_n - Q_n)_n` for any division tower `Q_0 = P`, `p Q_{n+1} = Q_n` in `A(K̄)`
(`globalKummer_eq`). -/
def globalKummer : A.Point K →+ continuousCohomology 1 (globalTateRep A Kb p) where
  toFun P := globalKummerTowerClass ⟨_, globalDivTower_mem P⟩
  map_zero' := by
    rw [← map_zero globalKummerTowerClass]
    exact globalKummerTowerClass_eq (by simp [globalDivTower])
  map_add' P R := by
    rw [← map_add]
    exact globalKummerTowerClass_eq (by simp [globalDivTower])

/-- The global Kummer class of `P` is that of any division tower of `P`. -/
theorem globalKummer_eq (P : A.Point K) (Q : globalKummerTowers A Kb p)
    (hQ : (Q : ℕ → A.Point Kb) 0 = A.map (Algebra.ofId K Kb) P) :
    globalKummer A Kb p P = globalKummerTowerClass Q :=
  globalKummerTowerClass_eq (by simp [globalDivTower, hQ])

/-- **Localization of the global Kummer map**: `locTate ι 1 (κ(P)) = κ_L(P)`, where `κ` is the
global and `κ_L` the local Kummer map. -/
theorem locTate_globalKummer (ι : Kb →ₐ[K] AlgebraicClosure L) (P : A.Point K) :
    locTate ι 1 (globalKummer A Kb p P) = kummer A L p (A.map (Algebra.ofId K L) P) := by
  rw [globalKummer_eq P ⟨_, globalDivTower_mem P⟩ rfl, locTate_globalKummerTowerClass]
  refine (kummer_eq _ _ ?_).symm
  change A.map ι (A.map (Algebra.ofId K Kb) P) =
    A.map (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) (A.map (Algebra.ofId K L) P)
  rw [← A.map_comp, ← A.map_comp, Subsingleton.elim (ι.comp (Algebra.ofId K Kb))]

variable (A Kb p) in
/-- The `ℤ_p`-span of the global Kummer image in `H¹(Gal(K̄/K), T_pA(K̄))`. -/
def globalKummerImage : Submodule ℤ_[p] (continuousCohomology 1 (globalTateRep A Kb p)) :=
  Submodule.span ℤ_[p] (Set.range (globalKummer A Kb p))

/-- Classes in the span of the global Kummer image localize into the local Kummer image. -/
theorem locTate_mem_kummerImage (ι : Kb →ₐ[K] AlgebraicClosure L) {c}
    (hc : c ∈ globalKummerImage A Kb p) : locTate ι 1 c ∈ kummerImage A L p := by
  refine (Submodule.span_le (p := (kummerImage A L p).comap
    (ConcreteCategory.hom (locTate ι 1)).toLinearMap)).mpr ?_ hc
  rintro _ ⟨P, rfl⟩
  exact Submodule.subset_span ⟨_, (locTate_globalKummer ι P).symm⟩

end GlobalKummer

end

end SectionConjecture.Standard
