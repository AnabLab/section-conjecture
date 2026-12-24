import OAI.NumberTheory.ShaAV.Statement.Points
import OAI.NumberTheory.ShaAV.Statement.Selmer
import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.Standard.ContinuousCocycles
import Mathlib.FieldTheory.AbsoluteGaloisGroup

/-!
# The Kummer map of an abelian variety into `H¹(G_L, T_pA)`

Let `A` be an abelian variety over a field `k` of characteristic zero, `L` a field extension of
`k` with absolute Galois group `G_L`, and `p` a prime. The Tate module
`T_pA = lim A[p^n](L̄)` (TauCeti's `TateModule`, with its `ℤ_p`-module structure and inverse-limit
topology) is a topological representation of `G_L` (`tateRep`), with jointly continuous action
(`continuous_tateRep`).

The **Kummer map** `kummer A L p : A(L) →+ H¹(G_L, T_pA)` sends `P` to the class of the cocycle
`σ ↦ (σ Q_n - Q_n)_n`, where `Q_0 = P` and `p Q_{n+1} = Q_n` in `A(L̄)`. The class does not depend
on the choice of the `Q_n` (`kummerTowerClass_eq`). Cohomology is Mathlib's `continuousCohomology`,
and the class of a continuous cocycle is `cocycleClass` (`Standard/ContinuousCocycles.lean`).

For a finite extension `L` of `ℚ_p` the map extends to `A(L)^∧_p`, and its image there is the
`ℤ_p`-span of the image of `A(L)`, `kummerImage A L p`: the "integral Kummer image of
`J_n(K_v)^∧_p`" of Lemma 5.3 (`lem:kcost`, `splitglobal.tex` l.472–481) and of the proof of
Theorem 5.1 (l.562). This is item A10 (#577) of the list in #557, second part.

openai/math has the Kummer map at each finite level, `SAV.AbVar.pointHn : A(L) →+ H¹(L, A[n])`
(`ShaAV/Selmer/Finite.lean`), with cohomology as crossed homomorphisms with values in `A[n](L̄)`.
No dependency has a Kummer map into the cohomology of the Tate module. Its construction here uses
openai/math's Galois action on points (`SAV.AbVar.act`, with `continuous_action`), divisibility
(`SAV.PowAPI.surj`) and fixed points (`SAV.AbVar.act_toClosure`).
-/

open TauCeti SAV

namespace SectionConjecture.Standard

noncomputable section

variable {k : Type} [Field k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  (p : ℕ) [Fact p.Prime]

/-- The Tate module `T_pA = lim A[p^n](L̄)` over an algebraic closure of `L`. -/
abbrev TateMod := TateModule p (A.Point (AlgebraicClosure L))

/-- The action of `σ ∈ G_L` on `T_pA`. -/
def tateAction (σ : Field.absoluteGaloisGroup L) : TateMod A L p →L[ℤ_[p]] TateMod A L p where
  toLinearMap := TateModule.mapLinearMap (A.act (K := L) σ)
  cont := TateModule.continuous_iff.2 fun n ↦
    (TateModule.isLocallyConstant_proj n).comp (TateModule.levelMap (A.act (K := L) σ) n)

/-- **The Tate module `T_pA` as a topological representation** of `G_L` over `ℤ_p`. -/
def tateRep : TopRep ℤ_[p] (Field.absoluteGaloisGroup L) :=
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun := tateAction A L p
      map_one' := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (A.act_one (K := L) _)
      map_mul' σ τ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (A.act_mul (K := L) σ τ _) })

variable {A L p}

/-- The action on `T_pA` is levelwise the action on points. -/
theorem proj_tateRep (σ : Field.absoluteGaloisGroup L) (x : tateRep A L p) (n : ℕ) :
    (TateModule.proj n ((tateRep A L p).ρ σ x) : A.Point (AlgebraicClosure L)) =
      A.act (K := L) σ (TateModule.proj n (x : TateMod A L p)) :=
  rfl

variable (A L p)

/-- The action of `G_L` on `T_pA` is jointly continuous. -/
theorem continuous_tateRep :
    Continuous fun q : Field.absoluteGaloisGroup L × tateRep A L p ↦ (tateRep A L p).ρ q.1 q.2 := by
  refine TateModule.continuous_iff.2 fun n ↦ (IsLocallyConstant.iff_eventually_eq _).2 ?_
  rintro ⟨σ, x⟩
  filter_upwards [((A.continuous_action (K := L)
      (TateModule.proj n (x : TateMod A L p) : A.Point (AlgebraicClosure L))).eventually_eq
        σ).prodMk_nhds ((TateModule.isLocallyConstant_proj n).eventually_eq x)] with q hq
  apply Subtype.ext
  rw [proj_tateRep, proj_tateRep, hq.2]
  exact hq.1

/-- Division towers of `G_L`-fixed points: sequences `(Q_n)` in `A(L̄)` with `p Q_{n+1} = Q_n` and
`Q_0` fixed by `G_L`. -/
def kummerTowers : AddSubgroup (ℕ → A.Point (AlgebraicClosure L)) where
  carrier := {Q | (∀ n, p • Q (n + 1) = Q n) ∧ ∀ σ : Field.absoluteGaloisGroup L,
    A.act (K := L) σ (Q 0) = Q 0}
  add_mem' {Q R} hQ hR := ⟨fun n ↦ by simp [smul_add, hQ.1 n, hR.1 n],
    fun σ ↦ by simp [map_add, hQ.2 σ, hR.2 σ]⟩
  zero_mem' := ⟨fun n ↦ by simp, fun σ ↦ by simp⟩
  neg_mem' {Q} hQ := ⟨fun n ↦ by simp [hQ.1 n], fun σ ↦ by simp [hQ.2 σ]⟩

variable {A L p}

omit [Fact p.Prime] in
/-- `Q_n` is a `p^n`-th division point of `Q_0`. -/
theorem pow_smul_kummerTower (Q : kummerTowers A L p) (n : ℕ) :
    p ^ n • (Q : ℕ → A.Point (AlgebraicClosure L)) n =
      (Q : ℕ → A.Point (AlgebraicClosure L)) 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, Q.2.1 n, ih]

/-- The `n`-th component `σ Q_n - Q_n` of the Kummer cocycle, a `p^n`-torsion point. -/
def kummerLevel (Q : kummerTowers A L p) (σ : Field.absoluteGaloisGroup L) (n : ℕ) :
    TateModuleLevel p (A.Point (AlgebraicClosure L)) n :=
  ⟨A.act (K := L) σ ((Q : ℕ → A.Point (AlgebraicClosure L)) n) -
      (Q : ℕ → A.Point (AlgebraicClosure L)) n, by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    rw [smul_sub, ← map_nsmul, pow_smul_kummerTower, Q.2.2 σ, sub_self]⟩

/-- The Kummer cocycle `σ ↦ (σ Q_n - Q_n)_n` of a division tower. -/
def kummerCocycle : kummerTowers A L p →+ contZ1 (tateRep A L p) where
  toFun Q := ⟨fun σ ↦ (TateModule.mk (kummerLevel Q σ) fun n ↦ Subtype.ext (by
      change p • (A.act (K := L) σ _ - _) = A.act (K := L) σ _ - _
      rw [smul_sub, ← map_nsmul, Q.2.1 n]) : TateMod A L p), by
    refine ⟨TateModule.continuous_iff.2 fun n ↦ ?_, fun σ τ ↦ ?_⟩
    · refine IsLocallyConstant.desc _ (Subtype.val) ?_ Subtype.val_injective
      exact ((A.continuous_action (K := L) _).comp (· - _) :)
    · refine TateModule.ext fun n ↦ Subtype.ext ?_
      change A.act (K := L) (σ * τ) _ - _ =
        (A.act (K := L) σ _ - _) + A.act (K := L) σ (A.act (K := L) τ _ - _)
      rw [show A.act (K := L) (σ * τ) _ = A.act σ (A.act τ _) from A.act_mul (K := L) σ τ _,
        map_sub]
      abel⟩
  map_zero' := by
    refine Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext ?_)
    change A.act (K := L) σ 0 - 0 = 0
    simp
  map_add' Q R := by
    refine Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext ?_)
    change A.act (K := L) σ (_ + _) - (_ + _) = (A.act (K := L) σ _ - _) + (A.act (K := L) σ _ - _)
    rw [map_add]
    abel

/-- The class of the Kummer cocycle of a division tower. -/
def kummerTowerClass : kummerTowers A L p →+ continuousCohomology 1 (tateRep A L p) :=
  (cocycleClass (continuous_tateRep A L p)).comp kummerCocycle

/-- The Kummer class depends only on the point `Q_0`. -/
theorem kummerTowerClass_eq {Q R : kummerTowers A L p}
    (h : (Q : ℕ → A.Point (AlgebraicClosure L)) 0 = (R : ℕ → A.Point (AlgebraicClosure L)) 0) :
    kummerTowerClass Q = kummerTowerClass R := by
  let t : tateRep A L p := (TateModule.mk (fun n ↦
      ⟨(Q : ℕ → A.Point (AlgebraicClosure L)) n - (R : ℕ → A.Point (AlgebraicClosure L)) n, by
        apply AddSubgroup.torsionBy.nsmul_iff.mpr
        rw [smul_sub, pow_smul_kummerTower, pow_smul_kummerTower, h, sub_self]⟩) fun n ↦
    Subtype.ext (by
      change p • (_ - _) = _ - _
      rw [smul_sub, Q.2.1 n, R.2.1 n]) : TateMod A L p)
  have hc : kummerCocycle Q - kummerCocycle R =
      ⟨_, coboundary_mem_contZ1 (continuous_tateRep A L p) t⟩ := by
    refine Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext ?_)
    change (A.act (K := L) σ _ - _) - (A.act (K := L) σ _ - _) =
      A.act (K := L) σ (_ - _) - (_ - _)
    rw [map_sub]
    abel
  rw [← sub_eq_zero]
  simp only [kummerTowerClass, AddMonoidHom.comp_apply]
  rw [← map_sub (cocycleClass (continuous_tateRep A L p)), hc, cocycleClass_coboundary]

variable [CharZero k]

variable (A L p) in
/-- A chosen division tower `Q_0 = P`, `p Q_{n+1} = Q_n` of a point `P ∈ A(L̄)`. -/
def divTower (P : A.Point (AlgebraicClosure L)) : ℕ → A.Point (AlgebraicClosure L)
  | 0 => P
  | n + 1 => (PowAPI.surj A (AlgebraicClosure L) (Fact.out : p.Prime).pos (divTower P n)).choose

theorem divTower_mem (P : A.Point L) :
    divTower A L p (A.toGeom L P) ∈ kummerTowers A L p :=
  ⟨fun _ ↦ (PowAPI.surj A (AlgebraicClosure L) (Fact.out : p.Prime).pos _).choose_spec,
    fun σ ↦ A.act_toClosure σ P⟩

variable (A L p) in
/-- **The Kummer map** `A(L) → H¹(G_L, T_pA)`: `P` goes to the class of `σ ↦ (σ Q_n - Q_n)_n`
for any division tower `Q_0 = P`, `p Q_{n+1} = Q_n` in `A(L̄)` (`kummer_eq`). -/
def kummer : A.Point L →+ continuousCohomology 1 (tateRep A L p) where
  toFun P := kummerTowerClass ⟨_, divTower_mem P⟩
  map_zero' := by
    rw [← map_zero kummerTowerClass]
    exact kummerTowerClass_eq (by simp [divTower])
  map_add' P R := by
    rw [← map_add]
    exact kummerTowerClass_eq (by simp [divTower])

/-- The Kummer class of `P` is that of any division tower of `P`. -/
theorem kummer_eq (P : A.Point L) (Q : kummerTowers A L p)
    (hQ : (Q : ℕ → A.Point (AlgebraicClosure L)) 0 = A.toGeom L P) :
    kummer A L p P = kummerTowerClass Q :=
  kummerTowerClass_eq (by simp [divTower, hQ])

variable (A L p) in
/-- The `ℤ_p`-span of the Kummer image of `A(L)` in `H¹(G_L, T_pA)`. For `L/ℚ_p` finite it is the
image of `A(L)^∧_p`: the integral Kummer image of Lemma 5.3 (`lem:kcost`). -/
def kummerImage : Submodule ℤ_[p] (continuousCohomology 1 (tateRep A L p)) :=
  Submodule.span ℤ_[p] (Set.range (kummer A L p))

end

end SectionConjecture.Standard
