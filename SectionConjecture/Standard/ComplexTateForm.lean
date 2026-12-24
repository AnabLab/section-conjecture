import SectionConjecture.LogBound.Extension.Models
import TauCeti.Algebra.Module.Torsion.TateModule
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Integral
import OAI.NumberTheory.Transcendence.Exponential.CM.Division
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Tate pairing from a complex polarization

An integral marking identifies the Tate module of the complex points with the p-adic
completion of the period lattice. In these coordinates the integral matrix of a Riemann
form stays nondegenerate over the p-adic integers. Weil compatibility of the Riemann form
gives the cyclotomic transformation law at each finite level, hence on the Tate module.
-/

set_option autoImplicit false

noncomputable section

open SAV AlgebraicGeometry TauCeti Matrix
open OAI.NumberTheory.Transcendence
open SectionConjecture.LogBound.Vertical (base base_map model model_abVar points points_map)

namespace SectionConjecture.Standard

/-- The complex field automorphism acts on the standard `p ^ n`-th roots of unity by the
reduction of its `p`-adic cyclotomic character. -/
private theorem ringEquiv_tateChar (p : ℕ) [Fact p.Prime] (σ : ℂ ≃+* ℂ) (n : ℕ)
    (u : ZMod (p ^ n)) : σ (tateChar (p ^ n) u : ℂ) =
      (tateChar (p ^ n) (PadicInt.toZModPow n (cyclotomicCharacter ℂ p σ : ℤ_[p]) * u) : ℂ) := by
  have hu : (tateChar (p ^ n) u : ℂ) ^ p ^ n = 1 :=
    congrArg Subtype.val (tateChar_pow u)
  rw [cyclotomicCharacter.spec p σ _ hu]
  let c := PadicInt.toZModPow n (cyclotomicCharacter ℂ p σ : ℤ_[p])
  change (tateChar (p ^ n) u : ℂ) ^ c.val = (tateChar (p ^ n) (c * u) : ℂ)
  have huv : c.val • u = c * u := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  exact congrArg Subtype.val (((tateChar (p ^ n)).map_nsmul_eq_pow c.val u).symm.trans
    (congrArg (tateChar (p ^ n)) huv))


/-- An integral polarization has nonzero determinant over the p-adic integers.
Over the reals the product with the complex structure is positive definite. -/
private theorem matrixZ_padic_nondegenerate {S : Scheme.{0}} {A : AGp S} {s : S.pt ℂ}
    {I : Type} [Fintype I] (m : A.Mark s I) (hm : m.Integral) (P : A.Riemann s)
    (p : ℕ) [Fact p.Prime] :
    ((P.matrixZ m hm).map (Int.cast : ℤ → ℤ_[p])).Nondegenerate := by
  classical
  have h := (P.matrix_mul_J_posDef m).det_pos.ne'
  rw [Matrix.det_mul, ← Rat.cast_det, ← P.map_matrixZ m hm, ← Int.cast_det] at h
  apply Matrix.nondegenerate_of_det_ne_zero
  rw [← Int.cast_det, Int.cast_ne_zero]
  intro hz
  simp [hz] at h

variable {k : Type} [Field k] [Algebra k ℂ] (A : SAV.AbVar k)
variable {I : Type}
variable (m : (model A).Mark (base k ℂ) I) (hm : m.Integral)
variable [AGp.ExpTheory]

private def torusPoint : AGp.Mark.Torus I ≃+ A.Point ℂ :=
  (m.torus (model_abVar A).toGood hm).trans (points A ℂ).symm

private def levelCircle (N : ℕ) [NeZero N] : (I → ZMod N) →+ AGp.Mark.Torus I :=
  AddMonoidHom.pi fun i => ZMod.toAddCircle.comp (Pi.evalAddMonoidHom _ i)

/-- At a finite level, fractional periods give all the torsion points of the complex torus. -/
private def periodLevel (p n : ℕ) [Fact p.Prime] :
    (I → ZMod (p ^ n)) ≃+ TateModuleLevel p (A.Point ℂ) n := by
  let f := (torusPoint A m hm).toAddMonoidHom.comp (levelCircle (I := I) (p ^ n))
  have hf (v : I → ZMod (p ^ n)) : p ^ n • f v = 0 := by
    rw [← map_nsmul, show p ^ n • v = 0 by ext i; simp [Pi.smul_apply, nsmul_eq_mul], map_zero]
  let g := f.codRestrict _ fun v => AddSubgroup.torsionBy.nsmul_iff.mpr (hf v)
  refine AddEquiv.ofBijective g ⟨?_, ?_⟩
  · intro v w h
    have e := (torusPoint A m hm).injective (congrArg Subtype.val h)
    funext i
    exact (ZMod.toAddCircle_injective _) (congrFun e i)
  · intro x
    let u := (torusPoint A m hm).symm x.val
    have hu : p ^ n • u = 0 := by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero]
    have hc (i : I) : p ^ n • u i = 0 := congrFun hu i
    choose z _ hz using fun i => (AddCircle.nsmul_eq_zero_iff (NeZero.pos _) (u := u i)).mp (hc i)
    refine ⟨fun i => z i, Subtype.ext ?_⟩
    change torusPoint A m hm (levelCircle (I := I) (p ^ n) _) = x.val
    apply (torusPoint A m hm).symm.injective
    rw [AddEquiv.symm_apply_apply]
    ext i
    change ZMod.toAddCircle (z i : ZMod (p ^ n)) = u i
    rw [ZMod.toAddCircle_natCast]
    simpa only [mul_one] using hz i

/-- An integer lift of a residue vector computes the torsion point by division in the Lie algebra. -/
private theorem periodLevel_cast (p n : ℕ) [Fact p.Prime] (v : I → ℤ) :
    points A ℂ (periodLevel A m hm p n (Int.cast ∘ v)).val =
      AGp.divide (p ^ n) (m.int hm v) := by
  change points A ℂ (torusPoint A m hm (levelCircle (I := I) (p ^ n) _)) = _
  rw [torusPoint, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  have hv : levelCircle (I := I) (p ^ n) (Int.cast ∘ v) =
      AGp.Mark.mkTorus (fun i => (v i : ℝ) / (p ^ n : ℕ)) := by
    funext i
    exact ZMod.toAddCircle_intCast (v i)
  rw [hv, AGp.Mark.torus_cast, AGp.Mark.param, AddMonoidHom.comp_apply]
  change (model A).exp _ (m.real (fun i => (v i : ℝ) / (p ^ n : ℕ))) =
    (model A).exp _ ((↑(p ^ n : ℕ) : ℂ)⁻¹ • (m.int hm v).val)
  rw [AGp.Mark.int_apply]
  have hvec : (fun i => (v i : ℝ) / (p ^ n : ℕ)) =
      (↑(p ^ n : ℕ) : ℝ)⁻¹ • (fun i => (v i : ℝ)) := by
    ext i
    simp [div_eq_mul_inv, mul_comm, Pi.smul_apply]
  rw [hvec, map_smul, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

private theorem periodLevel_succ (p n : ℕ) [Fact p.Prime] (v : I → ZMod (p ^ (n + 1))) :
    tateModuleTransition p (A.Point ℂ) n (periodLevel A m hm p (n + 1) v) =
      periodLevel A m hm p n (fun i => (v i).cast) := by
  obtain ⟨w, rfl⟩ : ∃ w : I → ℤ, Int.cast ∘ w = v :=
    ⟨fun i => (v i).val, by ext i; simp⟩
  apply Subtype.ext
  apply (points A ℂ).injective
  simp only [tateModuleTransition_apply, map_nsmul]
  have hcast : (fun i => ((Int.cast ∘ w : I → ZMod (p ^ (n + 1))) i).cast) =
      (Int.cast ∘ w : I → ZMod (p ^ n)) := by
    ext i
    exact ZMod.cast_intCast (pow_dvd_pow p n.le_succ) _
  rw [hcast, periodLevel_cast, periodLevel_cast]
  unfold AGp.divide
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 2
  push_cast
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (p : ℂ)]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp [hp]


variable (p : ℕ) [Fact p.Prime]

private def periodCoordinates : (I → ℤ_[p]) →ₗ[ℤ_[p]] TateModule p (A.Point ℂ) where
  toFun v := TateModule.mk
    (fun n => periodLevel A m hm p n (fun i => PadicInt.toZModPow n (v i)))
    (fun n => by
      rw [periodLevel_succ]
      congr
      funext i
      exact PadicInt.cast_toZModPow n (n + 1) n.le_succ (v i))
  map_add' v w := TateModule.ext fun n => by
    simp only [map_add (TateModule.proj n), TateModule.proj_mk]
    rw [← map_add (periodLevel A m hm p n)]
    congr
    funext i
    exact map_add (PadicInt.toZModPow n) (v i) (w i)
  map_smul' a v := TateModule.ext fun n => by
    simp only [TateModule.proj_mk, TateModule.proj_smul, RingHom.id_apply]
    have h (i : I) : PadicInt.toZModPow n ((a • v) i) =
        PadicInt.toZModPow n a • PadicInt.toZModPow n (v i) :=
      map_mul (PadicInt.toZModPow n) a (v i)
    rw [show (fun i => PadicInt.toZModPow n ((a • v) i)) =
      PadicInt.toZModPow n a • (fun i => PadicInt.toZModPow n (v i)) from funext h]
    exact ZMod.map_smul (periodLevel A m hm p n).toAddMonoidHom _ _

private theorem proj_periodCoordinates (v : I → ℤ_[p]) (n : ℕ) :
    TateModule.proj n (periodCoordinates A m hm p v) =
      periodLevel A m hm p n (fun i => PadicInt.toZModPow n (v i)) := rfl

private theorem compatible_periodCoordinates (x : TateModule p (A.Point ℂ)) (i : I) (n : ℕ) :
    (((periodLevel A m hm p (n + 1)).symm (TateModule.proj (n + 1) x)) i).cast =
      ((periodLevel A m hm p n).symm (TateModule.proj n x)) i := by
  have h := periodLevel_succ A m hm p n ((periodLevel A m hm p (n + 1)).symm
    (TateModule.proj (n + 1) x))
  rw [AddEquiv.apply_symm_apply, TateModule.proj_succ,
    ← (periodLevel A m hm p n).apply_symm_apply (TateModule.proj n x)] at h
  exact congrFun ((periodLevel A m hm p n).injective h).symm i

omit [AGp.ExpTheory] in
private theorem exists_padicInt_of_compatible (v : ∀ n : ℕ, ZMod (p ^ n))
    (hv : ∀ n, (v (n + 1)).cast = v n) :
    ∃ a : ℤ_[p], ∀ n, PadicInt.toZModPow n a = v n := by
  let f (n : ℕ) : ℤ := (v n).val
  have hf (n : ℕ) : (f n : ZMod (p ^ n)) = v n := by simp [f]
  have hd (n : ℕ) : (p : ℤ) ^ n ∣ f (n + 1) - f n := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hf, sub_eq_zero]
    rw [← ZMod.cast_intCast (pow_dvd_pow p n.le_succ), hf, hv]
  exact ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ _ hd),
    fun n => (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ hd n).trans (hf n)⟩

/-- Compatible residue vectors identify the Tate module with p-adic period coordinates. -/
private def periodCoordEquiv : (I → ℤ_[p]) ≃ₗ[ℤ_[p]] TateModule p (A.Point ℂ) := by
  refine LinearEquiv.ofBijective (periodCoordinates A m hm p) ⟨?_, ?_⟩
  · intro v w h
    funext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have e := congrArg (TateModule.proj n) h
    rw [proj_periodCoordinates, proj_periodCoordinates] at e
    exact congrFun ((periodLevel A m hm p n).injective e) i
  · intro x
    choose v hv using fun i => exists_padicInt_of_compatible p
      (fun n => (periodLevel A m hm p n).symm (TateModule.proj n x) i)
      (compatible_periodCoordinates A m hm p x i)
    refine ⟨v, TateModule.ext fun n => ?_⟩
    rw [proj_periodCoordinates, show (fun i => PadicInt.toZModPow n (v i)) =
      (periodLevel A m hm p n).symm (TateModule.proj n x) from funext (fun i => hv i n),
      AddEquiv.apply_symm_apply]


variable [Fintype I]

private theorem periodLevel_similitude (P : (model A).Riemann (base k ℂ)) (hP : P.Weil)
    (σ : ℂ ≃ₐ[k] ℂ) (n : ℕ)
    (v w v' w' : I → ZMod (p ^ n))
    (hv : A.map σ.toAlgHom (periodLevel A m hm p n v).val =
      (periodLevel A m hm p n v').val)
    (hw : A.map σ.toAlgHom (periodLevel A m hm p n w).val =
      (periodLevel A m hm p n w').val) :
    let H := (P.matrixZ m hm).map (Int.cast : ℤ → ZMod (p ^ n))
    v' ⬝ᵥ (H *ᵥ w') = PadicInt.toZModPow n (cyclotomicCharacter ℂ p σ.toRingEquiv : ℤ_[p]) *
      (v ⬝ᵥ (H *ᵥ w)) := by
  let L : (I → ZMod (p ^ n)) → (I → ℤ) := fun v i => (v i).val
  have lift (u : I → ZMod (p ^ n)) : Int.cast ∘ L u = u := by ext i; simp [L]
  have hdiv {u u' : I → ZMod (p ^ n)}
      (h : A.map σ.toAlgHom (periodLevel A m hm p n u).val =
        (periodLevel A m hm p n u').val) :
      (model A).map σ.toAlgHom.toRingHom (base_map σ.toAlgHom)
          (AGp.divide (p ^ n) (m.int hm (L u))) =
        AGp.divide (p ^ n) (m.int hm (L u')) := by
    rw [← periodLevel_cast A m hm p n (L u), ← periodLevel_cast A m hm p n (L u'),
      lift u, lift u', ← points_map, h]
  have h := hP σ.toRingEquiv (base_map σ.toAlgHom) (p ^ n) (NeZero.pos _)
    _ _ _ _ (hdiv hv) (hdiv hw)
  rw [P.cyclo_int m hm, P.cyclo_int m hm, lift v, lift w, lift v', lift w'] at h
  change σ.toRingEquiv (tateChar _ _ : ℂ) = _ at h
  rw [ringEquiv_tateChar p σ.toRingEquiv n] at h
  exact ((injective_tateChar (p ^ n)) (Subtype.ext h)).symm

omit [Fintype I] in
private theorem proj_periodCoordEquiv_symm (x : TateModule p (A.Point ℂ)) (n : ℕ) :
    periodLevel A m hm p n (fun i => PadicInt.toZModPow n ((periodCoordEquiv A m hm p).symm x i)) =
      TateModule.proj n x := by
  rw [← proj_periodCoordinates]
  exact congrArg (TateModule.proj n) ((periodCoordEquiv A m hm p).apply_symm_apply x)

variable [DecidableEq I]

private def complexTatePairing (P : (model A).Riemann (base k ℂ)) :
    LinearMap.BilinForm ℤ_[p] (TateModule p (A.Point ℂ)) :=
  let c := (periodCoordEquiv A m hm p).symm.toLinearMap
  (((P.matrixZ m hm).map (Int.cast : ℤ → ℤ_[p])).toBilin').compl₁₂ c c

private theorem complexTatePairing_apply (P : (model A).Riemann (base k ℂ))
    (x y : TateModule p (A.Point ℂ)) :
    complexTatePairing A m hm p P x y =
      (periodCoordEquiv A m hm p).symm x ⬝ᵥ
        (((P.matrixZ m hm).map (Int.cast : ℤ → ℤ_[p])) *ᵥ (periodCoordEquiv A m hm p).symm y) :=
  Matrix.toBilin'_apply' _ _ _

private theorem complexTatePairing_similitude (P : (model A).Riemann (base k ℂ)) (hP : P.Weil)
    (σ : ℂ ≃ₐ[k] ℂ)
    (x y : TateModule p (A.Point ℂ)) :
    let act := TateModule.mapLinearMap (A.map σ.toAlgHom)
    complexTatePairing A m hm p P (act x) (act y) =
      (cyclotomicCharacter ℂ p σ.toRingEquiv : ℤ_[p]) * complexTatePairing A m hm p P x y := by
  intro act
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let red := PadicInt.toZModPow (p := p) n
  let coord (z : TateModule p (A.Point ℂ)) (i : I) := red ((periodCoordEquiv A m hm p).symm z i)
  have hpair (z t : TateModule p (A.Point ℂ)) :
      red (complexTatePairing A m hm p P z t) =
        coord z ⬝ᵥ ((P.matrixZ m hm).map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ coord t) := by
    rw [complexTatePairing_apply, red.map_dotProduct]
    let H := (P.matrixZ m hm).map (Int.cast : ℤ → ℤ_[p])
    have hd : red ∘ (H *ᵥ (periodCoordEquiv A m hm p).symm t) = H.map red *ᵥ coord t :=
      funext (red.map_mulVec H _)
    change coord z ⬝ᵥ (red ∘ (H *ᵥ _)) = _
    rw [hd]
    unfold H
    rw [Exponential.OnDivision.map_intMatrix]
  have hact (z : TateModule p (A.Point ℂ)) :
      A.map σ.toAlgHom (periodLevel A m hm p n (coord z)).val =
        (periodLevel A m hm p n (coord (act z))).val := by
    dsimp only [coord, red, Function.comp_apply]
    rw [proj_periodCoordEquiv_symm, proj_periodCoordEquiv_symm]
    rfl
  change red _ = red _
  rw [map_mul, hpair, hpair]
  exact periodLevel_similitude A m hm p P hP σ n _ _ _ _ (hact x) (hact y)


include m hm in
/-- A Weil-compatible Riemann form on the complex period lattice induces a p-adic
Tate pairing on the complex points. The pairing is right nondegenerate and transforms
by the cyclotomic character under complex field automorphisms fixing the base field. -/
theorem exists_complexTatePairing_of_weil (P : (model A).Riemann (base k ℂ)) (hP : P.Weil) :
    ∃ e : LinearMap.BilinForm ℤ_[p] (TateModule p (A.Point ℂ)),
      (∀ (σ : ℂ ≃ₐ[k] ℂ) x y,
        e (TateModule.mapLinearMap (A.map σ.toAlgHom) x)
          (TateModule.mapLinearMap (A.map σ.toAlgHom) y) =
            (cyclotomicCharacter ℂ p σ.toRingEquiv : ℤ_[p]) * e x y) ∧
      ∀ y, (∀ x, e x y = 0) → y = 0 := by
  refine ⟨complexTatePairing A m hm p P, complexTatePairing_similitude A m hm p P hP, ?_⟩
  intro y hy
  let c := periodCoordEquiv A m hm p
  apply c.symm.injective
  rw [map_zero]
  apply (matrixZ_padic_nondegenerate m hm P p).eq_zero_of_ortho'
  intro v
  have h := hy (c v)
  rw [complexTatePairing_apply] at h
  change c.symm (c v) ⬝ᵥ _ = 0 at h
  simpa only [c.symm_apply_apply] using h

end SectionConjecture.Standard
