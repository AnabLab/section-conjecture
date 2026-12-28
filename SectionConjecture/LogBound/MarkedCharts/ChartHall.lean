import SectionConjecture.LogBound.TraceCharts.ModelOverSpread
import SectionConjecture.LogBound.MarkedCharts.CageTorsors
import OAI.ArithmeticGeometry.Models.SpreadingOut.TensorDomain

/-!
# A hall on the moving chart, and the level torsors of the actual block

Gap (G1) of #2120 (comment 8096081620). In `TraceCharts.exists_overSpread` the actual punctured
line is `M.line`, a line over the ring `M.D.R` of a descended moving chart. That ring is étale
over `A.R[X]`, where `A.R` is étale over polynomials over the number field `A.F` of the
rational chart. openai/math's level torsors live over a hall, so `M.D.R` needs a hall.

`MovingChart.hall` puts one on `D.R`. Its field is `A.F`, embedded in `ℂ` by `σ`. Smoothness is
proved here. The two other inputs of a hall are reduced to facts about `T` and the spread:
* `geo`, geometric integrality of `D.R`: `MovingChart.geo` proves it when the étale
  neighbourhood `T` is geometrically integral over `k`. The key step is `D.R ⊗ k ≅ T`
  (`exists_tensorEquiv`), pasted from the two base-change fields of `RationalChart` and
  `MovingChart`;
* `pt`, a complex point of `D.R` over `σ`: `MovingChart.point χ` for a complex point `χ` of the
  spread that is `σ` on `k` (`point_fieldMap`).
No field of `LineModel`, `MovingChart` or `RationalChart` has to change.

`LineModel.exists_block` is the assembly. Its inputs are the hall hypotheses, an integral
`2`-adic system over a hall `H₁` and a pass (G2) from the line's hall `M.line.W` to `H₁`.
The pulled-back system then has frame torsors at both levels, related by reduction. The torsor
at the lower level is a bottom torsor of `M`, so it has the `OverSpread` of `modelOverSpread`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open LevelTorsors Polynomial
open scoped TensorProduct

variable {k E T : Type} [Field k] [CharZero k] [CommRing E] [CommRing T] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E}

/-- The number field of a rational chart, embedded in `ℂ` by `σ`. -/
def RationalChart.field (A : RationalChart f) (σ : k →+* ℂ) : IntermediateField ℚ ℂ :=
  A.F.map σ.toRatAlgHom

instance (A : RationalChart f) (σ : k →+* ℂ) : FiniteDimensional ℚ (A.field σ) :=
  haveI := A.finite
  (IntermediateField.equivMap A.F σ.toRatAlgHom).toLinearEquiv.finiteDimensional

/-- The ground field `k` as an algebra over the chart field inside `ℂ`. -/
@[instance_reducible]
def RationalChart.kAlg (A : RationalChart f) (σ : k →+* ℂ) : Algebra (A.field σ) k :=
  ((algebraMap A.F k).comp
    (IntermediateField.equivMap A.F σ.toRatAlgHom).symm.toAlgHom.toRingHom).toAlgebra

open OAI.ArithmeticGeometry.Models.SpreadingOut.TensorDomain.Construction in
/-- Over an algebraically closed field every domain is geometrically integral
(openai/math `tensor_domain_over_algClosed`). This is the form of `hT` used below. -/
theorem isDomain_tensor_of_isAlgClosed {k R : Type} [Field k] [IsAlgClosed k] [CommRing R]
    [IsDomain R] [Algebra k R] (Ω : Type) [Field Ω] [Algebra k Ω] : IsDomain (R ⊗[k] Ω) :=
  have := tensor_domain_over_algClosed k Ω R
  (Algebra.TensorProduct.comm k R Ω).toMulEquiv.isDomain _

/-- **Geometric integrality descends along an injective base change.** Let `R` be an algebra
over a field `E`, let `k` be a field over `E`, and let `T` be a `k`-algebra with `T ⊗[k] Ω` a
domain for every field `Ω` over `k`. If some `k`-algebra map `k ⊗[E] R → T` is injective, then
`R ⊗[E] K` is a domain for every field `K` over `E`. Proof: take a field `Ω` over both `k` and
`K`; then `R ⊗[E] K ⊆ Ω ⊗[E] R = Ω ⊗[k] (k ⊗[E] R) ⊆ Ω ⊗[k] T`, by flatness over fields. -/
theorem isDomain_tensor_of_injective {E R k T : Type} [Field E] [CommRing R] [Algebra E R]
    [Field k] [Algebra E k] [CommRing T] [Algebra k T]
    (φ : k ⊗[E] R →ₐ[k] T) (hφ : Function.Injective φ)
    (hT : ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (T ⊗[k] Ω))
    (K : Type) [Field K] [Algebra E K] : IsDomain (R ⊗[E] K) := by
  have : Nontrivial (k ⊗[E] K) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right E k K
      (algebraMap E k).injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (k ⊗[E] K)
  let : Field (k ⊗[E] K ⧸ m) := Ideal.Quotient.field m
  have : Module.Free k (k ⊗[E] K ⧸ m) := Module.Free.of_divisionRing k _
  have : Module.Flat k (k ⊗[E] K ⧸ m) := Module.Flat.of_free
  let g : K →ₐ[E] (k ⊗[E] K ⧸ m) :=
    (Ideal.Quotient.mkₐ E m).comp Algebra.TensorProduct.includeRight
  let j₁ : R ⊗[E] K →ₐ[E] (k ⊗[E] K ⧸ m) ⊗[E] R :=
    (Algebra.TensorProduct.map g (AlgHom.id E R)).comp
      (Algebra.TensorProduct.comm E R K).toAlgHom
  have hj₁ : Function.Injective j₁ :=
    (Module.Flat.rTensor_preserves_injective_linearMap (M := R) g.toLinearMap
      g.toRingHom.injective).comp (Algebra.TensorProduct.comm E R K).injective
  let j₂ := (Algebra.TensorProduct.cancelBaseChange E k k (k ⊗[E] K ⧸ m) R).symm
  let j₃ : (k ⊗[E] K ⧸ m) ⊗[k] (k ⊗[E] R) →ₐ[k] (k ⊗[E] K ⧸ m) ⊗[k] T :=
    Algebra.TensorProduct.map (AlgHom.id k _) φ
  have hj₃ : Function.Injective j₃ :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := k ⊗[E] K ⧸ m) φ.toLinearMap hφ
  let j₄ := Algebra.TensorProduct.comm k (k ⊗[E] K ⧸ m) T
  have := hT (k ⊗[E] K ⧸ m)
  exact Function.Injective.isDomain
    (j₄.toRingHom.comp (j₃.toRingHom.comp (j₂.toRingHom.comp j₁.toRingHom)))
    (j₄.injective.comp (hj₃.comp (j₂.injective.comp hj₁)))

/-- On constants, the inclusion of the rational chart is `f`. This follows from the base-change
field of `RationalChart`. -/
theorem RationalChart.incl_algebraMap (A : RationalChart f) (y : MvPolynomial (Fin g) A.F) :
    letI := A.param
    A.incl (algebraMap (MvPolynomial (Fin g) A.F) A.R y) =
      f (MvPolynomial.map (algebraMap A.F k) y) := by
  let := A.param
  let := f.toAlgebra
  let : Algebra (MvPolynomial (Fin g) A.F) (MvPolynomial (Fin g) k) :=
    MvPolynomial.algebraMvPolynomial
  obtain ⟨e, he⟩ := A.baseChange
  have h1 := he 1 (algebraMap _ A.R y)
  have h2 := he (algebraMap (MvPolynomial (Fin g) A.F) (MvPolynomial (Fin g) k) y) 1
  rw [map_one, one_mul] at h1
  rw [map_one, mul_one] at h2
  rw [← h1, Algebra.algebraMap_eq_smul_one y, ← TensorProduct.smul_tmul,
    ← Algebra.algebraMap_eq_smul_one]
  exact h2

namespace MovingChart

variable {A : RationalChart f} {p : E[X] →+* T} {q : T →+* E} (D : MovingChart A p q)

/-- The constants `A.F` on the moving chart, through `A.R` and `A.R[X]`. -/
def fieldMap : A.F →+* D.R :=
  letI := A.param
  D.ψ.comp (Polynomial.C.comp ((algebraMap (MvPolynomial (Fin g) A.F) A.R).comp MvPolynomial.C))

theorem smooth_fieldMap : D.fieldMap.Smooth := by
  let := A.param
  have h1 : (MvPolynomial.C : A.F →+* MvPolynomial (Fin g) A.F).Smooth :=
    RingHom.smooth_algebraMap.mpr inferInstance
  have h2 : (algebraMap (MvPolynomial (Fin g) A.F) A.R).Smooth :=
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp
      (RingHom.etale_algebraMap.mpr A.param_etale)).2
  have h3 : (Polynomial.C : A.R →+* A.R[X]).Smooth := RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  have h4 : D.ψ.Smooth := ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp
    (RingHom.etale_algebraMap.mpr D.etale)).2
  exact RingHom.Smooth.stableUnderComposition _ _
    (RingHom.Smooth.stableUnderComposition _ _
      (RingHom.Smooth.stableUnderComposition _ _ h1 h2) h3) h4

/-- `D.R` as an algebra over the chart field inside `ℂ`. -/
@[instance_reducible]
def hallAlg (σ : k →+* ℂ) : Algebra (A.field σ) D.R :=
  (D.fieldMap.comp
    (IntermediateField.equivMap A.F σ.toRatAlgHom).symm.toAlgHom.toRingHom).toAlgebra

theorem smooth_hall (σ : k →+* ℂ) :
    letI := D.hallAlg σ
    Algebra.Smooth (A.field σ) D.R := by
  let := D.hallAlg σ
  refine RingHom.smooth_algebraMap.mp (RingHom.Smooth.stableUnderComposition _ _ ?_
    D.smooth_fieldMap)
  exact ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp
    (RingHom.Etale.of_bijective
      (IntermediateField.equivMap A.F σ.toRatAlgHom).symm.bijective)).2

/-- (G1) **The hall of the moving chart.** Field `A.F` inside `ℂ` by `σ`, ring `D.R`. The
hypotheses are geometric integrality `geo` and a complex point `pt` over `σ`. -/
def hall (σ : k →+* ℂ)
    (geo : letI := D.hallAlg σ
      ∀ (K : Type) [Field K] [Algebra (A.field σ) K], IsDomain (D.R ⊗[A.field σ] K))
    (pt : D.R →+* ℂ) (hpt : ∀ x : A.F, pt (D.fieldMap x) = σ x) : Hall :=
  letI := D.hallAlg σ
  haveI := D.smooth_hall σ
  { E := A.field σ
    A := D.R
    geometric := geo
    a := ⟨pt, fun r => by
      change pt (D.fieldMap _) = _
      rw [hpt]
      exact congrArg Subtype.val
        ((IntermediateField.equivMap A.F σ.toRatAlgHom).apply_symm_apply r)⟩ }

/-- A complex point of the moving chart: a complex point `χ` of the spread on the zero section. -/
def point (χ : E →+* ℂ) : D.R →+* ℂ := χ.comp D.toSpread

/-- (G1, `pt`) If `χ` is `σ` on the constants of the spread, then `D.point χ` is `σ` on `A.F`. -/
theorem point_fieldMap {σ : k →+* ℂ} {χ : E →+* ℂ}
    (hχ : ∀ a : k, χ (f (MvPolynomial.C a)) = σ a) (x : A.F) :
    D.point χ (D.fieldMap x) = σ x := by
  let := A.param
  change χ (D.toSpread (D.ψ (Polynomial.C _))) = _
  rw [D.toSpread_ψ, Polynomial.eval_C, RingHom.comp_apply, A.incl_algebraMap,
    MvPolynomial.map_C]
  exact hχ x

/-- (G1, `geo`) **The hall hypothesis `geo` from the étale neighbourhood.** Give `T` a
`k`-algebra structure with `T ⊗[k] Ω` a domain for every field `Ω`. If some `k`-algebra map
`k ⊗ D.R → T` over the chart field is injective, then `geo` holds. `MovingChart.geo` supplies
the map from `exists_tensorEquiv`. -/
theorem geo_of_injective (σ : k →+* ℂ) [Algebra k T]
    (hT : ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (T ⊗[k] Ω))
    (φ : letI := A.kAlg σ; letI := D.hallAlg σ; k ⊗[A.field σ] D.R →ₐ[k] T)
    (hφ : Function.Injective φ) :
    letI := D.hallAlg σ
    ∀ (F : Type) [Field F] [Algebra (A.field σ) F], IsDomain (D.R ⊗[A.field σ] F) := by
  let := A.kAlg σ
  let := D.hallAlg σ
  exact fun F _ _ => isDomain_tensor_of_injective φ hφ hT F

end MovingChart


section Pushout

attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra
  Algebra.TensorProduct.rightAlgebra

variable {A : RationalChart f} {p : E[X] →+* T} {q : T →+* E}

/-- **`D.R ⊗ k ≅ T`.** Base change of the moving chart from the chart field `A.F` to `k` is
the étale neighbourhood `T`. Paste three pushout squares: polynomials, the `baseChange` field of
`RationalChart` (`A.R ⊗ k ≅ E`), polynomials in `X`, and the `baseChange` field of
`MovingChart`. -/
theorem MovingChart.exists_tensorEquiv_both (D : MovingChart A p q) :
    letI : Algebra A.F D.R := D.fieldMap.toAlgebra
    letI : Algebra k T := (p.comp (Polynomial.C.comp (f.comp MvPolynomial.C))).toAlgebra
    ∃ φ : D.R ⊗[A.F] k ≃+* T,
      (∀ a : k, φ (1 ⊗ₜ a) = algebraMap k T a) ∧ ∀ z : D.R, φ (z ⊗ₜ 1) = D.incl z := by
  let := A.param
  let : Algebra A.F A.R :=
    ((algebraMap (MvPolynomial (Fin g) A.F) A.R).comp MvPolynomial.C).toAlgebra
  have : IsScalarTower A.F (MvPolynomial (Fin g) A.F) A.R := .of_algebraMap_eq fun _ => rfl
  -- the spread `E`
  let : Algebra (MvPolynomial (Fin g) k) E := f.toAlgebra
  let : Algebra A.R E := A.incl.toAlgebra
  let : Algebra k E := (f.comp MvPolynomial.C).toAlgebra
  let : Algebra (MvPolynomial (Fin g) A.F) E :=
    (A.incl.comp (algebraMap (MvPolynomial (Fin g) A.F) A.R)).toAlgebra
  have hc : ∀ x : A.F, A.incl (algebraMap A.F A.R x) = f (MvPolynomial.C (x : k)) := fun x => by
    have := A.incl_algebraMap (MvPolynomial.C x)
    rw [MvPolynomial.map_C] at this
    exact this
  have : IsScalarTower A.F A.R E := .of_algebraMap_eq fun x => (hc x).symm
  have : IsScalarTower (MvPolynomial (Fin g) A.F) A.R E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (MvPolynomial (Fin g) A.F) (MvPolynomial (Fin g) k) E :=
    .of_algebraMap_eq fun y => A.incl_algebraMap y
  have : IsScalarTower A.F k E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A.F (MvPolynomial (Fin g) k) E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (MvPolynomial (Fin g) k) E := .of_algebraMap_eq fun _ => rfl
  have s2 : Algebra.IsPushout (MvPolynomial (Fin g) A.F) A.R (MvPolynomial (Fin g) k) E := by
    obtain ⟨e, he⟩ := A.baseChange
    refine (Algebra.IsPushout.of_equiv e (RingHom.ext fun z => ?_)).symm
    change e (1 ⊗ₜ z) = A.incl z
    rw [he, map_one, one_mul]
  have sA : Algebra.IsPushout A.F A.R k E :=
    (Algebra.IsPushout.comp_iff (R := A.F) (S := MvPolynomial (Fin g) A.F) (R' := k)
      (S' := MvPolynomial (Fin g) k) (T := A.R) (T' := E)).mpr s2
  -- polynomials in `X`
  have : IsScalarTower A.F A.R A.R[X] := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A.F A.R[X] E[X] := .of_algebraMap_eq fun x => by
    change Polynomial.C (f (MvPolynomial.C (x : k))) =
      (Polynomial.C (algebraMap A.F A.R x)).map A.incl
    rw [Polynomial.map_C, hc]
  have : IsScalarTower A.R E E[X] := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A.F k E[X] := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A.F E E[X] := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k E E[X] := .of_algebraMap_eq fun _ => rfl
  have sB : Algebra.IsPushout A.F A.R[X] k E[X] :=
    (Algebra.IsPushout.comp_iff (R := A.F) (S := A.R) (R' := k) (S' := E) (T := A.R[X])
      (T' := E[X])).mpr inferInstance
  -- the étale neighbourhood `T`
  let : Algebra A.F D.R := D.fieldMap.toAlgebra
  let : Algebra E[X] T := p.toAlgebra
  let : Algebra D.R T := D.incl.toAlgebra
  let : Algebra A.R[X] T := (D.incl.comp (algebraMap A.R[X] D.R)).toAlgebra
  let : Algebra k T := (p.comp (Polynomial.C.comp (f.comp MvPolynomial.C))).toAlgebra
  have : IsScalarTower A.F A.R[X] D.R := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A.F D.R T := .of_algebraMap_eq fun x => by
    change p (Polynomial.C (f (MvPolynomial.C (x : k)))) =
      D.incl (algebraMap A.R[X] D.R (Polynomial.C (algebraMap A.F A.R x)))
    rw [D.comm, Polynomial.map_C, hc]
  have : IsScalarTower A.R[X] D.R T := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A.R[X] E[X] T := .of_algebraMap_eq fun z => D.comm z
  have : IsScalarTower A.F k T := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A.F E[X] T := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k E[X] T := .of_algebraMap_eq fun _ => rfl
  have s4 : Algebra.IsPushout A.R[X] D.R E[X] T := by
    obtain ⟨e, he⟩ := D.baseChange
    refine (Algebra.IsPushout.of_equiv e (RingHom.ext fun z => ?_)).symm
    change e (1 ⊗ₜ z) = D.incl z
    rw [he, map_one, one_mul]
  have sC : Algebra.IsPushout A.F D.R k T :=
    (Algebra.IsPushout.comp_iff (R := A.F) (S := A.R[X]) (R' := k) (S' := E[X]) (T := D.R)
      (T' := T)).mpr s4
  refine ⟨(Algebra.IsPushout.equiv A.F D.R k T).toRingEquiv, fun a => ?_, fun z => ?_⟩
  · change Algebra.IsPushout.equiv A.F D.R k T (1 ⊗ₜ a) = _
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  · change Algebra.IsPushout.equiv A.F D.R k T (z ⊗ₜ 1) = _
    rw [Algebra.IsPushout.equiv_tmul, map_one, mul_one]
    rfl

/-- The injective map over `k` used for geometric integrality. -/
theorem MovingChart.exists_tensorEquiv (D : MovingChart A p q) :
    letI : Algebra A.F D.R := D.fieldMap.toAlgebra
    letI : Algebra k T := (p.comp (Polynomial.C.comp (f.comp MvPolynomial.C))).toAlgebra
    ∃ φ : D.R ⊗[A.F] k →+* T, Function.Injective φ ∧ ∀ a : k, φ (1 ⊗ₜ a) = algebraMap k T a := by
  obtain ⟨φ, hφ, _⟩ := D.exists_tensorEquiv_both
  exact ⟨φ.toRingHom, φ.injective, hφ⟩

/-- Extend a complex point of the moving chart to the étale
neighbourhood with the prescribed embedding of the ground field. -/
theorem MovingChart.extend_ordered_point (D : MovingChart A p q) (σ : k →+* ℂ) (s : D.R →+* ℂ)
    (hs : ∀ x : A.F, s (D.fieldMap x) = σ x) :
    ∃ u : T →+* ℂ, u.comp D.incl = s ∧
      ∀ x : k, u (p (Polynomial.C (f (MvPolynomial.C x)))) = σ x := by
  let : Algebra A.F D.R := D.fieldMap.toAlgebra
  let : Algebra A.F ℂ := (σ.comp (algebraMap A.F k)).toAlgebra
  let : Algebra k T := (p.comp (Polynomial.C.comp (f.comp MvPolynomial.C))).toAlgebra
  obtain ⟨φ, hφk, hφr⟩ := D.exists_tensorEquiv_both
  let s' : D.R →ₐ[A.F] ℂ := ⟨s, hs⟩
  let σ' : k →ₐ[A.F] ℂ := ⟨σ, fun _ => rfl⟩
  let _ : Algebra A.F (D.R ⊗[A.F] k) := Algebra.TensorProduct.leftAlgebra
  let j : D.R ⊗[A.F] k →ₐ[A.F] ℂ := Algebra.TensorProduct.lift s' σ' fun _ _ => Commute.all _ _
  refine ⟨j.toRingHom.comp φ.symm.toRingHom, ?_, fun x => ?_⟩
  · apply RingHom.ext
    intro z
    change j (φ.symm (D.incl z)) = s' z
    rw [← hφr, φ.symm_apply_apply]
    simp [j]
  · change j (φ.symm (algebraMap k T x)) = σ' x
    rw [← hφk, φ.symm_apply_apply]
    simp [j]

end Pushout


section Geo

variable {A : RationalChart f} {p : E[X] →+* T} {q : T →+* E}

/-- (G1, `geo`) **The hall hypothesis `geo` from the étale neighbourhood.** If `T` is
geometrically integral over `k`, then `D.R` is geometrically integral over the chart field. The
`k`-algebra structure on `T` is the one through `E[X]`. Proof: `D.R ⊗ k ≅ T`
(`exists_tensorEquiv`), moved from `A.F` to the chart field inside `ℂ`, and
`geo_of_injective`. -/
theorem MovingChart.geo (D : MovingChart A p q) (σ : k →+* ℂ)
    (hT : letI : Algebra k T := (p.comp (Polynomial.C.comp (f.comp MvPolynomial.C))).toAlgebra
      ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (T ⊗[k] Ω)) :
    letI := D.hallAlg σ
    ∀ (F : Type) [Field F] [Algebra (A.field σ) F], IsDomain (D.R ⊗[A.field σ] F) := by
  let : Algebra A.F D.R := D.fieldMap.toAlgebra
  let : Algebra k T := (p.comp (Polynomial.C.comp (f.comp MvPolynomial.C))).toAlgebra
  obtain ⟨ψ, hψ, hψk⟩ := D.exists_tensorEquiv
  let := A.kAlg σ
  let := D.hallAlg σ
  let e := IntermediateField.equivMap A.F σ.toRatAlgHom
  let g₁ : D.R →ₐ[A.field σ] k ⊗[A.F] D.R :=
    { (Algebra.TensorProduct.includeRight : D.R →ₐ[A.F] k ⊗[A.F] D.R).toRingHom with
      commutes' := fun r => Algebra.TensorProduct.includeRight.commutes (e.symm r) }
  let τ : k ⊗[A.field σ] D.R →ₐ[k] k ⊗[A.F] D.R :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft g₁ fun _ _ => Commute.all _ _
  have : IsScalarTower A.F k (k ⊗[A.field σ] D.R) := .of_algebraMap_eq fun _ => rfl
  let g₂ : D.R →ₐ[A.F] k ⊗[A.field σ] D.R :=
    { (Algebra.TensorProduct.includeRight : D.R →ₐ[A.field σ] k ⊗[A.field σ] D.R).toRingHom with
      commutes' := fun x => by
        have h := (Algebra.TensorProduct.includeRight (R := A.field σ) (A := k)
          (B := D.R)).commutes (e x)
        change (1 : k) ⊗ₜ D.fieldMap (e.symm (e x)) =
          ((e.symm (e x) : A.F) : k) ⊗ₜ (1 : D.R) at h
        rw [e.symm_apply_apply] at h
        exact h }
  let τ' : k ⊗[A.F] D.R →ₐ[k] k ⊗[A.field σ] D.R :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft g₂ fun _ _ => Commute.all _ _
  have hτ1 : ∀ (a : k) (d : D.R), τ (a ⊗ₜ d) = a ⊗ₜ d := fun a d => by
    simp [τ, g₁]
  have hτ : Function.LeftInverse τ' τ := fun z => by
    induction z with
    | tmul a d => rw [hτ1]; simp [τ', g₂]
    | add x y hx hy => simp only [map_add, hx, hy]
  let ρ : k ⊗[A.field σ] D.R →+* T :=
    ψ.comp ((Algebra.TensorProduct.comm A.F k D.R).toRingHom.comp τ.toRingHom)
  let φ : k ⊗[A.field σ] D.R →ₐ[k] T :=
    { ρ with
      commutes' := fun a => by
        change ψ (Algebra.TensorProduct.comm A.F k D.R (τ (a ⊗ₜ 1))) = _
        rw [hτ1, Algebra.TensorProduct.comm_tmul, hψk] }
  exact D.geo_of_injective σ hT φ (hψ.comp ((Algebra.TensorProduct.comm A.F k D.R).injective.comp
    hτ.injective))

end Geo

end SectionConjecture.LogBound.MarkedCharts

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial
open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T} {c : T}

omit [CharZero k] in
/-- (G1, `pt`) **A lift of the centre is a complex point of the spread over `σ`.** For a point
`x` of the fibre (`hB : Nonempty B.Fibre` in `exists_overSpread`), `σ ∘ x` is `σ` on the
constants of the spread. So `MovingChart.point (σ.comp x.toRingHom)` serves as `pt`. -/
theorem fibre_point_spreadChart (x : B.Fibre) (a : k) :
    σ.comp x.toRingHom (B.spreadChart (MvPolynomial.C a)) = σ a := by
  change σ (x.toRingHom (algebraMap (Localization.Away B.chart.h) B.ring
    (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away B.chart.h))
      (fun i => (B.chart.y i).val) (MvPolynomial.C a)))) = _
  rw [MvPolynomial.eval₂Hom_C, x.commutes']
  exact congrArg σ (B.chart.centre.commutes a)

/-- **The level torsors of the actual block, with (G2) as an input.** Take the hall on the
moving chart of `M` (hypotheses `geo`, `pt` of `MovingChart.hall`), an integral `2`-adic system
`X` over a hall `H₁`, and a pass `G2` from the hall of the actual line `M.line` to `H₁`. The
pulled-back system has frame torsors `F₀`, `F` at levels `b₀ ≤ b`, and `F` reduces to `F₀`.
`F₀` is a torsor on the punctured line `M.line`, so it is a bottom torsor of `M`; its
coordinates are adapted and `modelOverSpread` gives its `OverSpread`. -/
theorem LineModel.exists_block (M : LineModel B.spreadChart p q Q c C.w)
    (hB : Nonempty B.Fibre) (hc : c ∈ Q.holes)
    (hQ : q '' (Q.holes : Set T) = P.holes) (h : C.Listed P (q c))
    (geo : letI := M.D.hallAlg σ
      ∀ (F : Type) [Field F] [Algebra (M.A.field σ) F], IsDomain (M.D.R ⊗[M.A.field σ] F))
    (pt : M.D.R →+* ℂ) (hpt : ∀ x : M.A.F, pt (M.D.fieldMap x) = σ x)
    {m : Type} [Fintype m] [DecidableEq m] {H₁ : Hall} {X : ArithmeticSystem 2 H₁ m}
    (hX : X.Integral) (G2 : Pass (show Cage (M.D.hall σ geo pt hpt) from M.line).W H₁)
    {b₀ b : ℕ} (h0 : 1 ≤ b₀) (hb : b₀ ≤ b) :
    ∃ (F₀ : Torsor M.line.B (GL m (ZMod (2 ^ b₀))))
      (F : Torsor M.line.B (GL m (ZMod (2 ^ b)))),
      IsFrameTorsor (hX.pull G2).onAnchorZ b₀ F₀ ∧ IsFrameTorsor (hX.pull G2).onAnchorZ b F ∧
        Reduces 2 F F₀ ∧ (M.D.coords M.line M.cusp F₀).Adapted ∧
        Nonempty (OverSpread (M.D.bottom M.line M.cusp F₀) (M.D.coords M.line M.cusp F₀) C) := by
  obtain ⟨F₀, F, h₀, h₁, hr⟩ :=
    exists_reduces_pull (show Cage (M.D.hall σ geo pt hpt) from M.line) hX G2 h0 hb
  exact ⟨F₀, F, h₀, h₁, hr, M.D.adapted _ _ _, ⟨modelOverSpread M hB hc hQ h F₀⟩⟩

/-- **The hall of the actual line.** `MovingChart.hall` with `geo` from geometric integrality of
`T` over `k` (`MovingChart.geo`) and the complex point from a lift of the centre
(`fibre_point_spreadChart`). -/
def LineModel.hall (M : LineModel B.spreadChart p q Q c C.w) (hB : Nonempty B.Fibre)
    (hT : letI : Algebra k T :=
        (p.comp (Polynomial.C.comp (B.spreadChart.comp MvPolynomial.C))).toAlgebra
      ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (T ⊗[k] Ω)) : Hall :=
  M.D.hall σ (M.D.geo σ hT) (M.D.point (σ.comp hB.some.toRingHom))
    (M.D.point_fieldMap (fibre_point_spreadChart hB.some))

/-- `exists_block` on the hall `LineModel.hall`. The inputs are geometric integrality `hT` of
`T` over `k` and the pass `G2` from the actual line to `H₁`. -/
theorem LineModel.exists_block_of_fibre (M : LineModel B.spreadChart p q Q c C.w)
    (hB : Nonempty B.Fibre) (hc : c ∈ Q.holes)
    (hQ : q '' (Q.holes : Set T) = P.holes) (h : C.Listed P (q c))
    (hT : letI : Algebra k T :=
        (p.comp (Polynomial.C.comp (B.spreadChart.comp MvPolynomial.C))).toAlgebra
      ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (T ⊗[k] Ω))
    {m : Type} [Fintype m] [DecidableEq m] {H₁ : Hall} {X : ArithmeticSystem 2 H₁ m}
    (hX : X.Integral) (G2 : Pass (show Cage (LineModel.hall M hB hT) from M.line).W H₁)
    {b₀ b : ℕ} (h0 : 1 ≤ b₀) (hb : b₀ ≤ b) :
    ∃ (F₀ : Torsor M.line.B (GL m (ZMod (2 ^ b₀))))
      (F : Torsor M.line.B (GL m (ZMod (2 ^ b)))),
      IsFrameTorsor (hX.pull G2).onAnchorZ b₀ F₀ ∧ IsFrameTorsor (hX.pull G2).onAnchorZ b F ∧
        Reduces 2 F F₀ ∧ (M.D.coords M.line M.cusp F₀).Adapted ∧
        Nonempty (OverSpread (M.D.bottom M.line M.cusp F₀) (M.D.coords M.line M.cusp F₀) C) :=
  LineModel.exists_block M hB hc hQ h _ _ _ hX G2 h0 hb

/-- `exists_block_of_fibre` when `k` is algebraically closed (as where the centre is chosen,
`choose_with_lines`) and the étale neighbourhood `T` is a domain. The only remaining input is the
pass `G2`. -/
theorem LineModel.exists_block_of_isDomain [IsAlgClosed k] [IsDomain T]
    (M : LineModel B.spreadChart p q Q c C.w)
    (hB : Nonempty B.Fibre) (hc : c ∈ Q.holes)
    (hQ : q '' (Q.holes : Set T) = P.holes) (h : C.Listed P (q c))
    {m : Type} [Fintype m] [DecidableEq m] {H₁ : Hall} {X : ArithmeticSystem 2 H₁ m}
    (hX : X.Integral)
    (G2 : Pass (show Cage (LineModel.hall M hB
      (letI : Algebra k T :=
        (p.comp (Polynomial.C.comp (B.spreadChart.comp MvPolynomial.C))).toAlgebra
      isDomain_tensor_of_isAlgClosed (R := T))) from M.line).W H₁)
    {b₀ b : ℕ} (h0 : 1 ≤ b₀) (hb : b₀ ≤ b) :
    ∃ (F₀ : Torsor M.line.B (GL m (ZMod (2 ^ b₀))))
      (F : Torsor M.line.B (GL m (ZMod (2 ^ b)))),
      IsFrameTorsor (hX.pull G2).onAnchorZ b₀ F₀ ∧ IsFrameTorsor (hX.pull G2).onAnchorZ b F ∧
        Reduces 2 F F₀ ∧ (M.D.coords M.line M.cusp F₀).Adapted ∧
        Nonempty (OverSpread (M.D.bottom M.line M.cusp F₀) (M.D.coords M.line M.cusp F₀) C) :=
  LineModel.exists_block_of_fibre M hB hc hQ h _ hX G2 h0 hb

end SectionConjecture.LogBound.TraceCharts
