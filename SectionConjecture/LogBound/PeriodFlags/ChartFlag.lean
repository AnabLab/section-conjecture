import SectionConjecture.LogBound.PeriodFlags.RelativeFlag
import SectionConjecture.LogBound.TorusCharts.ScalarOpen
import SectionConjecture.LogBound.Extension.Algebraic
import OAI.NumberTheory.Transcendence.MixedTate.AV.XInvariant
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-!
# The flag data of §14 on the actual universal vector extension

Trperiod 1092–1128 (`lem:gen`). The flag of `RelativeFlag` uses an
étale torus chart `y'` of `B'`, differentiation along it, and the
derivative of `log_{B'} Y'` in the invariant forms. Here these are
the actual data:

* `B'` is the universal vector extension `V` and `y'` are the scalar
  coordinates `z` of an étale scalar open `U` (`TorusCharts.ScalarOpen`),
  read at the generic point of the open in any field `E` that is
  algebraic over the coordinate ring;
* `δ_j` are the derivations dual to `y'`. They exist and span because
  `z` is étale: the `y'` are algebraically independent, and a
  derivation vanishing on them vanishes on the coordinate ring by
  formal unramifiedness, hence on `E`;
* `dlog D` pairs `D` with the pullbacks along the generic point of the
  invariant differentials (OAI's `AGp.invariant`) of a basis of the
  Lie algebra of `B'` over `k`.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence MvPolynomial

namespace SectionConjecture.LogBound

noncomputable section

namespace PeriodFlags

open FieldDerivation

variable {E : Type} [Field E] [CharZero E] {h : ℕ}

/-- The derivations dual to an algebraically independent family. -/
def dualDeriv {y : Fin h → E} (hy : AlgebraicIndependent ℚ y) (j : Fin h) :
    Derivation ℚ E E :=
  (derivation_of_independent hy (Pi.single j 1)).choose

/-- `δ_j y_l = [j = l]`. -/
theorem dualDeriv_apply {y : Fin h → E} (hy : AlgebraicIndependent ℚ y) (j l : Fin h) :
    dualDeriv hy j (y l) = if j = l then 1 else 0 := by
  rw [dualDeriv, (derivation_of_independent hy _).choose_spec l, Pi.single_apply]
  simp only [eq_comm]

/-- Flag data from independent coordinates that determine every
derivation, with a given logarithmic derivative. -/
def FlagData.ofCoordinates (y : Fin h → E) (hy : AlgebraicIndependent ℚ y)
    (hrig : ∀ D : Derivation ℚ E E, (∀ j, D (y j) = 0) → D = 0)
    (dlog : Derivation ℚ E E →ₗ[E] (Fin h → E)) : FlagData E h where
  y := y
  y_ne := hy.ne_zero
  δ := dualDeriv hy
  δ_y := dualDeriv_apply hy
  span D := by
    refine sub_eq_zero.mp (hrig _ fun l => ?_)
    simp [dualDeriv_apply]
  dlog := dlog

/-- The coordinates are the given ones. -/
@[simp] theorem FlagData.ofCoordinates_y (y : Fin h → E) (hy : AlgebraicIndependent ℚ y)
    (hrig : ∀ D : Derivation ℚ E E, (∀ j, D (y j) = 0) → D = 0)
    (dlog : Derivation ℚ E E →ₗ[E] (Fin h → E)) :
    (FlagData.ofCoordinates y hy hrig dlog).y = y := rfl

/-- The logarithmic derivative is the given one. -/
@[simp] theorem FlagData.ofCoordinates_dlog (y : Fin h → E) (hy : AlgebraicIndependent ℚ y)
    (hrig : ∀ D : Derivation ℚ E E, (∀ j, D (y j) = 0) → D = 0)
    (dlog : Derivation ℚ E E →ₗ[E] (Fin h → E)) :
    (FlagData.ofCoordinates y hy hrig dlog).dlog = dlog := rfl

/-- A derivation over `ℚ` is linear over any subfield algebraic over `ℚ`. -/
def overBase (k : Type) [Field k] [CharZero k] [Algebra k E] [Algebra.IsAlgebraic ℚ k] :
    Derivation ℚ E E →ₗ[E] Derivation k E E where
  toFun D := Derivation.mk'
    { toFun := D
      map_add' := map_add D
      map_smul' c x := by
        have hc : D (algebraMap k E c) = 0 := deriv_zero_of_isAlgebraic D
          ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom (algebraMap k E).toRatAlgHom)
        simp [Algebra.smul_def, D.leibniz, hc] }
    fun a b => D.leibniz a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction does not change values. -/
@[simp] theorem overBase_apply (k : Type) [Field k] [CharZero k] [Algebra k E]
    [Algebra.IsAlgebraic ℚ k]
    (D : Derivation ℚ E E) (x : E) : overBase k D x = D x := rfl

/-- Elements algebraic over a subring are algebraic over the subfield it generates. -/
theorem isAlgebraic_adjoin_range {A : Type} [CommRing A] [Algebra A E]
    (hinj : Function.Injective (algebraMap A E)) {x : E} (hx : IsAlgebraic A x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (algebraMap A E))) x := by
  let ψ : A →+* IntermediateField.adjoin ℚ (Set.range (algebraMap A E)) :=
    (algebraMap A E).codRestrict _ fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hψ : Function.Injective ψ := fun a b hab => hinj (congrArg Subtype.val hab)
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpx

/-- Adjoin the derivative in the second component. -/
def prolongHom (D : Derivation ℚ E E) : E →+* TrivSqZeroExt E E where
  toFun x := (x, D x)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := TrivSqZeroExt.ext rfl (map_add D x y)
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    change D (x * y) = x * D y + D x * y
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y]

/-- An étale algebra over a domain with nonzero total ring contains the base. -/
theorem injective_of_etale {P B : Type} [CommRing P] [IsDomain P] [CommRing B] [Nontrivial B]
    {φ : P →+* B} (hφ : φ.Etale) : Function.Injective φ := by
  let := φ.toAlgebra
  have : Algebra.Etale P B := hφ
  refine (injective_iff_map_eq_zero φ).mpr fun r hr => ?_
  have h1 : r • (1 : B) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact hr
  exact (Module.isTorsionFree_iff_smul_eq_zero.mp inferInstance r 1 h1).resolve_right one_ne_zero

/-- A derivation of a field which vanishes on the image of the base of
an étale algebra vanishes on the algebra: the two lifts to dual numbers
agree by formal unramifiedness. -/
theorem deriv_eq_zero_of_etale {P B : Type} [CommRing P] [CommRing B] {φ : P →+* B}
    (hφ : φ.Etale) (ι : B →+* E) (D : Derivation ℚ E E) (hD : ∀ p, D (ι (φ p)) = 0) (b : B) :
    D (ι b) = 0 := by
  let := φ.toAlgebra
  have : Algebra.Etale P B := hφ
  let g₁ := (prolongHom D).comp ι
  let g₂ := (TrivSqZeroExt.inlHom E E).comp ι
  let : Algebra P (TrivSqZeroExt E E) := (g₂.comp φ).toAlgebra
  have hcomm : g₁.comp φ = g₂.comp φ :=
    RingHom.ext fun p => TrivSqZeroExt.ext rfl (by change D (ι (φ p)) = 0; exact hD p)
  let G₁ : B →ₐ[P] TrivSqZeroExt E E := { g₁ with commutes' := fun r => RingHom.congr_fun hcomm r }
  let G₂ : B →ₐ[P] TrivSqZeroExt E E := { g₂ with commutes' := fun _ => rfl }
  have hG := Algebra.FormallyUnramified.lift_unique_of_ringHom
    (TrivSqZeroExt.fstHom E E E).toRingHom ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩ G₁ G₂
    (RingHom.ext fun _ => rfl)
  exact congrArg (fun F => (F b).snd) hG

end PeriodFlags

namespace Vertical.Universal

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ}

/-- The Lie algebra of the universal extension has a basis indexed by
the coordinates of the torus chart: its dimension is that of the
vector kernel plus that of the abelian variety. -/
theorem exists_lieBasis (V : Universal G n) (hpos : 0 < n + (model G).dim) :
    Nonempty (Module.Basis (Fin (n + (model G).dim)) k V.E.total.ratLie) := by
  have h : Module.finrank k V.E.total.ratLie = n + (model G).dim := by
    have h1 := V.E.seq.dim
    have h2 := V.coords.dim
    rw [Fintype.card_fin] at h2
    change AGp.dim _ = _
    omega
  have : Module.Finite k V.E.total.ratLie := Module.finite_of_finrank_pos (h ▸ hpos)
  exact ⟨Module.finBasisOfFinrankEq k _ h⟩

end Vertical.Universal

namespace TorusCharts.ScalarOpen

open AV Vertical PeriodFlags FieldDerivation

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {V : Universal G n}
  (U : ScalarOpen V.family)
  (E : Type) [Field E] [Algebra k E] [Algebra (MvPolynomial (Fin n) U.C.R) E]
  [IsScalarTower k (MvPolynomial (Fin n) U.C.R) E]

/-- The chart ring of the open, read in `E`. -/
def chartHom : U.C.R →ₐ[k] E :=
  (IsScalarTower.toAlgHom k (MvPolynomial (Fin n) U.C.R) E).comp
    (IsScalarTower.toAlgHom k U.C.R (MvPolynomial (Fin n) U.C.R))

/-- The generic point of `B'` on the open: the section over the chart
plus the vector coordinates. -/
def generic : V.family.B E :=
  V.family.map (U.chartHom E) U.t.val +
    V.family.ι E fun i => algebraMap (MvPolynomial (Fin n) U.C.R) E (X i)

/-- The vector coordinates of the generic point are the variables. -/
theorem values_generic :
    U.t.values (U.generic E) = fun i => algebraMap (MvPolynomial (Fin n) U.C.R) E (X i) :=
  U.t.read _ _

/-- The torus coordinates `y'` at the generic point. -/
def coords (j : Fin (n + (model G).dim)) : E :=
  algebraMap (MvPolynomial (Fin n) U.C.R) E (U.z j)

/-- The torus coordinates are the scalar functions of the open at the
generic point. -/
theorem coords_eq (j : Fin (n + (model G).dim)) :
    U.coords E j = evaluate (U.chartHom E) (U.t.values (U.generic E)) (U.z j) := by
  rw [values_generic, coords]
  induction U.z j using MvPolynomial.induction_on with
  | C r => simp [evaluate, chartHom, MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp]; simp [evaluate]

/-- The derivative of `log_{B'}` at the generic point in the
coordinates of a basis of the Lie algebra: the pairing of `D` with
the pullbacks of the invariant differentials of the dual basis. -/
def dlog [CharZero E] [CharZero k] [Algebra.IsAlgebraic ℚ k] {m : ℕ}
    (b : Module.Basis (Fin m) k V.E.total.ratLie) :
    Derivation ℚ E E →ₗ[E] (Fin m → E) :=
  LinearMap.pi fun i =>
    LinearMap.applyₗ (R := E) (AGp.invariant (b.coord i) (U.generic E)) ∘ₗ
      (KaehlerDifferential.linearMapEquivDerivation k E).symm.toLinearMap ∘ₗ overBase k

/-- The `i`-th coordinate of `dlog D` is `D` applied to the `i`-th invariant
differential at the generic point. -/
theorem dlog_apply [CharZero E] [CharZero k] [Algebra.IsAlgebraic ℚ k] {m : ℕ}
    (b : Module.Basis (Fin m) k V.E.total.ratLie) (D : Derivation ℚ E E) (i : Fin m) :
    U.dlog E b D i = (overBase k D).liftKaehlerDifferential
      (AGp.invariant (b.coord i) (U.generic E)) := rfl

variable {E}

/-- The étale map from the polynomial ring in the torus coordinates. -/
abbrev etaleMap : MvPolynomial (Fin (n + (model G).dim)) k →+* Localization.Away U.h :=
  (algebraMap _ (Localization.Away U.h)).comp
    (eval₂Hom (algebraMap k (MvPolynomial (Fin n) U.C.R)) U.z)

/-- Reading the open in `E`. -/
def toField (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) E)) :
    Localization.Away U.h →+* E :=
  IsLocalization.Away.lift U.h (g := algebraMap (MvPolynomial (Fin n) U.C.R) E)
    ((map_ne_zero_iff _ hinj).mpr hh).isUnit

omit [Algebra k E] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) E] in
/-- Reading in `E` extends the structure map. -/
theorem toField_algebraMap (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) E))
    (a : MvPolynomial (Fin n) U.C.R) :
    U.toField hh hinj (algebraMap _ _ a) = algebraMap _ E a :=
  IsLocalization.Away.lift_eq _ _ a

/-- Polynomials in `y'` are the polynomials in `z`, read in `E`. -/
theorem aeval_coords (p : MvPolynomial (Fin (n + (model G).dim)) k) :
    aeval (U.coords E) p =
      algebraMap _ E (eval₂Hom (algebraMap k (MvPolynomial (Fin n) U.C.R)) U.z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) U.C.R) E]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, eval₂Hom_X', aeval_X, coords]

/-- The étale map, read in `E`, evaluates at `y'`. -/
theorem toField_etaleMap (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) E))
    (p : MvPolynomial (Fin (n + (model G).dim)) k) :
    U.toField hh hinj (U.etaleMap p) = aeval (U.coords E) p := by
  rw [aeval_coords, RingHom.comp_apply, toField_algebraMap]

/-- The torus coordinates are algebraically independent at the generic point. -/
theorem coords_independent [CharZero k] [CharZero E] (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) E)) :
    AlgebraicIndependent ℚ (U.coords E) := by
  have : Nontrivial (Localization.Away U.h) := (U.toField hh hinj).domain_nontrivial
  have hφ : Function.Injective U.etaleMap := injective_of_etale U.etale
  refine AlgebraicIndependent.restrictScalars (K := k) (algebraMap ℚ k).injective ?_
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hpq
  apply hφ
  simp only [aeval_coords] at hpq
  simp only [RingHom.comp_apply, hinj hpq]

/-- A derivation vanishing on the torus coordinates vanishes. -/
theorem coords_rigid [CharZero k] [Algebra.IsAlgebraic ℚ k] [CharZero E] (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) E))
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) E]
    (D : Derivation ℚ E E) (hD : ∀ j, D (U.coords E j) = 0) : D = 0 := by
  have hk : ∀ c : k, D (algebraMap k E c) = 0 := fun c => deriv_zero_of_isAlgebraic D
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom (algebraMap k E).toRatAlgHom)
  have hA : ∀ a : MvPolynomial (Fin n) U.C.R, D (algebraMap _ E a) = 0 := by
    intro a
    rw [← U.toField_algebraMap hh hinj]
    refine deriv_eq_zero_of_etale U.etale _ D (fun p => ?_) _
    rw [toField_etaleMap]
    induction p using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact hk c
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p j hp => rw [map_mul, D.leibniz, hp, aeval_X, hD, smul_zero, smul_zero, add_zero]
  ext x
  exact deriv_zero_of_isAlgebraic_adjoin
    (isAlgebraic_adjoin_range hinj (Algebra.IsAlgebraic.isAlgebraic x))
    (by rintro _ ⟨a, rfl⟩; exact hA a)

/-- **The flag data of §14 on the actual `B'`.** The coordinates are
the étale torus coordinates of the open, read at its generic point in
`E`; `δ` is differentiation along them; `dlog` is the derivative of
`log_{B'}` at the generic point in the basis `b` of the Lie algebra.
Trperiod 1092–1128. -/
def flagData [CharZero k] [Algebra.IsAlgebraic ℚ k] [CharZero E] (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) E))
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) E]
    (b : Module.Basis (Fin (n + (model G).dim)) k V.E.total.ratLie) :
    FlagData E (n + (model G).dim) :=
  FlagData.ofCoordinates (U.coords E) (U.coords_independent hh hinj)
    (U.coords_rigid hh hinj) (U.dlog E b)

end TorusCharts.ScalarOpen

end

end SectionConjecture.LogBound
