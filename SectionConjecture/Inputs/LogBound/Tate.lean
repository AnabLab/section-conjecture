import SectionConjecture.LogBound.Projection.Recovery
import SectionConjecture.LogBound.Kummer.Tate
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Proposed classical inputs for the fixed arithmetic image in §11

The Tate module here is TauCeti's actual inverse limit. Its rationalization
is by extension of scalars. A homomorphism on geometric points belongs to
the integral order if represented by a morphism over the number field.
Throughout, K may be any algebraically closed overfield of F. This is
the geometric-point convention for the usual absolute Galois action:
the torsion points descend to the relative algebraic closure by
`SAV.PowAPI.desc`, and automorphisms there extend to K.

The four propositions are collected in `LogBoundClassical`.
The application is at two. No assumption concerns the changing field.
-/

open SAV TauCeti Module
open scoped TensorProduct

namespace SectionConjecture.LogBound.FixedField

noncomputable section

variable {F : Type} [Field F]
  (A : AbVar F) (K : Type) [Field K] [Algebra F K] (ℓ : ℕ) [Fact ℓ.Prime]

abbrev V := ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ (A.Point K)

def linear (f : AddMonoid.End (A.Point K)) : Module.End ℚ_[ℓ] (V A K ℓ) :=
  Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] (TateModule ℓ (A.Point K))
    (TateModule.mapLinearMap f)

def algebra := Algebra.adjoin ℚ_[ℓ] (Set.range fun σ : K ≃ₐ[F] K => linear A K ℓ (A.map σ.toAlgHom))

/-- Milne, *Abelian Varieties*, v1.1, Thm 9.14, PDF p. 48, for
endomorphisms in characteristic zero. Take the finite generation
and the restriction of injectivity to integral maps. Used in
Proposition 11.1 (`prop:kummer2`) for the finite ring basis and for
rational idempotents. TauCeti's `TateModule.mapLinearMap` constructs
the action. Its freeness statements concern the Tate module itself.
OAI's `PeriodRelations.GoodReduction.TateConjecture` concerns
reductions over finite fields. Neither gives this integral result, but
it should follow from OAI's period lattices: to be proved as
`Standard.integralEndomorphisms`. -/
def IntegralEndomorphisms : Prop :=
  ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosed K]
    (A : AbVar F), Module.Finite ℤ (Projection.ring A K) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (f : AddMonoid.End (A.Point K)), AV.Represented f →
      TateModule.mapLinearMap (p := ℓ) f = 0 → f = 0

/-- Faltings (1983 with 1984 correction), semisimplicity, as stated
in Milne, *Abelian Varieties*, v1.1, Thm 19.2, PDF p. 74. Used in (11.4)
`eq:matrix` and in choosing projections. Stable subspaces for the
Galois group and for its generated algebra agree. The finite test
in OAI `MumfordTate/H/SystemsCalc.lean` (`CoefficientBound`) is a
bound on matrix coefficients. `GoodReduction.TateConjecture` treats
Frobenius over finite fields. Neither proves this assertion. It should
follow from OAI's Mumford–Tate theorem
(`MumfordTate.Spec.Claim.Theorem.assembled`): to be proved as
`Standard.faltings_semisimplicity`. -/
def FaltingsSemisimplicity : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] [IsAlgClosed K]
    (A : AbVar F) (ℓ : ℕ) [Fact ℓ.Prime],
    IsSemisimpleModule (algebra A K ℓ) (V A K ℓ)

/-- Faltings, isogeny theorem, as in Milne, *Abelian Varieties*,
v1.1, Thm 19.3, PDF p. 74. The surjectivity direction for A = B, after
inverting ℓ. Used in (11.4) `eq:matrix`. OAI's finite-field
`GoodReduction.TateConjecture` does not apply to number fields.
TauCeti gives the Tate module but no surjectivity theorem here. It
should follow from OAI's Mumford–Tate theorem: to be proved as
`Standard.faltings_commutant`. -/
def FaltingsCommutant : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] [IsAlgClosed K]
    (A : AbVar F) (ℓ : ℕ) [Fact ℓ.Prime] (X : Module.End ℚ_[ℓ] (V A K ℓ)),
    (∀ σ : K ≃ₐ[F] K, linear A K ℓ (A.map σ.toAlgHom) * X =
      X * linear A K ℓ (A.map σ.toAlgHom)) →
      X ∈ Submodule.span ℚ_[ℓ] ((linear A K ℓ) '' (Projection.ring A K : Set _))

/-- Bogomolov, *Points of finite order on an Abelian variety*, Izv.
44 (1980), §2 Thm 3, scalar open subgroup consequence. We retain the
scalars 1 + ℓ^b for all sufficiently large b. In dimension zero
the assertion is tautological. Used in (11.4) `eq:matrix`. OAI's
`BogomolovPop` is Kummer theory of multiplicative groups. The
`MumfordTate` finite test and the TauCeti inverse limit do not
give an open subgroup of scalars on an abelian Tate module. -/
def Bogomolov : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] [IsAlgClosed K]
    (A : AbVar F) (ℓ : ℕ) [Fact ℓ.Prime], ∃ b₀ : ℕ, ∀ b ≥ b₀,
      ∃ σ : K ≃ₐ[F] K, TateModule.mapLinearMap (p := ℓ) (A.map σ.toAlgHom) =
        (1 + ℓ ^ b : ℕ) • (1 : Module.End ℤ_[ℓ] (TateModule ℓ (A.Point K)))

end
end SectionConjecture.LogBound.FixedField

namespace SectionConjecture

/-- Standard mathematical hypotheses for (L). For the dependency
search and references see the four source propositions above and
`blueprint/InputReviews.md`. -/
structure LogBoundClassical : Prop where
  /-- Milne AV 9.14. TauCeti gives the Tate action but no finite
  generation of represented integral endomorphisms. -/
  integral : LogBound.FixedField.IntegralEndomorphisms
  /-- Milne AV 19.2. The OAI reduction results are over finite fields. -/
  semisimple : LogBound.FixedField.FaltingsSemisimplicity
  /-- Milne AV 19.3. OAI's Frobenius commutant over a finite field
  does not cover number fields. -/
  commutant : LogBound.FixedField.FaltingsCommutant
  /-- Bogomolov 1980, §2, Thm 3. The OAI multiplicative Kummer
  theories do not supply scalar homotheties for abelian varieties. -/
  scalar : LogBound.FixedField.Bogomolov

end SectionConjecture
