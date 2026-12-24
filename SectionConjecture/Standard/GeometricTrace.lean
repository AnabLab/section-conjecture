import SectionConjecture.Standard.DoubleConnecting
import SectionConjecture.Standard.GeometricKummer

/-!
# Geometric trace from the two Kummer sequences

Draft §5, equation `eq:metrogeo`. A degree map on fixed unit classes defines a trace
in degree two when the cohomology of units vanishes in degrees one and two.
-/

noncomputable section

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology
open scoped SectionConjecture.Standard.GeometricKummer

namespace SectionConjecture.Standard.GeometricKummer

section FixedClasses

variable (D L : Type) [Monoid D] [Field L] [MulSemiringAction D L]

/-- Passing from fixed units to their classes modulo powers. -/
def fixedUnitsToClasses (N : ℕ) : H0 D (UnitsMod L) →+ H0 D (Classes L N) :=
  explicitCoeff0 D (UnitsMod L) (second (D := D) (L := L) N).projDistribMulActionHom

/-- On underlying elements the map from fixed units is the quotient projection. -/
@[simp]
theorem fixedUnitsToClasses_val (N : ℕ) (u : H0 D (UnitsMod L)) :
    (fixedUnitsToClasses D L N u).val = QuotientAddGroup.mk' (Powers L N) u.val :=
  rfl

/-- A fixed unit class is in the image of the projection exactly when it has a fixed
unit representative. -/
theorem mem_range_fixedUnitsToClasses_iff {N : ℕ} (x : H0 D (Classes L N)) :
    x ∈ (fixedUnitsToClasses D L N).range ↔
      ∃ u : UnitsMod L, (∀ d : D, d • u = u) ∧ QuotientAddGroup.mk' (Powers L N) u = x.val := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, (FixedPoints.mem_addSubgroup D _ u.val).mp u.2, rfl⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨⟨u, (FixedPoints.mem_addSubgroup D _ u).mpr hu⟩, Subtype.ext hx⟩

variable {D L}

/-- A field automorphism intertwining the geometric action acts on fixed unit classes. -/
def mapFixedClasses (φ : D →* D) (σ : L ≃+* L)
    (hσ : ∀ (d : D) (a : L), σ (φ d • a) = d • σ a) (N : ℕ) :
    H0 D (Classes L N) →+ H0 D (Classes L N) :=
  explicitMap0 D (Classes L N) φ (classesMap N σ.toRingHom)
    (classesMap_smul φ σ.toRingHom hσ N)

/-- On underlying classes the map of fixed classes is induced by the field map. -/
@[simp]
theorem mapFixedClasses_val (φ : D →* D) (σ : L ≃+* L)
    (hσ : ∀ (d : D) (a : L), σ (φ d • a) = d • σ a) (N : ℕ) (x : H0 D (Classes L N)) :
    (mapFixedClasses φ σ hσ N x).val = classesMap N σ.toRingHom x.val :=
  rfl

end FixedClasses

section Trace

variable {k L D : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [MulSemiringAction D L]

local notation "H[" n "," M "]" => continuousCohomology n (ofDiscreteModule ℤ D M)

/-- A degree map on fixed unit classes induces the finite geometric trace on cohomology
with roots of unity coefficients. -/
def traceEquiv (N : ℕ) (hN : N ≠ 0)
    (hfix : ∀ (d : D) (a : k), d • algebraMap k L a = algebraMap k L a)
    (horbit : ∀ a : L, IsLocallyConstant fun d : D => d • a)
    (h₁ : Subsingleton H[1, UnitsMod L]) (h₂ : Subsingleton H[2, UnitsMod L])
    (degree : H0 D (Classes L N) →+ ZMod N) (hdegree : Function.Surjective degree)
    (hker : degree.ker = (fixedUnitsToClasses D L N).range) :
    H[2, Roots k N] ≃ₗ[ℤ] ZMod N := by
  let : ContinuousSMul D (UnitsMod L) := continuousSMul_unitsMod horbit
  exact doubleConnectingEquiv (first (k := k) (L := L) N hN hfix)
    (second (D := D) (L := L) N) h₁ h₂ degree hdegree hker

/-- The finite geometric trace is invariant under compatible changes of the acting group
and the two fields whenever the degree of fixed unit classes is preserved. -/
theorem traceEquiv_map (N : ℕ) (hN : N ≠ 0)
    (hfix : ∀ (d : D) (a : k), d • algebraMap k L a = algebraMap k L a)
    (horbit : ∀ a : L, IsLocallyConstant fun d : D => d • a)
    (h₁ : Subsingleton H[1, UnitsMod L]) (h₂ : Subsingleton H[2, UnitsMod L])
    (degree : H0 D (Classes L N) →+ ZMod N) (hdegree : Function.Surjective degree)
    (hker : degree.ker = (fixedUnitsToClasses D L N).range)
    (φ : D →ₜ* D) (σk : k ≃+* k) (σL : L ≃+* L)
    (hσ : ∀ (d : D) (a : L), σL (φ d • a) = d • σL a)
    (hcompat : ∀ a : k, σL (algebraMap k L a) = algebraMap k L (σk a))
    (hφ : ∀ x : H0 D (Classes L N), degree (mapFixedClasses φ.toMonoidHom σL hσ N x) = degree x)
    (z : H[2, Roots k N]) :
    traceEquiv N hN hfix horbit h₁ h₂ degree hdegree hker
      (_root_.ContinuousCohomology.map φ
        (ofDiscreteModulePair φ.toMonoidHom (rootsMap N σk).toAddMonoidHom.toIntLinearMap
          (rootsMap_smul φ.toMonoidHom N σk)) 2 z) =
      traceEquiv N hN hfix horbit h₁ h₂ degree hdegree hker z := by
  let : ContinuousSMul D (UnitsMod L) := continuousSMul_unitsMod horbit
  exact doubleConnectingEquiv_map (first N hN hfix) (second N) φ
    (rootsMap N σk).toAddMonoidHom (unitsMap σL.toRingHom)
    (powersMap N σL.toRingHom) (classesMap N σL.toRingHom)
    (rootsMap_smul φ.toMonoidHom N σk) (unitsMap_smul φ.toMonoidHom σL.toRingHom hσ)
    (powersMap_smul φ.toMonoidHom σL.toRingHom hσ N)
    (classesMap_smul φ.toMonoidHom σL.toRingHom hσ N)
    (unitsMap_rootsIncl N σk σL.toRingHom hcompat) (powersMap_rangeRestrict N σL.toRingHom)
    (fun _ => rfl) (classesMap_mk N σL.toRingHom)
    h₁ h₂ degree hdegree hker hφ z

end Trace

end SectionConjecture.Standard.GeometricKummer
