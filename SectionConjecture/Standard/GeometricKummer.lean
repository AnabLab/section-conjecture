import SectionConjecture.Standard.EulerSequence
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Kummer sequences for the geometric pro-p extension

Splitting the power map on the units at its image gives the two short exact sequences
used for the finite geometric trace in draft §5.
-/

noncomputable section

open TauCeti TauCeti.ContCohomology
open Polynomial

namespace SectionConjecture.Standard.GeometricKummer

variable (k L : Type) [Field k] [Field L]

/-- Roots of unity over the constant field, written additively. -/
abbrev Roots (N : ℕ) := Additive (rootsOfUnity N k)

/-- Units of the geometric extension, written additively. -/
abbrev UnitsMod := Additive Lˣ

scoped instance rootsTopology (N : ℕ) : TopologicalSpace (Roots k N) := ⊥
scoped instance rootsDiscrete (N : ℕ) : DiscreteTopology (Roots k N) := ⟨rfl⟩
scoped instance unitsTopology : TopologicalSpace (UnitsMod L) := ⊥
scoped instance unitsDiscrete : DiscreteTopology (UnitsMod L) := ⟨rfl⟩

/-- Raising units to the given power. -/
def power (N : ℕ) : UnitsMod L →+ UnitsMod L :=
  (powMonoidHom N).toAdditive

/-- The subgroup of powers of units. -/
abbrev Powers (N : ℕ) := (power L N).range

/-- The group of units modulo powers. -/
abbrev Classes (N : ℕ) := UnitsMod L ⧸ Powers L N

/-- In multiplicative notation the power map is ordinary exponentiation. -/
@[simp]
theorem power_toMul (N : ℕ) (u : UnitsMod L) : (power L N u).toMul = u.toMul ^ N := rfl

/-- In additive notation the power map is multiplication by the exponent. -/
theorem power_apply (N : ℕ) (u : UnitsMod L) : power L N u = N • u := rfl

variable {k L}
variable {D : Type} [Monoid D]

scoped instance rootsAction (k : Type) [Field k] (N : ℕ) :
    DistribMulAction D (Roots k N) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- The geometric group fixes the constant roots of unity. -/
@[simp]
theorem roots_smul (N : ℕ) (d : D) (x : Roots k N) : d • x = x := rfl

variable [MulSemiringAction D L]

scoped instance unitsAction : DistribMulAction D (UnitsMod L) where
  smul d u := Additive.ofMul (Units.map (MulSemiringAction.toRingHom D L d) u.toMul)
  one_smul u := Additive.toMul.injective (Units.ext (one_smul D (u.toMul : L)))
  mul_smul d d' u := Additive.toMul.injective (Units.ext (mul_smul d d' (u.toMul : L)))
  smul_zero d := Additive.toMul.injective (Units.ext (smul_one d))
  smul_add d u v := Additive.toMul.injective (Units.ext (smul_mul' d (u.toMul : L) (v.toMul : L)))

/-- The unit action is induced by the field action. -/
@[simp]
theorem units_smul_coe (d : D) (u : UnitsMod L) : ((d • u).toMul : L) = d • (u.toMul : L) :=
  rfl

private theorem powers_stable (N : ℕ) (d : D) (x : UnitsMod L) (hx : x ∈ Powers L N) :
    d • x ∈ Powers L N := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨d • y, (map_nsmul (DistribSMul.toAddMonoidHom (UnitsMod L) d) N y).symm⟩

scoped instance powersAction (N : ℕ) : DistribMulAction D (Powers L N) :=
  (Powers L N).restrictDistribMulAction (powers_stable N)

scoped instance classesAction (N : ℕ) : DistribMulAction D (Classes L N) :=
  (Powers L N).quotientDistribMulAction (powers_stable N)

variable [Algebra k L]

/-- Inclusion of the constant roots of unity into the units of the geometric extension. -/
def rootsIncl (N : ℕ) : Roots k N →+ UnitsMod L :=
  ((Units.map (algebraMap k L)).comp (rootsOfUnity N k).subtype).toAdditive

/-- The inclusion of roots of unity acts by the given embedding of fields. -/
@[simp]
theorem rootsIncl_coe (N : ℕ) (x : Roots k N) :
    ((rootsIncl (L := L) N x).toMul : L) = algebraMap k L ((x.toMul : kˣ) : k) :=
  rfl

private theorem rootsIncl_injective (N : ℕ) :
    Function.Injective (rootsIncl (k := k) (L := L) N) :=
  fun _ _ h => Additive.toMul.injective (Subtype.ext (Units.ext
    ((algebraMap k L).injective (congrArg (fun u : UnitsMod L => (u.toMul : L)) h))))

private theorem rootsIncl_exact [IsAlgClosed k] (N : ℕ) (hN : N ≠ 0) :
    Function.Exact (rootsIncl (k := k) (L := L) N) (power L N) := by
  intro u
  constructor
  · intro hu
    have hu' : (u.toMul : L) ^ N = 1 := congrArg (fun z : UnitsMod L => (z.toMul : L)) hu
    let P : k[X] := X ^ N - C 1
    have hP : P ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN) 1
    have hroot : (P.map (algebraMap k L)).IsRoot (u.toMul : L) := by simp [P, hu']
    obtain ⟨a, ha⟩ := (IsAlgClosed.splits P).mem_range_of_isRoot hP hroot
    have haN : a ^ N = 1 := (algebraMap k L).injective (by rw [map_pow, map_one, ha, hu'])
    let : NeZero N := ⟨hN⟩
    refine ⟨Additive.ofMul (rootsOfUnity.mkOfPowEq a haN), ?_⟩
    exact Additive.toMul.injective (Units.ext ha)
  · rintro ⟨a, rfl⟩
    apply Additive.toMul.injective
    apply Units.ext
    change (algebraMap k L ((a.toMul : kˣ) : k)) ^ N = 1
    rw [← map_pow, (mem_rootsOfUnity' N _).mp a.toMul.2, map_one]

/-- The first Kummer sequence with the power map valued in its image. -/
def first [IsAlgClosed k] (N : ℕ) (hN : N ≠ 0)
    (hfix : ∀ (d : D) (a : k), d • algebraMap k L a = algebraMap k L a) :
    DiscreteShortExact D (Roots k N) (UnitsMod L) (Powers L N) where
  incl := rootsIncl N
  proj := (power L N).rangeRestrict
  incl_equivariant d x := Additive.toMul.injective (Units.ext (by
    simp only [roots_smul, rootsIncl_coe, units_smul_coe, hfix]))
  proj_equivariant d u := Subtype.ext (by
    change power L N (d • u) = d • power L N u
    exact (map_nsmul (DistribSMul.toAddMonoidHom (UnitsMod L) d) N u).symm)
  incl_injective := rootsIncl_injective N
  proj_surjective := AddMonoidHom.rangeRestrict_surjective _
  exact := fun u => (show (power L N).rangeRestrict u = 0 ↔ power L N u = 0 from
    Subtype.ext_iff).trans (rootsIncl_exact N hN u)

/-- The second Kummer sequence with quotient by the power subgroup. -/
def second (N : ℕ) : DiscreteShortExact D (Powers L N) (UnitsMod L) (Classes L N) :=
  DiscreteShortExact.ofAddSubgroup (Powers L N) (powers_stable N)

/-- The action of an automorphism of the constant field on its roots of unity. -/
def rootsMap (N : ℕ) (σ : k ≃+* k) : Roots k N ≃+ Roots k N :=
  (σ.toMulEquiv.restrictRootsOfUnity N).toAdditive

/-- On underlying field elements the map of roots is the given automorphism. -/
@[simp]
theorem rootsMap_coe (N : ℕ) (σ : k ≃+* k) (x : Roots k N) :
    (((rootsMap N σ x).toMul : kˣ) : k) = σ ((x.toMul : kˣ) : k) := rfl

/-- The map of unit groups induced by a field endomorphism. -/
def unitsMap (σ : L →+* L) : UnitsMod L →+ UnitsMod L := (Units.map σ).toAdditive

/-- On underlying field elements the map of units is the given endomorphism. -/
@[simp]
theorem unitsMap_coe (σ : L →+* L) (u : UnitsMod L) :
    ((unitsMap σ u).toMul : L) = σ (u.toMul : L) := rfl

private theorem unitsMap_mem_powers (N : ℕ) (σ : L →+* L) {u : UnitsMod L} (hu : u ∈ Powers L N) :
    unitsMap σ u ∈ Powers L N := by
  obtain ⟨v, rfl⟩ := hu
  exact ⟨unitsMap σ v, by rw [power_apply, power_apply, map_nsmul]⟩

/-- The induced map on the subgroup of powers. -/
def powersMap (N : ℕ) (σ : L →+* L) : Powers L N →+ Powers L N where
  toFun u := ⟨unitsMap σ u.val, unitsMap_mem_powers N σ u.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' u v := Subtype.ext (map_add _ u.val v.val)

/-- The induced map on units modulo powers. -/
def classesMap (N : ℕ) (σ : L →+* L) : Classes L N →+ Classes L N :=
  QuotientAddGroup.map (Powers L N) (Powers L N) (unitsMap σ) (fun _ => unitsMap_mem_powers N σ)

/-- The map of powers agrees with the unit map under inclusion. -/
@[simp]
theorem powersMap_val (N : ℕ) (σ : L →+* L) (u : Powers L N) :
    (powersMap N σ u).val = unitsMap σ u.val := rfl

/-- The map of classes commutes with the quotient projection. -/
@[simp]
theorem classesMap_mk (N : ℕ) (σ : L →+* L) (u : UnitsMod L) :
    classesMap N σ (QuotientAddGroup.mk' (Powers L N) u) =
      QuotientAddGroup.mk' (Powers L N) (unitsMap σ u) := rfl

/-- Compatibility of an automorphism of constants and a field endomorphism with the
inclusion into the units of the geometric extension. -/
theorem unitsMap_rootsIncl (N : ℕ) (σk : k ≃+* k) (σL : L →+* L)
    (hσ : ∀ a : k, σL (algebraMap k L a) = algebraMap k L (σk a))
    (x : Roots k N) :
    unitsMap σL (rootsIncl N x) = rootsIncl N (rootsMap N σk x) :=
  Additive.toMul.injective (Units.ext (hσ ((x.toMul : kˣ) : k)))

/-- Endomorphisms commute with the first projection. -/
theorem powersMap_rangeRestrict (N : ℕ) (σ : L →+* L) (u : UnitsMod L) :
    powersMap N σ ((power L N).rangeRestrict u) = (power L N).rangeRestrict (unitsMap σ u) :=
  Subtype.ext (by
    change unitsMap σ (power L N u) = power L N (unitsMap σ u)
    simp only [power_apply, map_nsmul])

section Naturality

variable (φ : D →* D) (σ : L →+* L)
  (hσ : ∀ (d : D) (a : L), σ (φ d • a) = d • σ a)

/-- The map of roots of unity intertwines the trivial geometric actions. -/
theorem rootsMap_smul (N : ℕ) (σk : k ≃+* k) (d : D) (u : Roots k N) :
    rootsMap N σk (φ d • u) = d • rootsMap N σk u :=
  rfl

include hσ in
/-- The unit maps intertwine the field actions. -/
theorem unitsMap_smul (d : D) (u : UnitsMod L) :
    unitsMap σ (φ d • u) = d • unitsMap σ u :=
  Additive.toMul.injective (Units.ext (hσ d (u.toMul : L)))

include hσ in
/-- Restricting the unit map to powers preserves the intertwining identity. -/
theorem powersMap_smul (N : ℕ) (d : D) (u : Powers L N) :
    powersMap N σ (φ d • u) = d • powersMap N σ u :=
  Subtype.ext (unitsMap_smul φ σ hσ d u.val)

include hσ in
/-- Passing the unit map to classes modulo powers preserves the intertwining identity. -/
theorem classesMap_smul (N : ℕ) (d : D) (q : Classes L N) :
    classesMap N σ (φ d • q) = d • classesMap N σ q := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (Powers L N) q
  exact congrArg (QuotientAddGroup.mk' (Powers L N)) (unitsMap_smul φ σ hσ d u)

end Naturality

/-- Continuity of the discrete action on units from local constancy of field orbits. -/
theorem continuousSMul_unitsMod {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G L]
    (h : ∀ a : L, IsLocallyConstant fun g : G => g • a) : ContinuousSMul G (UnitsMod L) := by
  refine continuousSMul_iff_stabilizer_isOpen.mpr fun u => ?_
  have he : (MulAction.stabilizer G u : Set G) = {g : G | g • (u.toMul : L) = (u.toMul : L)} := by
    ext g
    exact ⟨fun hg => congrArg (fun x : UnitsMod L => (x.toMul : L)) hg,
      fun hg => Additive.toMul.injective (Units.ext hg)⟩
  rw [he]
  exact (h (u.toMul : L)).isOpen_fiber _

end SectionConjecture.Standard.GeometricKummer
