import SectionConjecture.LogBound.TorusActions.Roots

/-!
# Relative torus markings at an evaluation

Use a common generator for all nonzero coordinates in Addendum `prop:L202`.
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open PathCoordinates Marking

variable {K : Type} [Field K] {h n : ℕ} {Q : Type} {y : Q → Kˣ}

/-- Roots of all torus variables at one evaluation. -/
structure Endpoint (n : ℕ) (y : Q → Kˣ) where
  ζ : Kˣ
  primitive : IsPrimitiveRoot ζ n
  r : Q → Kˣ
  power : ∀ i, r i ^ n = y i

namespace Endpoint

variable (a b c : Endpoint n y) [NeZero n]

/-- The relative change of generators. -/
theorem unit : ∃ χ : (ZMod n)ˣ, b.ζ = a.ζ ^ χ.val.val := by
  obtain ⟨j, hj, hu, he⟩ := a.primitive.isPrimitiveRoot_iff'.mp b.primitive
  refine ⟨ZMod.unitOfCoprime j hu, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hj, he]

/-- The relative exponents for every root, in the old generator. -/
theorem exponents : ∃ v : Q → ZMod n, ∀ i, b.r i = a.r i * a.ζ ^ (v i).val := by
  have h (i : Q) : ∃ j : ZMod n, b.r i = a.r i * a.ζ ^ j.val := by
    have e : (b.r i / a.r i) ^ n = 1 := by rw [div_pow, b.power, a.power, div_self']
    obtain ⟨j, hj, he⟩ := a.primitive.eq_pow_of_mem_rootsOfUnity e
    refine ⟨j, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj, he, mul_div_cancel]
  exact Classical.axiomOfChoice h

/-- Generator change on all coordinates including the Tate line. -/
def ratio : (ZMod n)ˣ := (unit a b).choose

/-- Exponents for every variable, before projecting to any selected subset. -/
def offsets : Q → ZMod n := (exponents a b).choose

/-- Realization of the generator change. -/
theorem generator : b.ζ = a.ζ ^ (a.ratio b).val.val := (unit a b).choose_spec

/-- Realization of the root differences. -/
theorem root (i : Q) : b.r i = a.r i * a.ζ ^ (a.offsets b i).val :=
  (exponents a b).choose_spec i

end Endpoint

end
end SectionConjecture.LogBound.TorusActions
