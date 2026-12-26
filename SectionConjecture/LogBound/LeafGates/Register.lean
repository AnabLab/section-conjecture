import SectionConjecture.LogBound.LeafPlacement.Motion

/-!
# The stored unit of an entire moving leaf

Trmean 37–109 and the physical column construction. Assemble
per-tag units with the same permutations as the preparation.
The index of the page and the port are shared by all factors.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

variable [Digit] {ι : Type} {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X]
    {p : Pile} (K : ArithmeticPlans ι)

variable {R : Type} [CommRing R] (i : ι)

/-- One unit per tag for the fixed page. -/
abbrev Tags (P : SeedTable) (R : Type) [CommRing R] :=
  ∀ j : P.Tag, (Matrix (K.slot P j i) (K.slot P j i) R)ˣ

/-- The gate from all moving factors, in the original table coordinates. -/
def collect (g : Tags K i P R) :
    {Y : Type} → [PeriodBounds.Alphabet Y] → {q : Pile} →
    SeedLeaf P Y q → (Matrix (K.table Y q i) (K.table Y q i) R)ˣ
  | _, _, _, @SeedLeaf.known (_) _ _ (_) _ _ => 1
  | _, _, _, .shot j _ => glReindex (K.serve P j i) (g j)
  | _, _, _, @SeedLeaf.tensor (_) _ Y Z (_) (_) q r a b =>
    glReindex (K.join Y Z q r i) (glTens (collect g a, collect g b))
  | _, _, _, @SeedLeaf.perm (_) _ _ _ (_) (_) q e a =>
    glReindex (K.send q e i) (collect g a)

/-- Collecting the inverse units gives the stored inverse. -/
theorem collect_inv (g : Tags K i P R) (a : SeedLeaf P X p) :
    collect K i (fun j => (g j)⁻¹) a = (collect K i g a)⁻¹ := by
  induction a with
  | known => rw [collect, collect, inv_one]
  | shot => rw [collect, collect, map_inv]
  | tensor a b ha hb =>
    rw [collect, collect, ha, hb, ← map_inv, ← map_inv]
    rfl
  | perm e a ha => rw [collect, collect, ha, map_inv]

end
end SectionConjecture.LogBound.LeafGates
