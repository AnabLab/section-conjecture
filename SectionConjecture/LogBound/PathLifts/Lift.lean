import SectionConjecture.LogBound.PathLifts.Vector

/-!
# The torsion and divisions of a vector extension

Lemma 14.1. The coordinate map to the abelian variety
identifies the full torsion subgroups over each field.
-/

namespace SectionConjecture.LogBound.PathLifts

noncomputable section

open SAV AV Vertical Marking PathCoordinates
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]
  {G : AbVar k} {r h n : ℕ} (V : Family G r)

variable [CharZero L] (hn : 0 < n)

include hn in
/-- A basis downstairs lifts uniquely column by column. Its
image is all n-torsion of the given vector extension. -/
theorem lift_basis (B : Marking.Basis h n (G.Point L)) :
    ∃ C : Marking.Basis h n (V.B L), ∀ z, V.π L (C.map z) = B.map z := by
  have h (z) : ∃ X : V.B L, V.π L X = B.map z ∧ n • X = 0 :=
    (lift V hn 0 (B.map z) ((B.annihilate z).trans (map_zero _).symm)).exists
  choose g hg ht using h
  let f : Records h n →+ V.B L := {
    toFun := g
    map_zero' := unique V hn (by rw [hg, map_zero, map_zero]) (by rw [ht, smul_zero])
    map_add' x y := unique V hn (by rw [hg, map_add, map_add, hg, hg])
      (by rw [ht, smul_add, ht, ht, zero_add]) }
  have hi : Function.Injective f := fun x y h =>
    B.inj ((hg x).symm.trans ((congrArg (V.π L) h).trans (hg y)))
  refine ⟨⟨f, hi, fun y hy => ?_⟩, hg⟩
  obtain ⟨z, hz⟩ := B.onto (V.π L y) (by rw [← map_nsmul, hy, map_zero])
  exact ⟨z, unique V hn ((hg z).trans hz) ((ht z).trans hy.symm)⟩

include hn in
/-- Surjectivity of multiplication on the abelian variety
gives surjectivity on the vector extension itself. -/
theorem surj [CharZero k] [IsAlgClosed L] :
    Function.Surjective fun X : V.B L => n • X := by
  intro Y
  obtain ⟨P, hp⟩ := PowAPI.surj G L hn (V.π L Y)
  obtain ⟨X, ⟨_, hx⟩, _⟩ := lift V hn Y P hp
  exact ⟨X, hx⟩

omit [CharZero L] in
include hn in
/-- The chosen division is natural for every change of field. -/
theorem transport {K : Type} [Field K] [Algebra k K] [CharZero K]
    (i : L →ₐ[k] K) {X Y : V.B L} (hX : n • X = Y)
    {Z : V.B K} (hp : V.π K Z = G.map i (V.π L X)) (hz : n • Z = V.map i Y) :
    V.map i X = Z :=
  unique V hn ((V.project i X).trans hp.symm) (by rw [← map_nsmul, hX, hz])

end
end SectionConjecture.LogBound.PathLifts
