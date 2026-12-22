import SectionConjecture.LogBound.Kummer
import SectionConjecture.LogBound.Kummer.Criterion
import Mathlib.FieldTheory.Galois.Basic

/-!
# The arithmetic Galois action on the projected abelian variety

The finite-level criterion applies to the geometric points of the
algebraic abelian variety of §11 (`sec:kummer2`). The automorphisms
fix only the arithmetic graph before the torsion condition is imposed.
-/

open SAV

namespace SectionConjecture.LogBound.Kummer

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  (A : AbVar F) (L : IntermediateField F K)

/-- The natural action on geometric points. -/
def action : L.fixingSubgroup →* AddMonoid.End (A.Point K) where
  toFun g := A.map g.val.toAlgHom
  map_one' := by
    ext x
    exact A.map_id x
  map_mul' g h := by
    ext x
    exact A.map_comp g.val.toAlgHom h.val.toAlgHom x

theorem action_base (P : A.Point L) (g : L.fixingSubgroup) :
    action A L g (A.map L.val P) = A.map L.val P := by
  have he : g.val.toAlgHom.comp L.val = L.val := by
    ext z
    exact (L.mem_fixingSubgroup_iff _).mp g.property _ z.property
  change A.map g.val.toAlgHom _ = _
  rw [← A.map_comp, he]

variable {p : ℕ} [Fact p.Prime] [Algebra F ℂ_[p]]

/-- Translation part of Proposition 11.1 (`prop:kummer2`), conditional
on point divisibility, faithfulness, saturation, the row bound and the
central scalars. -/
theorem floor_of_bounds {L : IntermediateField F ℂ_[p]} {P : A.Point ℂ_[p]}
    {E : Order (action A L)} {d b c : ℕ}
    (hP : ∃ x : A.Point L, A.map L.val x = P)
    (hdiv : ∀ n : ℕ, ∃ Q : A.Point ℂ_[p], (2 ^ n : ℕ) • Q = P)
    (hf : E.Faithful P) (hi : E.IndexBound P d)
    (hr : E.RowBound P c) (hb : Scalars (action A L) b) :
    TranslationFloor A L P (d + b + c) := by
  obtain ⟨x, rfl⟩ := hP
  intro n
  refine ⟨hdiv n, ?_⟩
  intro Q τ hQ hτ
  obtain ⟨_, g, hg, he⟩ := Order.covers (action_base A L x) hf hi hr hb hQ τ hτ
  exact ⟨g.val, (L.mem_fixingSubgroup_iff _).mp g.property, hg, he⟩

end
end SectionConjecture.LogBound.Kummer
