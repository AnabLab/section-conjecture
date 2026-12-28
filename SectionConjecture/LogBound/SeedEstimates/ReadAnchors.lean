import SectionConjecture.LogBound.SeedEstimates.RelationChange

/-!
# Changing the anchors of a relation

Trmark 298–318 and basischange 70–105. A change of the anchors that fixes
every measured sample moves the whole relation at once. The registers and
the measured values stay the same. Only the relation and the comparison
at the output change.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Nonstandard Grid Wire Wire.Register ValuedLattice

variable [M : World] [Arith M] [BandRules M] {ρ : ★ℝ} {a : ★ Arena} {τ : Temp}
    {A B : Wire} {L : Type} {b : RegisterModel ρ a τ}
    {x : L → A.Register a} {X : L → b.Obj B}
    {s f : Hom A A} {t h : Hom B B} {R S : A.E → B.E → Prop}

/-- Move a relation by a change `f` of the anchors that commutes with the
change of frame `s` and fixes every live sample. The registers `x`, the
measured values `X` and the input change `s` stay the same. -/
theorem ReadsIn.relabel (e : ReadsIn b s t R x X) (move : Matches f h S R)
    (hf : f.Surj) (sq : f.comp s = s.comp f)
    (fixes : ∀ l, Live ρ τ (x l) → push f (b.obj (x l)) = b.obj (x l)) :
    ReadsIn b s (t.comp h) S x X := by
  obtain ⟨T, cmp, d, rel, read⟩ := e
  refine ⟨fun u v => T (f u) v, fun u v => ?_,
    ⟨d.via, d.q.comp f, d.i, d.surj.comp hf, d.inj⟩, fun u v => ?_, fun l => ⟨(read l).1, ?_⟩⟩
  · rw [move u v, cmp, ← Hom.comp_apply s f, ← sq, Hom.comp_apply, Hom.comp_apply]
  · simp only [rel, Hom.comp_apply]
  · rw [← (read l).2]
    simp only [residue, push_comp, fixes l (read l).1]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
