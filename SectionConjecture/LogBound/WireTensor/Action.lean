import SectionConjecture.LogBound.WireTensor.Generators

/-!
# Tensor products of literal arrows on generators

The finite-place version of [S]'s literal product construction,
used with the wire products of Lemma 21.4 (`lem:permfix`).
Here the generators have no conditioning equations. The ultrametric
entrywise bound lets us multiply the local norm bounds.
-/

open Matrix

namespace SectionConjecture.LogBound.WireTensor

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical Kronecker

open Schanuel.ShiftedLattice Filter

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {R S : Reg ι}

/-- The budgets of column operators add on the two product layouts. -/
theorem cost {l m n k : PortLayout} {t a b : ℝ}
    {E : Matrix n.port m.port ℂ} {F : Matrix l.port k.port ℂ}
    (h : ValuedColumnCost t m n E a) (j : ValuedColumnCost t k l F b) :
    ValuedColumnCost t (m.prod k) (n.prod l) (E ⊗ₖ F) (a + b) := by
  refine ⟨add_nonneg h.nonneg j.nonneg, ?_, ?_⟩
  · change TP ((n.prod l).bank.prod (m.prod k).bank) _ _
    rw [PortLayout.prod_bank, PortLayout.prod_bank]
    let D := (n.bank.prod l.bank).prod (m.bank.prod k.bank)
    have h₁ : D.Local (n.bank.prod m.bank) (fun z => (z.1.1, z.2.1)) :=
      fun _ _ _ e => ⟨e.1.1, e.2.1⟩
    have h₂ : D.Local (l.bank.prod k.bank) (fun z => (z.1.2, z.2.2)) :=
      fun _ _ _ e => ⟨e.1.2, e.2.2⟩
    exact (h.tpBank.pull h₁).mul (j.tpBank.pull h₂)
  · rw [add_div, Real.exp_add]
    exact h.op.kronecker j.op

section

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [HasFullValueGroup] in
/-- On generators, solution preservation is exactly a matrix equation. -/
theorem action_iff {p q : Gen X} {M : Matrix X X ℂ}
    {E : Matrix q.portLayout.port p.portLayout.port ℂ} :
    p.pp.Action q.pp M E ↔ q.mat * E = M * p.mat := by
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (PP.sol_pp ..).mp (h ((PP.sol_pp ..).mpr rfl))
  · intro h v x hx
    rw [PP.sol_pp] at hx ⊢
    rw [mulVec_mulVec, h, ← mulVec_mulVec, hx]

omit [HasFullValueGroup] in
/-- The two hub maps and the two cloud operations tensor together. -/
theorem action {p p' : Gen X} {q q' : Gen Y}
    {M : Matrix X X ℂ} {N : Matrix Y Y ℂ}
    {E : Matrix p'.portLayout.port p.portLayout.port ℂ}
    {F : Matrix q'.portLayout.port q.portLayout.port ℂ}
    (h : p.pp.Action p'.pp M E) (j : q.pp.Action q'.pp N F) :
    (p.prod q).pp.Action (p'.prod q').pp (M ⊗ₖ N) (E ⊗ₖ F) := by
  apply action_iff.mpr
  change (p'.mat ⊗ₖ q'.mat) * (E ⊗ₖ F) = (M ⊗ₖ N) * (p.mat ⊗ₖ q.mat)
  rw [← mul_kronecker_mul, action_iff.mp h, action_iff.mp j, mul_kronecker_mul]

end

namespace Source

variable {p p' : Source W R} {q q' : Source W S}
  {M : Mats R.toFrame R} {N : Mats S.toFrame S}

/-- Literal arrows between the two factors give one on the product,
with no interchange hypothesis. -/
theorem tensor (h : p.rep.Lit p'.rep M) (j : q.rep.Lit q'.rep N) :
    (p.prod q).rep.Lit (p'.prod q').rep (fun i => M i ⊗ₖ N i) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, j⟩ := j
  refine ⟨fun i => a i + b i, by simpa only [add_div] using ha.add hb, ?_⟩
  filter_upwards [h, j] with i hi ji
  obtain ⟨E, he, hE⟩ := hi
  obtain ⟨F, hf, hF⟩ := ji
  exact ⟨_, cost he hf, action (p := p.g i) (q := q.g i)
    (p' := p'.g i) (q' := q'.g i) hE hF⟩

/-- The tensor of two literal inclusions is an inclusion. -/
theorem tensor_le [ValuedLatticeLaws] (h : p.rep.Lit p'.rep 1) (j : q.rep.Lit q'.rep 1) :
    (p.prod q).rep.lat ≤ (p'.prod q').rep.lat := by
  apply ValuedPresentation.Lit.lat_le
  apply (tensor h j).congr
  exact .of_forall fun _ => Matrix.one_kronecker_one

end Source

end
end SectionConjecture.LogBound.WireTensor
