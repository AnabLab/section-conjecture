import SectionConjecture.LogBound.LocalSplitting.SubstTransport
import SectionConjecture.LogBound.LocalSplitting.FixedRoots
import SectionConjecture.LogBound.MarkedCharts.MixedNF
import SectionConjecture.LogBound.FullRows.Extend

/-!
# Transporting the two lifted centres to the packet embedding

Proof-InternalSpecialization §1. Only transport the witness of specialization,
before choosing the permutations of the fibres. Arbitrary enumerations of the
same two full fibres at the new centres are admissible.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize PadicMatch

/-- A substitution with the same axes and conjugate arguments. -/
structure CoeffChange {J I : Type}
    (g : qbar →+* qbar) (s t : Subst J I qbar) : Prop where
  moved : t.moved = s.moved
  axis : t.ι = s.ι
  args : ∀ j ∈ s.moved, t.U j = up g (s.U j)

theorem CoeffChange.rooted {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {g : qbar →+* qbar} {s t : Subst J I qbar} (h : CoeffChange g s t)
    {f : Puiseux J qbar} (hf : f ∈ s.Rooted) : up g f ∈ t.Rooted := by
  intro i hi j hj
  rw [support_up] at hi
  rw [h.moved] at hj
  exact hf i hi j hj

private theorem spec_up_coeff {A B : Type} [Fintype A] [Fintype B]
    {W : Type} [NormedField W] (σ : qbar →+* W) (g : qbar →+* qbar)
    (a : A → W) (f : Puiseux (A ⊕ B) qbar) :
    spec σ a (up g f) = spec (σ.comp g) a f := by
  ext i
  simp only [coeff_spec', coeff_up, RingHom.comp_apply]

/-- Transport of the vertex changes the marking by a deck element. The
argument of an arbitrary function on the marked chart absorbs that action. -/
theorem FullList.up_value {S : Bottom} {M : MarkedChart S} {U : Coords S} {n e : ℕ}
    {L : Type} {q₀ q₁ : S.A →+* qbar} {c : Fin (n + 1) → S.A}
    {cusp : Fin (n + 1) → Polynomial qbar}
    (g : qbar →+* qbar) (hq : q₁ = g.comp q₀) (hc : ∀ i, (cusp i).map g = cusp i)
    (F : FullList M U q₀ c cusp e L) (F' : FullList M U q₁ c cusp e L)
    (x : L) (i : Fin (n + 1)) (y : M.F.A) :
    ∃ z, F'.γ x i y = up g (F.γ x i z) := by
  have hC : (up g).comp (HahnSeries.C : qbar →+* Puiseux U.Var qbar) =
      HahnSeries.C.comp g := RingHom.ext fun a => by
    simp only [RingHom.comp_apply, HahnSeries.C_apply, up_single]
  obtain ⟨d, hd⟩ := M.exists_push_eq_of U (y := (up g).comp (F.γ x i)) (z := F'.γ x i)
    (fun a => by
      rw [RingHom.comp_apply, F.base, F'.base, hq, ← U.up_comp_baseSeries, RingHom.comp_apply])
    (by
      rw [RingHom.comp_apply, F.line, F'.line, map_add, hq, ← U.up_comp_baseSeries,
        RingHom.comp_apply, Polynomial.hom_eval₂, hC, map_pow, U.up_zRoot,
        ← Polynomial.eval₂_map, hc])
  exact ⟨M.F.act d⁻¹ y, (RingHom.congr_fun hd y).symm⟩

variable {p : ℕ} [Fact p.Prime]

/-- The roots are already in the completion. Only the coefficient map changes. -/
abbrev RootData.atPlace (R : RootData p) (σ : qbar →+* ℂ_[p]) : RootData p := { R with σ := σ }

/-- Use the actual packet substitutions and full lists at the two lifts.
The auxiliary test is inherited from the original tuple at the original
place. -/
def LevelWitness.atPlace {R : RootData p} (w : LevelWitness R) (σ : qbar →+* ℂ_[p])
    (g : qbar →+* qbar) (hσ : R.σ = σ.comp g)
    (qa qb : w.S.A →+* qbar) (hqa : qa = g.comp w.qa) (hqb : qb = g.comp w.qb)
    (sa : Subst w.U.Var (R.A ⊕ R.B) qbar) (sb : Subst w.U.Var R.B qbar)
    (changes : CoeffChange g w.s sa ∧ CoeffChange g w.s' sb)
    (hc : ∀ v, (w.cusp v).map g = w.cusp v)
    (Fa : ∀ v, FullList w.M w.U qa (fun _ : Fin 1 => w.c v) (fun _ => w.cusp v) w.M.e (w.La v))
    (Fb : ∀ v, FullList w.M w.U qb (fun _ : Fin 1 => w.c v) (fun _ => w.cusp v) w.M.e (w.Lb v)) :
    LevelWitness (R.atPlace σ) where
  S := w.S
  M := w.M
  U := w.U
  qa := qa
  qb := qb
  s := sa
  s' := sb
  hm := changes.1.moved.trans (w.hm.trans changes.2.moved.symm)
  hι v hv := by
    rw [changes.1.axis, changes.2.axis]
    rw [changes.1.moved] at hv
    exact w.hι v hv
  hnone := by rw [changes.1.moved]; exact w.hnone
  hU j hj := by
    rw [changes.1.moved] at hj
    have hj' : some j ∈ w.s'.moved := w.hm ▸ hj
    rw [changes.1.args _ hj, changes.2.args _ hj', hqa, hqb, spec_up_coeff, ← FullRows.up_comp]
    simpa only [hσ, RingHom.comp_apply] using w.hU j hj
  hkept j hj := by
    rw [changes.1.moved] at hj
    rw [hqa, hqb, RingHom.comp_apply, RingHom.comp_apply, w.hkept j hj]
  hlift x := by
    rw [hqa, hqb, ← w.U.up_comp_baseSeries, RingHom.comp_apply,
      Subst.run_up g changes.1.moved changes.1.axis changes.1.args, spec_up_coeff]
    simpa only [hσ, RingHom.comp_apply] using w.hlift x
  b₀ := w.b₀
  hb₀ := w.hb₀
  V := w.V
  c := w.c
  cusp := w.cusp
  La := w.La
  Lb := w.Lb
  Fa := Fa
  Fb := Fb
  hγ v x i y := by
    obtain ⟨z, hz⟩ := FullList.up_value g hqa (fun _ => hc v) (w.Fa v) (Fa v) x i y
    rw [hz]
    exact changes.1.rooted (w.hγ v x i z)
  hγ' v x i y := by
    obtain ⟨z, hz⟩ := FullList.up_value g hqb (fun _ => hc v) (w.Fb v) (Fb v) x i y
    rw [hz]
    exact changes.2.rooted (w.hγ' v x i z)
  hconv₀ v x i y := by
    obtain ⟨z, hz⟩ := FullList.up_value g hqa (fun _ => hc v) (w.Fa v) (Fa v) x i y
    rw [hz]
    apply RunConv.up_coeff g changes.1.moved changes.1.axis changes.1.args
    simpa only [hσ, RingHom.comp_apply] using w.hconv₀ v x i z

end SectionConjecture.LogBound.LocalSplitting
