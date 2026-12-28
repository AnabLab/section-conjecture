import SectionConjecture.LogBound.PriceChange.ChargedPool

/-!
# A common scalar pool over the whole origin fibre

Trchoice 89–104. The lifts of the origin of a fixed translated
cover form a fixed finite set. Sum their prices once, retaining
all markings and uniform local and global charges as the level
and the number of issued scalar paths vary.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open TorusCharts SAV AV Vertical MarkedCharts MovingGates Transport Adapter SeedEstimates
open Real (log)
open scoped Classical

namespace MovingGates

open CompositeHeights (Airy)

/-- Increasing both the coordinate prices and the main price
preserves the mark and the prices of all Taylor coefficients. -/
theorem lit_mono {S : Bottom} {W : Coords S} {M : MarkedChart S}
    {Y : Type} {r : Route S Y} {γ : r.Markings M W}
    {w w' : Ink W.Var} (hl : Lit w r γ) (hs : ∀ v, w.s v ≤ w'.s v)
    (hh : ∀ v, w.h v ≤ w'.h v) : Lit w' r γ := by
  intro i
  obtain ⟨spot, t, ht, runs⟩ := hl i
  refine ⟨fun v => (spot v).mono (hh v) (w'.nn v) le_rfl (hs v), t, ht, fun y => ?_⟩
  obtain ⟨p, o, hp⟩ := runs y
  refine ⟨p, o, fun v k => (hp v k).mono (hh v) (w'.nn v) le_rfl ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hs v) (Nat.cast_nonneg k))

namespace Ink

variable {J Z : Type} [Fintype Z] (w : Z → Ink J)

/-- One price for the fixed fibre, with the extra archimedean
unit so that the empty fibre is also covered. -/
def fibre : Ink J :=
  let s := Airy.joint Finset.univ (fun x => (w x).s) + Airy.arch 1 zero_le_one
  { s := s
    h := fun v _ => s v
    h_nonneg := fun v _ => s.nonneg v
    hs := fun _ _ => le_rfl
    lamp := fun v => by
      have he : infinity v.base = v.arch 1 := by simp [infinity, Emb.arch]
      rw [he]
      exact le_add_of_nonneg_left ((Airy.joint Finset.univ (fun x => (w x).s)).nonneg v) }

theorem le_fibre (x : Z) (v : Emb qbar) : (w x).s v ≤ (fibre w).s v :=
  (Airy.le_joint Finset.univ (fun x => (w x).s) v (Finset.mem_univ x)).trans
    (le_add_of_nonneg_right (v.arch_nonneg zero_le_one))

theorem lit_fibre {S : Bottom} {W : Coords S} {M : MarkedChart S}
    {Y : Type} {r : Route S Y} {γ : r.Markings M W}
    (w : Z → Ink W.Var) (x : Z) (hl : Lit (w x) r γ) : Lit (fibre w) r γ :=
  lit_mono hl (le_fibre w x) (fun v i => ((w x).hs v i).trans (le_fibre w x v))

theorem fibre_local {v : Emb qbar} {D : ℝ} (hd : ∀ x, (w x).s v ≤ D) :
    (fibre w).s v ≤ Fintype.card Z * D + 1 := by
  change (∑ x, (w x).s v) + v.arch 1 ≤ _
  refine add_le_add ?_ (v.arch_le zero_le_one)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => hd x)

theorem fibre_mean {H : ℝ} {R : ℕ} (hH : 1 ≤ H)
    (h : ∀ x, Emb.mean qbar (w x).s.val ≤ R * H) :
    Emb.mean qbar (fibre w).s.val ≤ ((Fintype.card Z : ℝ) * R + 1) * H := by
  change Emb.mean qbar (fun v => (∑ x, (w x).s v) + v.arch 1) ≤ _
  rw [Emb.mean_add, Emb.mean_arch, Emb.mean_sum Finset.univ (fun x => (w x).s.val),
    add_mul, one_mul, mul_assoc]
  refine add_le_add ?_ hH
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)

end Ink
end MovingGates

namespace TraceCharts.OverSpread

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {C : D.OnCover s z σ}
  (X : OverSpread S W C) {d : ℕ} (u : Fin (d + 1) → J)

/-- A single price for all lifts and all markings at a given
embedding and frame torsor. Even the mesh order is fixed before
the lift. The constants use only the cardinality of the fixed
fibre, independent of the number of markings or paths. -/
theorem charged_scalar_fibre [CharZero k] (hu : Function.Surjective u) (hc : S.c ∈ S.C.holes)
    (a : ℝ) (jets depth : ℕ) :
    ∃ (R : ℕ) (D : ℝ), 0 ≤ D ∧
    ∀ (χ : k →+* qbar) {A : Type} [Group A] [Fintype A]
      (T : Torsor S.C.B A) (hT : Reduces 2 T S.F₀),
      let e : ℕ+ := ⟨Nat.card A, Nat.card_pos⟩
      ∃ w : Ink W.Var,
        (∀ x : Sol C.P.zeroPoint (C.P.Cover B.ring),
          let M := X.levelAt χ x hc T hT
          ∀ {l : ℕ} {Y : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
            (γ : (X.route j shear).Markings M W), Lit w (X.route j shear) γ) ∧
        (∀ v j, w.h v j = w.s v) ∧
        (∀ τ : qbar →+* ℂ, w.s (Emb.ofCompleted none τ) ≤ D) ∧
        (∀ p : Nat.Primes, p.val ≠ 2 → ∀ o : Emb qbar, o.base = some p → w.s o ≤ D) ∧
        ∀ H : ℝ, 1 ≤ H → log (Nat.card A) ≤ a * H →
        ∀ j ≤ jets, ∀ m ≤ depth, (w.cuspPool e j).Charged m H R := by
  let Z := Sol C.P.zeroPoint (C.P.Cover B.ring)
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  have := Sol.finite (A := B.ring) B.chart.centre.toRingHom
  have : Finite Z := Finite.of_equiv _ (C.P.fibreEquiv B.ring).symm
  let := Fintype.ofFinite Z
  by_cases h : Nonempty (k →+* qbar)
  case neg => exact ⟨0, 0, le_rfl, fun χ => (h ⟨χ⟩).elim⟩
  obtain ⟨φ⟩ := h
  have := Algebra.IsAlgebraic.of_injective φ.toRatAlgHom φ.injective
  obtain ⟨κ, F, D, hκ, hD, price⟩ := X.lit_arc_all u hu hc
  obtain ⟨R, charge⟩ := X.charge_level u hc F hκ a jets depth
  let R' := max (2 * (2 ^ depth * (10 * (jets + 1)))) (Fintype.card Z * R + 1)
  refine ⟨R', Fintype.card Z * D + 1, by positivity, ?_⟩
  intro χ A _ _ T hT e
  choose w hw using fun x : Z => price χ x T hT
  refine ⟨Ink.fibre w, ?_, fun _ _ => rfl,
    fun τ => Ink.fibre_local w (fun x => (hw x).2.2.1 τ),
    fun p hp v hv => Ink.fibre_local w (fun x => (hw x).2.2.2 p hp v hv), ?_⟩
  · intro x M l Y j shear γ
    exact Ink.lit_fibre w x ((hw x).2.1 j shear γ)
  · intro H hH ha j hj m hm
    refine ⟨?_, hH, ?_⟩
    · change 2 * (2 ^ m * (10 * (j + 1))) ≤ R'
      refine le_trans ?_ (le_max_left _ _)
      gcongr
    · have hr : (Fintype.card Z : ℝ) * R + 1 ≤ R' := by
        exact_mod_cast (le_max_right _ _ : Fintype.card Z * R + 1 ≤ R')
      exact (Ink.fibre_mean w (R := R) hH
        (fun x => (charge χ x T hT (w x) (hw x).1 H hH ha j hj m hm).low)).trans
          (mul_le_mul_of_nonneg_right hr (zero_le_one.trans hH))

end TraceCharts.OverSpread
end SectionConjecture.LogBound
