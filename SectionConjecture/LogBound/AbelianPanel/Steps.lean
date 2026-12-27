import SectionConjecture.LogBound.AbelianPanel.Bounds
import SectionConjecture.LogBound.AbelianPanel.Hom
import SectionConjecture.LogBound.AbelianPanel.Strict

/-!
# Weights and Hodge filtration of the abelian panel

The only nontrivial weight step is the boundary line. In Hodge degree one,
projection identifies the relative filtration with the absolute filtration.
This description holds in every adapted frame, without a choice of lifts
of the holomorphic forms.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module Matrix Groups

namespace SectionConjecture.LogBound.AbelianPanel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Filtration on the extension, in terms of the Hodge structure on the quotient. -/
structure Steps (M : MHS (Unit ⊕ ι)) (N : MHS ι) : Prop where
  weight (w : ℤ) (x : Unit ⊕ ι → ℂ) :
    x ∈ M.W w ↔ (w < 0 → x (.inl ()) = 0) ∧ (w < 1 → ∀ j, x (.inr j) = 0)
  full (p : ℤ) : p ≤ 0 → M.F p = ⊤
  empty (p : ℤ) : 1 < p → M.F p = ⊥
  one : Set.BijOn (tailMap ι) (M.F 1) (N.F 1)

private lemma steps_of {L : MHS Unit} {M : MHS (Unit ⊕ ι)} {N : MHS ι}
    (l : L.IsHom M ((inclusion ℚ ι).map (algebraMap ℚ ℂ)))
    (r : M.IsHom N ((projection ℚ ι).map (algebraMap ℚ ℂ)))
    (hl : (∀ w, w < 0 → L.W w = ⊥) ∧ (∀ w, 0 ≤ w → L.W w = ⊤) ∧
      (∀ p, p ≤ 0 → L.F p = ⊤) ∧ (∀ p, 0 < p → L.F p = ⊥))
    (hr : (∀ w, w < 1 → N.W w = ⊥) ∧ (∀ w, 1 ≤ w → N.W w = ⊤) ∧
      (∀ p, p ≤ 0 → N.F p = ⊤) ∧ (∀ p, 1 < p → N.F p = ⊥)) : Steps M N := by
  have rng : LinearMap.range (tailMap ι) = ⊤ := LinearMap.range_eq_top.mpr tailMap_surjective
  have lF (p) : LinearMap.range (line ι) ⊓ M.F p = (L.F p).map (line ι) := (l.strictF p).symm
  have rF (p) : (M.F p).map (tailMap ι) = N.F p := by
    exact (r.strictF p).trans (inf_eq_right.mpr (le_top.trans rng.ge))
  constructor
  · intro w
    have lW : LinearMap.range (line ι) ⊓ M.W w = (L.W w).map (line ι) := (l.strictW w).symm
    have rW : (M.W w).map (tailMap ι) = N.W w := by
      exact (r.strictW w).trans (inf_eq_right.mpr (le_top.trans rng.ge))
    apply weight_step
    · intro h
      rw [lW, hl.1 _ h, Submodule.map_bot]
    · intro h
      rw [lW, hl.2.1 _ h, Submodule.map_top]
    · exact fun h => rW.trans (hr.1 _ h)
    · exact fun h => rW.trans (hr.2.1 _ h)
  · intro p hp
    refine step_top ?_ ((rF p).trans (hr.2.2.1 _ hp))
    rw [lF, hl.2.2.1 _ hp, Submodule.map_top]
  · intro p hp
    refine step_bot ?_ ((rF p).trans (hr.2.2.2 _ hp))
    rw [lF, hl.2.2.2 _ (by omega), Submodule.map_bot]
  · refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun y hy => ?_⟩
    · exact (rF 1).le ⟨x, hx, rfl⟩
    · have h : LinearMap.ker (tailMap ι) ⊓ M.F 1 = ⊥ := by
        rw [← line_range, lF, hl.2.2.2 _ (by decide), Submodule.map_bot]
      have he : x - y ∈ LinearMap.ker (tailMap ι) ⊓ M.F 1 :=
        ⟨LinearMap.mem_ker.mpr (by rw [map_sub, e, sub_self]), (M.F 1).sub_mem hx hy⟩
      rw [h, Submodule.mem_bot] at he
      exact sub_eq_zero.mp he
    · exact (rF 1).ge hy

namespace Framed

variable {H : Hall} {G : AGp (Sp H.E)}
    {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)} (F : Framed Y a d)

/-- The filtration has the expected shape at every mark, with the quotient
computed over the ground field. -/
theorem steps (h : G.AbVar) {N : MHS ι} (hn : FitsMHS (base H) a N) (v : H.Mark) :
    Steps (F.P.fiber v) N := by
  have := CohomologyFiberLaws.holds
  have := h.smooth
  have := h.projective
  obtain ⟨Ω, ho⟩ := ground_period h a d
  obtain ⟨L, hl, -⟩ := CohomologyFiberLaws.mhs (pointBetti (H.seat (H.loc v)))
  exact steps_of (F.line_hom v hl) (F.quotient_hom v (absolute_mhs hn v) ho)
    (single_bounds (s := H.eval v) hl) (single_bounds (s := algebraMap H.E ℂ) hn)

/-- The same ground Hodge structure works simultaneously at all markings. -/
theorem exists_steps (h : G.AbVar) :
    ∃ N : MHS ι, FitsMHS (base H) a N ∧ ∀ v, Steps (F.P.fiber v) N := by
  have := CohomologyFiberLaws.holds
  obtain ⟨N, hn, -⟩ := CohomologyFiberLaws.mhs a
  exact ⟨N, hn, F.steps h hn⟩

end Framed

end SectionConjecture.LogBound.AbelianPanel
