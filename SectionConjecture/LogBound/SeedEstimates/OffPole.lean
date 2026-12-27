import SectionConjecture.LogBound.SeedEstimates.WireProjection
import SectionConjecture.LogBound.LocalSplitting.TwoCentres

/-!
# Starting at the horizontal centre off the cusp pole

Trmark 386–425. Keep the nonzero cusp root of the final argument
and put the other parameters at zero. The substituted frame still
converges. All horizontal functions specialize to their centre values,
so the normalized increments of horizontal units vanish at this start.
No Laurent expansion is evaluated at its possible pole.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith
open MovingGates LocalSplitting
open scoped Grid Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {p : Wire b ℓ σ} {v : Emb qbar} {w : p.A → completedAt v.base}

/-- Keep exactly the cusp argument, on the same root cover. -/
def cuspStart (p : Wire b ℓ σ) {K : Type} [Zero K] (w : p.A → K) : p.A → K :=
  Pi.single (p.s.ι none) (w (p.s.ι none))

theorem off_pole (hw : ∀ j, ‖w j‖ < rad p.e (p.v.h v) j) (ne : w (p.s.ι none) ≠ 0) :
    p.InsidePair v (p.cuspStart w) w := by
  refine ⟨fun j => ?_, by simpa [cuspStart] using ne, hw, ne⟩
  by_cases e : j = p.s.ι none
  · subst j
    simpa [cuspStart] using hw (p.s.ι none)
  · rw [cuspStart, Pi.single_eq_of_ne e, norm_zero]
    exact Real.exp_pos _

/-- A horizontal centre allows nonzero arguments on several unused
axes. To use one common start on different wires, check these two
conditions on each substitution. -/
structure HorizontalCentre (p : Wire b ℓ σ) {K : Type} [Zero K] (z : p.A → K) : Prop where
  new_zero : ∀ j ∈ p.s.new, z j = 0
  kept_zero : ∀ j ∉ p.s.moved, j ≠ none → z (p.s.ι j) = 0

theorem cuspStart_horizontal (p : Wire b ℓ σ) {K : Type} [Zero K] (w : p.A → K) :
    p.HorizontalCentre (p.cuspStart w) := by
  constructor
  · intro j hj
    exact Pi.single_eq_of_ne (fun e : j = p.s.ι none => p.s.new_ι none p.fits.kept (e ▸ hj)) _
  · intro j hj ne
    exact Pi.single_eq_of_ne (fun e => ne (p.s.ι_inj j none hj p.fits.kept e)) _

variable {z : p.A → completedAt v.base}

/-- At the horizontal centre, a regular series independent of the root
reduces to its constant coefficient. -/
theorem HorizontalCentre.eval_horizontal (h : p.HorizontalCentre z) (F : Puiseux p.U.Var qbar)
    (away : ∀ i ∈ F.support, 0 ≤ i ∧ i none = 0) :
    Absolute v.cHom z (p.s.run F) ∧ eval v.cHom z (p.s.run F) = v.cHom (F.coeff 0) := by
  have zero : ∀ i ≠ 0, term v.cHom z (p.s.run F) i = 0 := by
    intro i hi
    by_cases hc : i ∈ (p.s.run F).support
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (HahnSeries.SummableFamily.support_hsum_subset hc)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      change i j ≠ 0 at hj
      have hz : z j = 0 := by
        by_contra hn
        apply hj
        obtain ⟨hk', -, c, hc', rfl⟩ := p.s.support_term hk
        have hnew : j ∉ p.s.new := fun a => hn (h.new_zero j a)
        rw [Pi.add_apply, (p.s.heavy_prodU k c hc').2.1 j hnew, add_zero, p.s.rename_apply]
        apply Finset.sum_eq_zero
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_compl] at hl
        by_cases e : l = none
        · subst l
          exact (away k hk').2
        · exact False.elim (hn (hl.2 ▸ h.kept_zero l hl.1 e))
      rw [term, mon, Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [hz, zero_zpow _ hj]), mul_zero]
    · rw [HahnSeries.mem_support, not_not] at hc
      rw [term, hc, map_zero, zero_mul]
  refine ⟨⟨fun i hi j _ => run_support_nonneg p.s (fun k hk => (away k hk).1) i hi j, ?_⟩, ?_⟩
  · apply summable_of_ne_finset_zero (s := {0})
    intro i hi
    rw [zero i (by simpa using hi), norm_zero]
  · rw [eval, tsum_eq_single 0 zero]
    simp [term, coeff_run_zero]

/-- The restriction to the horizontal ring at this parameter is
the original chart centre, before applying an outer embedding. -/
theorem HorizontalCentre.eval_base (h : p.HorizontalCentre z) (a : p.S.A) :
    eval v.cHom z (p.s.run (p.U.baseSeries p.M.q a)) = v.cHom (p.M.q a) := by
  rw [(h.eval_horizontal _ (baseSeries_support p.U p.M.q a)).2,
    baseSeries_coeff_zero]

/-- Supply the zero evaluation required by `principal_on_path`
from its series identity for a horizontal unit and its prescribed
initial root. The increment itself need not come with support data. -/
theorem HorizontalCentre.zero_increment (start : p.HorizontalCentre z)
    (h : p.InsidePair v z w)
    (i : Fin (p.r.n + 1)) (a : p.S.Aˣ) (N : ℕ) (P : qbar) (root : P ^ N = p.M.q a)
    (g : Puiseux p.A qbar) (hg : Absolute v.cHom z g)
    (series : (h.vertex i (algebraMap p.S.A p.S.C.B a)).val =
      HahnSeries.C (P ^ N) * (1 + g)) :
    eval v.cHom z g = 0 := by
  have e := congrArg (eval v.cHom z) series
  rw [h.vertex_base, start.eval_base, root, eval_mul (absolute_C _) (absolute_one.add hg),
    eval_C, eval_add absolute_one hg, eval_one] at e
  have ne := ((a.isUnit.map p.M.q).map v.cHom).ne_zero
  have h₁ := mul_left_cancel₀ ne (e.symm.trans (mul_one _).symm)
  exact add_left_cancel (h₁.trans (add_zero _).symm)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
