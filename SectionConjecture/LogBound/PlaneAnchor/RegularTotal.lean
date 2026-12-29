import SectionConjecture.LogBound.PlaneAnchor.TotalAffine
import SectionConjecture.LogBound.PlaneAnchor.NodalForm
import SectionConjecture.LogBound.PlaneAnchor.PlanePartials
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Regularity of the completed exterior

At finite points a vanishing gradient forces the point to be on the
list of deleted nodes. At infinity use the simple intersection in the
second chart. Monicity excludes the remaining projective point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial Set Topology Smoothing.Exterior Node
open PSpace (Rep InChart normVec)
open OAI.NumberTheory.Transcendence

variable {d : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

private theorem analytic_chart (i : Bool) {c : B → Terms d → ℂ} {p : B}
    (h : ∀ m, AnalyticAt ℂ (fun b => c b m) p) (z : ℂ × ℂ) :
    AnalyticAt ℂ (fun t : B × ℂ × ℂ => eval (triple i t.2) (form (c t.1))) (p, z) := by
  simp only [form, map_sum, eval_monomial]
  refine Finset.analyticAt_fun_sum _ fun m _ => ?_
  have H : AnalyticAt ℂ (fun t : B × ℂ × ℂ => c t.1 m) (p, z) :=
    (h m).comp_of_eq analyticAt_fst rfl
  refine H.mul ?_
  let f (s : B × ℂ × ℂ) := triple i s.2
  have ha (j : Fin 3) : AnalyticAt ℂ (fun s => f s j) (p,z) := by
    cases i <;> fin_cases j <;>
      first | exact analyticAt_const | exact analyticAt_fst.comp analyticAt_snd
            | exact analyticAt_snd.comp analyticAt_snd
  simpa only [aeval_eq_eval, eval_monomial, one_mul] using
    AnalyticAt.aeval_mvPolynomial (f := f) ha (monomial m.val (1 : ℂ))

private theorem zero_slices {f : ℂ × ℂ → ℂ} {z : ℂ × ℂ}
    (h : DifferentiableAt ℂ f z) (hz : fderiv ℂ f z = 0) :
    HasDerivAt (fun t => f (z.1, t)) 0 z.2 ∧ HasDerivAt (fun t => f (t, z.2)) 0 z.1 := by
  have hY : HasDerivAt (fun t => (z.1, t)) (0, 1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hX : HasDerivAt (fun t => (t, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have h₁ : HasDerivAt (fun t => f (z.1, t))
      (fderiv ℂ f z (0, 1)) z.2 :=
    h.hasFDerivAt.comp_hasDerivAt z.2 hY
  have h₂ : HasDerivAt (fun t => f (t, z.2))
      (fderiv ℂ f z (1, 0)) z.1 :=
    h.hasFDerivAt.comp_hasDerivAt z.1 hX
  rw [hz] at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem vanishing (i : Bool) (Q : MvPolynomial (Fin 3) ℂ) (z : ℂ × ℂ)
    (h : DifferentiableAt ℂ (fun v => eval (triple i v) Q) z)
    (hz : fderiv ℂ (fun v => eval (triple i v) Q) z = 0) :
    eval (triple i z) (pderiv 0 Q) = 0 ∧
      eval (triple i z) (pderiv (patchIndex (!i)) Q) = 0 := by
  have ht (k) := PolyImplicit.hasDerivAt_aeval_update Q (triple i z) k
  have hu (t : ℂ) : Function.update (triple i z) 0 t = triple i (z.1, t) := by
    ext k
    cases i <;> fin_cases k <;> simp [triple]
  have hv (t : ℂ) :
      Function.update (triple i z) (patchIndex (!i)) t = triple i (t, z.2) := by
    ext k
    cases i <;> fin_cases k <;> simp [triple, patchIndex]
  have hp : HasDerivAt (fun t => eval (triple i (z.1, t)) Q)
      (eval (triple i z) (pderiv 0 Q)) z.2 := by
    simpa only [hu, aeval_eq_eval, (triple_values i z).2.2] using ht 0
  have hq : HasDerivAt (fun t => eval (triple i (t, z.2)) Q)
      (eval (triple i z) (pderiv (patchIndex (!i)) Q)) z.1 := by
    simpa only [hv, aeval_eq_eval, (triple_values i z).2.1] using ht (patchIndex (!i))
  exact ⟨hp.unique (zero_slices h hz).1, hq.unique (zero_slices h hz).2⟩

namespace Completion

variable {S G E : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {U : Set (S × G × ℂ)}
    {F : Pencil S G} {c : S × G × ℂ → Terms d → ℂ} (D : Completion F U c)
    {x : total U c}

private theorem regular_of_chart (i : Bool) (hx : InChart x.val.2 (patchIndex i))
    (hc : ∀ m, AnalyticAt ℂ (fun b => c b m) x.val.1)
    (nonsing : let v := normVec (patchIndex i) x.val.2
      let Q := form (c x.val.1)
      eval v Q = 0 → eval v (pderiv 0 Q) = 0 →
        eval v (pderiv (patchIndex (!i)) Q) = 0 → False) :
    D.P.Regular x := by
  have hx' : x ∈ (D.P.chart i).source := by rw [D.src]; exact hx
  refine ⟨i, hx', ?_⟩
  dsimp only
  rw [D.read i x hx', show D.P.equation i = _ from funext (D.eq i)]
  let v := normVec (patchIndex i) x.val.2
  let z := (v (patchIndex (!i)), v 0)
  have hv : triple i z = v := by
    have he : v (patchIndex i) = 1 := hx.normVec_self
    funext k
    unfold z
    cases i <;> fin_cases k <;> first | rfl | exact he.symm
  refine ⟨analytic_chart i hc z, fun h => ?_⟩
  have a : AnalyticAt ℂ (fun t => (x.val.1, t)) z := analyticAt_const.prod analyticAt_id
  have diff : DifferentiableAt ℂ (fun t => eval (triple i t) (form (c x.val.1))) z :=
    ((analytic_chart i hc z).comp_of_eq a rfl).differentiableAt
  have e := vanishing i (form (c x.val.1)) z diff h
  rw [hv] at e
  exact nonsing ((mem_total hx.rep).mp x.property).2 e.1 e.2

/-- The projective exterior is regular in one of the two chosen charts. -/
theorem regular {v : E → Fin 3 → ℂ}
    (hc : ∀ m, AnalyticAt ℂ (fun b => c b m) x.val.1)
    (hn : NodalForm (c x.val.1) v)
    (miss : ∀ e, ¬Rep x.val.2 (v e)) : D.P.Regular x := by
  by_cases h₁ : InChart x.val.2 1
  · apply D.regular_of_chart false h₁ hc
    intro f Q he hy hx
    have ef : f = ![f 0, 1, f 2] := by
      funext j
      fin_cases j
      · rfl
      · exact h₁.normVec_self
      · rfl
    rw [ef] at he hy hx
    obtain ⟨e, hv⟩ := hn.off _ _ he hy hx
    exact miss e (hv.symm ▸ ef ▸ h₁.rep)
  have zero {i : Fin 3} (hi : InChart x.val.2 i) :
      normVec i x.val.2 1 = 0 := by
    by_contra h
    exact h₁ ((hi.isUnit_normVec_iff 1).mp (isUnit_iff_ne_zero.mpr h))
  have h₂ : InChart x.val.2 2 := by
    by_contra h₂
    obtain ⟨i, hi⟩ := PSpace.exists_inChart x.val.2
    fin_cases i
    · have hv : normVec 0 x.val.2 = ![1, 0, 0] := by
        funext j
        fin_cases j
        · exact hi.normVec_self
        · exact zero hi
        · by_contra h
          exact h₂ ((hi.isUnit_normVec_iff 2).mp (isUnit_iff_ne_zero.mpr h))
      have h := ((mem_total hi.rep).mp x.property).2
      change eval (normVec 0 x.val.2) _ = 0 at h
      rw [hv, hn.monic] at h
      exact one_ne_zero h
    · exact h₁ hi
    · exact h₂ hi
  apply D.regular_of_chart true h₂ hc
  intro f Q he hy _
  have ef : f = ![f 0, 0, 1] := by
    funext j
    fin_cases j
    · rfl
    · exact zero h₂
    · exact h₂.normVec_self
  rw [ef] at he hy
  exact hn.infinity _ he hy

end Completion

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
