import SectionConjecture.LogBound.MovingGates.Lit
import SectionConjecture.LogBound.MovingGates.PoweredArc
import SectionConjecture.LogBound.MovingGates.Substituted

/-!
# Paying for a displacement at the original coordinates

§23.4, trchoice 46–60 and Proof-Displacement §§2–4. Start with a fixed
positive-degree series for one coordinate increment. Charge the geometric
sum only in the original variables. Substitution of the powered arguments
then supplies the prescribed negative offset with no root-order factor.
-/

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Real

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Slope charged to each substituted argument. The last summand pays
the offset demanded by the moving price. -/
def displacementSlope (I : Type) [Fintype I] (v : Emb qbar) (C r : ℝ) : ℝ :=
  C + infinity v.base + (v.arch (geo (fun _ : I => 1) (fun _ => 1)) + r)

omit [DecidableEq I] in
theorem displacementSlope_nonneg (v : Emb qbar) {C r : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r) :
    0 ≤ displacementSlope I v C r :=
  add_nonneg (add_nonneg hc (infinity_nonneg _))
    (add_nonneg (v.arch_nonneg (geo_nonneg _ (fun _ => one_pos))) hr)

/-- All original coordinates move. Each argument pays for the same slope
before substituting the arguments into the displacement. -/
theorem Subst.bill_displacement (s : Subst I J qbar) (hs : s.moved = Finset.univ)
    {e : J → ℕ+} {h : J → ℝ} (v : Emb qbar) {C r : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r)
    {f : Puiseux I qbar} (hp : ∀ a ∈ f.support, 0 ≤ a) (hz : f.coeff 0 = 0)
    (hf : ∀ a ∈ f.support, v.abv (f.coeff a) ≤ exp (C * ∑ i, (a i : ℝ)))
    (hU : ∀ i, Bill e v.base v.cHom h 0 (-(displacementSlope I v C r)) (s.U i)) :
    Bill e v.base v.cHom h 0 (-r) (s.run f) := by
  let E := fun _ : I => (1 : ℕ+)
  let g := v.arch (geo E (fun _ => 1))
  have hg : 0 ≤ g := v.arch_nonneg (geo_nonneg _ (fun _ => one_pos))
  have hb : Bill E v.base v.cHom (fun _ => C + infinity v.base) 0 (0 + g) f := by
    refine bill_of_coeff f v 0 hc le_rfl (fun a ha => by simpa using hp a ha) ?_
    intro a ha
    simpa [Puiseux.depth, E, Finset.mul_sum] using hf a ha
  have hd : ∀ a ∈ f.support, g + r ≤ Puiseux.depth E (fun _ => g + r) a := by
    intro a ha
    have hne : a ≠ 0 := by
      intro he
      subst a
      exact ha hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hn (j) : 0 ≤ (a j : ℝ) := by exact_mod_cast hp a ha j
    have hone : (1 : ℝ) ≤ a i := by
      have hi' : (1 : ℤ) ≤ a i := by
        have := hp a ha i
        change a i ≠ 0 at hi
        change 0 ≤ a i at this
        omega
      exact_mod_cast hi'
    simp [Puiseux.depth, E]
    exact (le_mul_of_one_le_right (by positivity) hone).trans
      (Finset.single_le_sum (fun j _ => mul_nonneg (by positivity) (hn j)) (Finset.mem_univ i))
  have hb' : Bill E v.base v.cHom (fun _ => displacementSlope I v C r) 0 (-r) f := by
    exact (bill_slope hd hb).mono_b (by linarith)
  have H := s.bill_run (m := 0) (fun j hj => False.elim (hj (by simp [hs])))
    (fun _ _ => rfl) (fun j hj => False.elim (hj (by simp [hs])))
    (fun _ _ => rfl) (fun i _ => hU i) hb'
  simpa only [map_zero] using H

/-- Use the same substituted tuple for all the base increments. The bound for the
main slope suffices simultaneously for the individual slots. The coefficient
bound and the identity of each pulled-back increment are explicit inputs. -/
theorem Subst.fits_of_displacements {A : Type} [Fintype A] [DecidableEq A]
    (s : Subst A J qbar) (y : Subst I J qbar) (hy : y.moved = Finset.univ)
    {e : A → ℕ+} {e' : J → ℕ+} {j₀ : A} {w : Ink A} {w' : Ink J}
    (hk : j₀ ∉ s.moved) (he : ∀ j, j ∉ s.moved → e' (s.ι j) = e j)
    (he₁ : ∀ j ∈ s.moved, e j = 1) (hh : ∀ v j, j ∉ s.moved → w'.h v (s.ι j) = w.h v j)
    (hw : ∀ v, w.s v ≤ w'.s v)
    (f : A → Puiseux I qbar) (hU : ∀ j ∈ s.moved, s.U j = y.run (f j))
    (hp : ∀ j ∈ s.moved, ∀ a ∈ (f j).support, 0 ≤ a)
    (hz : ∀ j ∈ s.moved, (f j).coeff 0 = 0)
    {C : Emb qbar → ℝ} (hc : ∀ v, 0 ≤ C v)
    (hf : ∀ v : Emb qbar, ∀ j ∈ s.moved, ∀ a ∈ (f j).support,
      v.abv ((f j).coeff a) ≤ exp (C v * ∑ i, (a i : ℝ)))
    (harg : ∀ v : Emb qbar, ∀ i, Bill e' v.base v.cHom (w'.h v) 0
      (-(displacementSlope I v (C v) (w.s v))) (y.U i)) :
    s.Fits e e' j₀ w w' := by
  refine ⟨hk, he, he₁, hh, hw, fun v j hj => ?_⟩
  rw [hU j hj]
  exact (y.bill_displacement hy v (hc v) (w.s.nonneg v) (hp j hj) (hz j hj) (hf v j hj)
    (harg v)).mono_b (neg_le_neg (w.hs v j))

end
end SectionConjecture.LogBound.MovingGates
