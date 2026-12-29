import SectionConjecture.LogBound.PlaneAnchor.RadialWindow
import SectionConjecture.LogBound.PlaneAnchor.PinchedFibre

/-!
# The exterior product and the radial cylinders on one segment

For trperiod, Lemma `lem:gen`, pass to the projective pencil after
gluing. The radial paths use the very cylinders whose placed loops
measure the action of the positive turn.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Smoothing.Necks Filter Topology
open scoped unitInterval

variable {S G E X O : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    (P : H.Product π j V O)

/-- The imaginary part comes only from the regular logarithm of the unit.
This permits an arbitrary choice of its additive multiple of a turn. -/
theorem positive_log {z : I → ℂ} {w : ℝ} (hw : 0 < w)
    (hz : ∀ t, 0 < t → z t = (Real.log ((t : ℝ) * w) : ℂ) / spin)
    {l : I → ℂ} (hl : ContinuousAt l 0) :
    Tendsto (fun t => (spin * z t + l t).re) (𝓝[>] (0 : I)) atBot ∧
      Tendsto (fun t => (spin * z t + l t).im) (𝓝[>] (0 : I)) (𝓝 (l 0).im) := by
  have lim : Tendsto (fun t : I => (t : ℝ) * w) (𝓝[>] (0 : I)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have lim' : Tendsto (fun t : I => (t : ℝ) * w) (𝓝[>] (0 : I)) (𝓝 (((0 : I) : ℝ) * w)) :=
        (show Continuous (fun t : I => (t : ℝ) * w) from
          continuous_subtype_val.mul continuous_const).continuousWithinAt.tendsto
      simpa only [Set.Icc.coe_zero, zero_mul] using lim'
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (show 0 < (t : ℝ) from ht) hw
  have turn : spin ≠ 0 := by simp [spin, Real.pi_ne_zero, Complex.I_ne_zero]
  have eq (t : I) (ht : 0 < t) : spin * z t = (Real.log ((t : ℝ) * w) : ℂ) := by
    rw [hz t ht, mul_div_cancel₀ _ turn]
  have q := hl.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  constructor
  · apply ((Real.tendsto_log_nhdsGT_zero.comp lim).atBot_add
      (Complex.continuous_re.continuousAt.tendsto.comp q)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, eq t ht, Complex.add_re, Complex.ofReal_re]
  · apply (Complex.continuous_im.continuousAt.tendsto.comp q).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, eq t ht, Complex.add_im, Complex.ofReal_im, zero_add]

variable [TopologicalSpace E] [DiscreteTopology E]
    {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
    {i₀ : C(Z, X)} {i : C(Y, X)}

/-- Keep the initial collapse and the identity at the smooth endpoint.
The equality on the intersections holds for the entire segment. -/
theorem radial_product (base : ∀ z, π (j z) = z.val.1) (y : C(I, ↥V))
    (L : E → I → ℂ) (hc : ∀ e, ContinuousOn (L e) (Set.Ioi (0 : I)))
    (hn : ∀ e t, 0 < t → (L e t).re < 0)
    (hr : ∀ e, Tendsto (fun t => (L e t).re) (𝓝[>] (0 : I)) atBot)
    (hi : ∀ e, ∃ a : ℝ, Tendsto (fun t => (L e t).im) (𝓝[>] (0 : I)) (𝓝 a))
    (m : ∀ e, (A e).Cylinder F (y 0).val (u e) (v e) (cone (u e) (v e)))
    (n : ∀ e t, 0 < t → (A e).Cylinder F (y t).val (u e) (v e) (neck (u e) (v e) (L e t)))
    (D₀ : P.Slice (y 0) i₀) (D : P.Slice (y 1) i) {node : C(E, Z)} {a : I}
    (h : CollarInputs D₀.old D.old (assemble fun e => (m e).place D₀.affine)
      (assemble fun e => (n e 1 zero_lt_one).place D.affine) node a)
    (d : Pinch D₀.old D.old (assemble fun e => (m e).place D₀.affine)
      (assemble fun e => (n e 1 zero_lt_one).place D.affine) node a) :
    let smooth := assemble fun e => (n e 1 zero_lt_one).place D.affine
    ∃ g : C(I × E × I × Circle, X), (∀ t q, π (g (t, q)) = (y t).val) ∧
      (∀ q, g (0, q) = i₀ (d.f (smooth q))) ∧ (∀ q, g (1, q) = i (smooth q)) ∧
      ∀ o q, D.old o = smooth q → ∀ t, P.map (y t, o) = g (t, q) := by
  intro smooth
  choose f proj start last rim using fun e =>
    P.radial_window base y e (L e) (hc e) (hn e) (hr e) (hi e) (m e) (n e)
  let all : C(E, C(I × I × Circle, X)) := ⟨f, continuous_of_discreteTopology⟩
  let g : C(I × E × I × Circle, X) :=
    all.uncurry.comp ⟨fun q => (q.2.1, q.1, q.2.2),
      continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)⟩
  refine ⟨g, fun t q => proj _ _ _, ?_, ?_, ?_⟩
  · rintro ⟨e, q⟩
    dsimp only [smooth]
    rw [d.inside]
    exact (start e q).trans (D₀.inc _).symm
  · rintro ⟨e, q⟩
    exact (last e q).trans (D.inc _).symm
  · rintro o ⟨e, v', z⟩ ho t
    have hv : v' = 0 ∨ v' = 1 := (h.edge (e, v', z)).mp ⟨o, ho⟩
    obtain ⟨first, stop⟩ := D.ends (n e 1 zero_lt_one) z
    rcases hv with rfl | rfl
    · rw [D.old_inj (ho.trans first.symm)]
      exact (rim e t z).1.symm
    · rw [D.old_inj (ho.trans stop.symm)]
      exact (rim e t z).2.symm

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
