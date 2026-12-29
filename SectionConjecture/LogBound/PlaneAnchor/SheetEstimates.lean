import SectionConjecture.LogBound.PlaneAnchor.RadialProduct
import SectionConjecture.LogBound.PlaneAnchor.SheetMotion

/-!
# The same logarithms for the ray and its terminal collars

For C2.5 and C2.16 of trperiod, Lemma `lem:gen`. Use the actual positive
sheet all the way to the terminal point. The regular part of each
logarithm extends to the central parameter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Sheets

open Smoothing.Necks AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped unitInterval

variable {S G E X J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {V : Set (S × G × ℂ)}
    {π : X → S × G × ℂ} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {R : ∀ e, Reading (A e) p g B (u e) (v e) (c e)}
    {D : Hall} {M : SchFT D.A} {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt}


/-- The base path on the closed segment and its lifts to the open
segment give the four logarithm comparisons of `radial_product`. -/
theorem radial_estimates (Z : Sheets F R π V M loc)
    (a : C(I, ↥V)) (ha : (a 0).val = (p, g, 0))
    (y : C(↥(Set.Ioi (0 : I)), ↥W)) (hy : ∀ t : ↥(Set.Ioi (0 : I)), (a t.val).val = (y t).val.1)
    {w : ℝ} (hw : 0 < w) (z : I → ℂ)
    (hz : ∀ t : ↥(Set.Ioi (0 : I)), z t.val = (y t).val.2)
    (log : ∀ t, 0 < t → z t = (Real.log ((t : ℝ) * w) : ℂ) / spin) :
    let L := fun i t => spin * z t + (R i).log (a t).val
    (∀ i, ContinuousOn (L i) (Set.Ioi (0 : I))) ∧
    (∀ i t, 0 < t → (L i t).re < 0) ∧
    (∀ i, Tendsto (fun t => (L i t).re) (𝓝[>] (0 : I)) atBot) ∧
      ∀ i, ∃ b : ℝ, Tendsto (fun t => (L i t).im) (𝓝[>] (0 : I)) (𝓝 b) := by
  intro L
  have onRay (i) (t : ↥(Set.Ioi (0 : I))) : L i t.val =
      spin * (y t).val.2 + (R i).log (y t).val.1 := by
    simp only [L, hz t, hy t]
  have lim (i) : Tendsto (fun t => (L i t).re) (𝓝[>] (0 : I)) atBot ∧
      Tendsto (fun t => (L i t).im) (𝓝[>] (0 : I)) (𝓝 ((R i).log (a 0).val).im) := by
    apply positive_log (l := fun t => (R i).log (a t).val) hw log
    have h : ContinuousAt (R i).log (a 0).val := by
      rw [ha]
      exact (R i).regular.continuousAt
    exact h.comp (f := fun t => (a t).val) (x := 0)
      (continuous_subtype_val.comp a.continuous).continuousAt
  refine ⟨fun i => ?_, fun i t ht => ?_, fun i => (lim i).1, fun i => ⟨_, (lim i).2⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : ↥(Set.Ioi (0 : I)) => L i t.val)
    simp_rw [onRay]
    exact (continuous_const.mul (continuous_subtype_val.comp y.continuous).snd).add
      ((Z.regular i).comp y.continuous)
  · rw [show L i t = _ from onRay i ⟨t, ht⟩]
    exact (Z.valid (y ⟨t, ht⟩) i).some.negative

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Sheets
