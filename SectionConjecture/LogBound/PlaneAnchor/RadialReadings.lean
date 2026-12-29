import SectionConjecture.LogBound.PlaneAnchor.RadialProduct
import SectionConjecture.LogBound.PlaneAnchor.ReadingCylinder

/-!
# The ray of a logarithmic reading

For the positive ray in C2.16 of trperiod, Lemma `lem:gen`, place the
whole family of necks with the same logarithm used for the loop integrals.
The initial fibre of the motion is the pinch, including its exterior.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Smoothing.Necks Filter Topology
open scoped unitInterval

variable {S G E X O J Z Y : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace E] [DiscreteTopology E]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v c : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {p : S} {g : G} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {R : ∀ e, Reading (A e) p g B (u e) (v e) (c e)}
    {i₀ : C(Z, X)} {i : C(Y, X)} (P : H.Product π j V O)

/-- The two restrictions of the motion agree on the seam for all times.
Their ends use the very same pinch as the pinched cylinder basis. -/
theorem radial_readings (base : ∀ z, π (j z) = z.val.1) (y : C(I, ↥V))
    (hy : (y 0).val = (p, g, 0))
    {z : I → ℂ} {w : ℝ} (hw : 0 < w)
    (hz : ∀ t, 0 < t → z t = (Real.log ((t : ℝ) * w) : ℂ) / spin)
    (cont : ContinuousOn z (Set.Ioi 0))
    (reg : ∀ e, ContinuousOn (fun t => (R e).log (y t).val) (Set.Ioi 0))
    (m : ∀ e, (A e).Cylinder F (y 0).val (u e) (v e) (cone (u e) (v e)))
    (n : ∀ e t, 0 < t → (R e).Realization F (y t).val (z t))
    (D₀ : P.Slice (y 0) i₀) (D : P.Slice (y 1) i) {node : C(E, Z)} {a : I}
    (h : CollarInputs D₀.old D.old (assemble fun e => (m e).place D₀.affine)
      (assemble fun e => (n e 1 zero_lt_one).cylinder.place D.affine) node a)
    (d : Pinch D₀.old D.old (assemble fun e => (m e).place D₀.affine)
      (assemble fun e => (n e 1 zero_lt_one).cylinder.place D.affine) node a) :
    let smooth := assemble fun e => (n e 1 zero_lt_one).cylinder.place D.affine
    ∃ (f : C(I × O, X)) (l : C(I × E × I × Circle, X)),
      (∀ o q, D.old o = smooth q → ∀ t, f (t, o) = l (t, q)) ∧
      (∀ o, f (0, o) = i₀ (d.f (D.old o))) ∧ (∀ o, f (1, o) = i (D.old o)) ∧
      (∀ q, l (0, q) = i₀ (d.f (smooth q))) ∧ (∀ q, l (1, q) = i (smooth q)) ∧
      (∀ t o, π (f (t, o)) = (y t).val) ∧ (∀ t q, π (l (t, q)) = (y t).val) := by
  intro smooth
  let L (e : E) (t : I) := spin * z t + (R e).log (y t).val
  have lim (e : E) :
      Tendsto (fun t => (L e t).re) (𝓝[>] (0 : I)) atBot ∧
      Tendsto (fun t => (L e t).im) (𝓝[>] (0 : I)) (𝓝 ((R e).log (y 0).val).im) := by
    apply positive_log hw hz
    have ht : ContinuousAt (R e).log (y 0).val := by
      rw [hy]
      exact (R e).regular.continuousAt
    exact ht.comp (f := fun t => (y t).val) (x := 0)
      (continuous_subtype_val.comp y.continuous).continuousAt
  obtain ⟨l, bl, left, right, seam⟩ := P.radial_product base y L
    (fun e => (continuousOn_const.mul cont).add (reg e))
    (fun e t ht => (n e t ht).negative) (fun e => (lim e).1) (fun e => ⟨_, (lim e).2⟩)
    m (fun e t ht => (n e t ht).cylinder) D₀ D h d
  refine ⟨P.map.comp (y.prodMap (ContinuousMap.id O)), l, seam, fun o => ?_,
    fun o => (D.eq o).symm, left, right, fun t o => P.base _ _, bl⟩
  rw [d.outside]
  exact (D₀.eq o).symm

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
