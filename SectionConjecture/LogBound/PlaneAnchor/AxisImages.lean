import SectionConjecture.LogBound.PlaneAnchor.CentralExterior
import SectionConjecture.LogBound.PlaneAnchor.StrictAxes

/-!
# Points deleted from the central slice

For trperiod, Lemma `lem:gen`, C2.12–16. In the complete central
fibre check membership in the union of the two branch disks by their
projective coordinates. The common node may be on both axes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Slice

open AlgebraicGeometry PlaneEquation Set Metric
open OAI.NumberTheory.Transcendence

variable {S G E O Y : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace O] [TopologicalSpace Y]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r u : ℝ}
    {H : Cuts F A U K r (fun _ => u) (fun _ => u)}
    {p : S} {g : G} {h : (p, g, (0 : ℂ)) ∈ V}
    {d : ℕ} {f : S × G × ℂ → Terms d → ℂ}
    {D : Completion F U f} {i : C(Y, total U f)}
    {P : H.Product (fun t : total U f => t.val.1) D.j V O}
    (B : P.Slice ⟨(p, g, 0), h⟩ i) {k : Y → (PSpace (Fin 3)).pt ℂ}

local notation "t₀" => (p, g, (0 : ℂ))

/-- Test both axes against the same projective embedding before
lifting the two component exteriors separately. -/
theorem axis_images (image : ∀ y, (i y).val = (t₀, k y)) (inj : Function.Injective k)
    (hu : 0 < u) {Z : Set Y}
    (lo : ∀ e, ∀ t ∈ ball (0 : ℂ) u,
      ∃ y ∈ Z, PSpace.Rep (k y) (triple false ((A e).xy (t₀, t, 0))))
    (hi : ∀ e, ∀ t ∈ ball (0 : ℂ) u,
      ∃ y ∈ Z, PSpace.Rep (k y) (triple false ((A e).xy (t₀, 0, t)))) :
    ∀ e z, z ∈ (A e).strictPatch F t₀ u u → B.affine z ∈ Z := by
  intro e z hz
  have W := H.windows.window e t₀ (H.sub (P.sub h))
  have small : u ≤ r := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu] using (H.below e).le
  have test (w) (hw : z.val = w) (rep : ∃ y ∈ Z, PSpace.Rep (k y) (triple false w)) :
      B.affine z ∈ Z := by
    obtain ⟨y, hy, rep⟩ := rep
    have a := B.affine_rep image z
    rw [hw] at a
    exact inj (rep.unique a) ▸ hy
  obtain ⟨t, ht, l | l⟩ := (W.strict_axes hu small z).mp hz
  · exact test _ l (lo e t ht)
  · exact test _ l (hi e t ht)

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Slice
