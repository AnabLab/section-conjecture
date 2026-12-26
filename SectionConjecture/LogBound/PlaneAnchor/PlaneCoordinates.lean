import SectionConjecture.LogBound.PlaneAnchor.AffineInverse
import SectionConjecture.LogBound.PlaneAnchor.ExteriorSeamsAt

/-!
# Choosing a plane coordinate at a point of the exterior

At a regular interior point use a projection complementary to a nonzero
partial. At a boundary point prescribe the projection using the phase
on the relevant branch.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Filter Topology Set

variable {B X I T ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace X]

/-- Recover the ambient coordinates from the vertical coordinate and the equation. -/
def Vertical (F G : B × ℂ × ℂ → ℂ) (z : B × ℂ × ℂ) : Prop :=
  AnalyticAt ℂ G z ∧
  let L := fun t => (G t, F t)
  ∃ q : B × ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ q (z.1, L z) ∧
    (∀ᶠ u in 𝓝 z, q (u.1, L u) = u.2) ∧
    ∀ᶠ v in 𝓝 (z.1, L z), L (v.1, q v) = v.2

/-- A collection of affine plane equations for the same total curve. -/
structure PlaneCover (π : X → B) (ι : Type) where
  equation : ι → B × ℂ × ℂ → ℂ
  chart : ∀ i, OpenPartialHomeomorph X {z // equation i z = 0}
  base : ∀ i x, x ∈ (chart i).source → (chart i x).val.1 = π x
  overlap : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    ∃ T : B × ℂ × ℂ → B × ℂ × ℂ, AnalyticAt ℂ T (chart i x).val ∧
      ∀ᶠ y in 𝓝 x, (chart j y).val = T (chart i y).val

variable {π : X → B} {D : Set X} {L : I → B → T → X} {x : X}

/-- Membership and all seam labels can be read in a single coordinate
throughout a neighbourhood. -/
def Reads (π : X → B) (D : Set X) (L : I → B → T → X) (U : Set X) (v : X → ℂ) : Prop :=
  (U ⊆ D ∧ ∀ y ∈ U, ∀ i z, y ≠ L i (π y) z) ∨
  ∃ (i : I) (s : T → ℂ), (∀ y ∈ U, y ∈ D ↔ 1 ≤ ‖v y‖) ∧
    ∀ y ∈ U, ∀ k z, y = L k (π y) z ↔ k = i ∧ v y = s z

omit [NormedSpace ℂ B] in
/-- All restrictions retaining the selected coordinate respect the labels. -/
theorem Reads.chart {U : Set X} {v : X → ℂ} (h : Reads π D L U v)
    {e : OpenPartialHomeomorph X (B × ℂ)} (hs : e.source ⊆ U)
    (he : ∀ y ∈ e.source, (e y).2 = v y) : SeamChart π D L e := by
  rcases h with ⟨inside, miss⟩ | ⟨i, s, outside, seam⟩
  · exact Or.inl ⟨hs.trans inside, fun y hy => miss y (hs hy)⟩
  refine Or.inr ⟨i, s, fun y hy => ?_, fun y hy k z => ?_⟩
  · rw [he _ hy]; exact outside y (hs hy)
  · rw [he _ hy]; exact seam y (hs hy) k z

namespace PlaneCover

variable (P : PlaneCover π ι)

/-- Regularity in any of the affine charts of the cover. -/
def Regular (x : X) : Prop :=
  ∃ i, x ∈ (P.chart i).source ∧
    let z := (P.chart i x).val
    AnalyticAt ℂ (P.equation i) z ∧ fderiv ℂ (fun w => P.equation i (z.1, w)) z.2 ≠ 0

/-- A local choice of chart and vertical projection. -/
def Adapted (D : Set X) (L : I → B → T → X) (x : X) : Prop :=
  ∃ i, x ∈ (P.chart i).source ∧ ∃ U ∈ 𝓝 x, ∃ G,
    Vertical (P.equation i) G (P.chart i x).val ∧
    Reads π D L U (fun y => G (P.chart i y).val)

/-- At an interior point there is no angular condition. -/
theorem interior [FiniteDimensional ℂ B] (h : P.Regular x)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ D ∧ ∀ i z, y ≠ L i (π y) z) :
    P.Adapted D L x := by
  obtain ⟨i, hx, hf, hn⟩ := h
  obtain ⟨G, -, hg, hi⟩ := Node.affine_inverse hf (Node.partial_ne_of_fibre hf.differentiableAt hn)
  exact ⟨i, hx, _, hm, G, ⟨hg, hi⟩, .inl ⟨fun _ hy => hy.1, fun _ hy => hy.2⟩⟩

end PlaneCover
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
