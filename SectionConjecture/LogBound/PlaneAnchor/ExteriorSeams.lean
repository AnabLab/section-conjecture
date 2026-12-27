import SectionConjecture.LogBound.PlaneAnchor.ExteriorProduct

/-!
# Parametrizing the exterior with fixed boundary values

The seam label records every branch and position realized at a point.
Away from all seams this set is empty on *both* sides of the boundary.
A separate bit therefore records membership in the closed exterior.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Set Filter Topology

variable {X B F I A : Type} {p : X → B} {O : Set X} {boundary : I → B → A → X}

private def seamLabel (p : X → B) (O : Set X) (boundary : I → B → A → X) (x : X) :
    Prop × Set (I × A) :=
  (x ∈ O, {w | x = boundary w.1 (p x) w.2})

section Chart

variable [TopologicalSpace X] [TopologicalSpace B] [NormedAddCommGroup F]

/-- A chart in the interior misses every seam. In a chart at a boundary
branch, the exterior and all marked positions are read in the vertical
coordinate alone. The position coordinate may depend on the chart. -/
def SeamChart (p : X → B) (O : Set X) (boundary : I → B → A → X)
    (e : OpenPartialHomeomorph X (B × F)) : Prop :=
  (e.source ⊆ O ∧ ∀ x ∈ e.source, ∀ b a, x ≠ boundary b (p x) a) ∨
  ∃ (i : I) (z : A → F),
    (∀ x ∈ e.source, x ∈ O ↔ 1 ≤ ‖(e x).2‖) ∧
    ∀ x ∈ e.source, ∀ b a, x = boundary b (p x) a ↔ b = i ∧ (e x).2 = z a

private lemma SeamChart.marked {e : OpenPartialHomeomorph X (B × F)}
    (h : SeamChart p O boundary e) {x y : X} (hx : x ∈ e.source) (hy : y ∈ e.source)
    (hv : (e x).2 = (e y).2) : seamLabel p O boundary x = seamLabel p O boundary y := by
  rcases h with ⟨inside, miss⟩ | ⟨i, z, outside, seam⟩
  · refine Prod.ext (propext (iff_of_true (inside hx) (inside hy))) (Set.ext ?_)
    rintro ⟨b, a⟩
    exact iff_of_false (miss x hx b a) (miss y hy b a)
  · apply Prod.ext
    · change (x ∈ O) = (y ∈ O)
      exact propext (by rw [outside x hx, outside y hy, hv])
    · apply Set.ext
      rintro ⟨b, a⟩
      change x = boundary b (p x) a ↔ y = boundary b (p y) a
      rw [seam x hx, seam y hy, hv]

end Chart

variable [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- One joint parametrization over a common neighbourhood of zero, equal
to the prescribed moving boundary sections at every marked position. Only
the central values of those sections need be supplied as exterior points. -/
theorem seam_product (atlas : Set (OpenPartialHomeomorph X (B × F)))
    (base : ∀ e ∈ atlas, ∀ x ∈ e.source, (e x).1 = p x)
    (change : ∀ e ∈ atlas, ∀ c ∈ atlas, ∀ x ∈ e.source, x ∈ c.source →
      ContDiffAt ℝ 1 (c ∘ e.symm) (e x))
    (adapted : ∀ e ∈ atlas, SeamChart p O boundary e)
    (hp : IsProperMap (fun y : O => p y.val)) (ha : (fibre p O).Nonempty)
    (cover : ∀ x ∈ fibre p O, ∃ e ∈ atlas, x ∈ e.source)
    (h₀ : ∀ b a, boundary b 0 a ∈ fibre p O) :
    ∃ U : Set B, IsOpen U ∧ 0 ∈ U ∧
      ∃ M : C(↥U × ↥(fibre p O), X),
        (∀ s z, p (M (s, z)) = s.val ∧ (s.val = 0 → M (s, z) = z.val)) ∧
        (∀ s, Function.Injective (fun z => M (s, z))) ∧
        (∀ s y, (∃ z, M (s, z) = y) ↔ y ∈ O ∧ p y = s.val) ∧
        ∀ s b a, M (s, ⟨boundary b 0 a, h₀ b a⟩) = boundary b s.val a := by
  let charts : Charts B F p (seamLabel p O boundary) :=
    { atlas := atlas
      base := base
      change := change
      marked := fun e he _ hx _ hy hv => (adapted e he).marked hx hy hv }
  have mark : ∀ x ∈ fibre p O, ∀ᶠ u : X × X in 𝓝 (x, x),
      seamLabel p O boundary u.1 = seamLabel p O boundary u.2 → (u.1 ∈ O ↔ u.2 ∈ O) :=
    fun _ _ => Eventually.of_forall fun _ h => iff_of_eq (congrArg Prod.fst h)
  obtain ⟨U, ho, hu, M, hm, hi, hr⟩ := charts.product hp ha mark cover
  refine ⟨U, ho, hu, M, fun s z => ⟨(hm s z).1, (hm s z).2.2⟩, hi, hr, ?_⟩
  intro s b a
  let z : fibre p O := ⟨boundary b 0 a, h₀ b a⟩
  obtain ⟨hb, hl, -⟩ := hm s z
  have h : (b, a) ∈ (seamLabel p O boundary z.val).2 := by
    change z.val = boundary b (p z.val) a
    exact congrArg (fun t => boundary b t a) z.property.2.symm
  rw [← hl] at h
  change M (s, z) = boundary b (p (M (s, z))) a at h
  rw [hb] at h
  exact h

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
