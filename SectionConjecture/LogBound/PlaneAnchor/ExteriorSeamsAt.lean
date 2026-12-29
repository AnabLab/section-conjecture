import SectionConjecture.LogBound.PlaneAnchor.ExteriorSeams
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# A marked exterior product centred at any parameter

Translate only the base coordinates of the charts. Pull the resulting
product back to the original parameters and the original central fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Set

variable {X B F I A : Type} {p : X → B} {O : Set X} {boundary : I → B → A → X}

/-- The exterior fibre over a specified parameter. -/
def fibreAt (p : X → B) (O : Set X) (b₀ : B) : Set X := {x | x ∈ O ∧ p x = b₀}

variable [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A single product fixing the fibre over `b₀` and following all its
marked sections. The atlas and boundary maps use the original parameters. -/
theorem seam_product_at (b₀ : B) (atlas : Set (OpenPartialHomeomorph X (B × F)))
    (base : ∀ e ∈ atlas, ∀ x ∈ e.source, (e x).1 = p x)
    (change : ∀ e ∈ atlas, ∀ c ∈ atlas, ∀ x ∈ e.source, x ∈ c.source →
      ContDiffAt ℝ 1 (c ∘ e.symm) (e x))
    (adapted : ∀ e ∈ atlas, SeamChart p O boundary e)
    (hp : IsProperMap (fun y : O => p y.val)) (ha : (fibreAt p O b₀).Nonempty)
    (cover : ∀ x ∈ fibreAt p O b₀, ∃ e ∈ atlas, x ∈ e.source)
    (h₀ : ∀ b a, boundary b b₀ a ∈ fibreAt p O b₀) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧
      ∃ M : C(↥U × ↥(fibreAt p O b₀), X),
        (∀ s z, p (M (s, z)) = s.val ∧ (s.val = b₀ → M (s, z) = z.val)) ∧
        (∀ s, Function.Injective (fun z => M (s, z))) ∧
        (∀ s y, (∃ z, M (s, z) = y) ↔ y ∈ O ∧ p y = s.val) ∧
        ∀ s b a, M (s, ⟨boundary b b₀ a, h₀ b a⟩) = boundary b s.val a := by
  let q : X → B := fun x => p x - b₀
  let δ : I → B → A → X := fun b s a => boundary b (s + b₀) a
  let T : B × F ≃ₜ B × F := (Homeomorph.subRight b₀).prodCongr (Homeomorph.refl F)
  let shift := fun e : OpenPartialHomeomorph X (B × F) => e.transHomeomorph T
  have hb : ∀ e ∈ shift '' atlas, ∀ x ∈ e.source, (e x).1 = q x := by
    rintro _ ⟨e, he, rfl⟩ x hx
    exact congrArg (fun b => b - b₀) (base e he x hx)
  have hc : ∀ e ∈ shift '' atlas, ∀ c ∈ shift '' atlas, ∀ x ∈ e.source, x ∈ c.source →
      ContDiffAt ℝ 1 (c ∘ e.symm) (e x) := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨c, hc, rfl⟩ x hx hy
    have hT : ContDiff ℝ 1 T := by
      change ContDiff ℝ 1 (fun z : B × F => (z.1 - b₀, z.2))
      fun_prop
    have hS : ContDiff ℝ 1 T.symm := by
      change ContDiff ℝ 1 (fun z : B × F => (z.1 + b₀, z.2))
      fun_prop
    have h : ContDiffAt ℝ 1 (c ∘ e.symm) (T.symm (T (e x))) := by
      rw [T.symm_apply_apply]
      exact change e he c hc x hx hy
    change ContDiffAt ℝ 1 (T ∘ ((c ∘ e.symm) ∘ T.symm)) (T (e x))
    have h' := h.comp (f := T.symm) (T (e x)) hS.contDiffAt
    exact hT.contDiffAt.comp (T (e x)) h'
  have hs : ∀ e ∈ shift '' atlas, SeamChart q O δ e := by
    rintro _ ⟨e, he, rfl⟩
    have hd (b x a) : δ b (q x) a = boundary b (p x) a := by
      simp only [δ, q, sub_add_cancel]
    rcases adapted e he with ⟨inside, miss⟩ | ⟨i, z, outside, seam⟩
    · refine Or.inl ⟨inside, ?_⟩
      intro x hx b a
      rw [hd]
      exact miss x hx b a
    · refine Or.inr ⟨i, z, outside, ?_⟩
      intro x hx b a
      rw [hd]
      exact seam x hx b a
  have hf : fibreAt p O b₀ = fibre q O := by
    ext x
    simp only [fibreAt, fibre, q, mem_ofPred_eq, sub_eq_zero]
  have hq : IsProperMap (fun y : O => q y.val) := (Homeomorph.subRight b₀).isProperMap.comp hp
  have ha' : (fibre q O).Nonempty := hf ▸ ha
  have cover' : ∀ x ∈ fibre q O, ∃ e ∈ shift '' atlas, x ∈ e.source := by
    intro x hx
    rw [← hf] at hx
    obtain ⟨e, he, hx⟩ := cover x hx
    exact ⟨shift e, mem_image_of_mem shift he, hx⟩
  have hδ : ∀ b a, δ b 0 a ∈ fibre q O := by
    intro b a
    rw [← hf]
    change boundary b (0 + b₀) a ∈ fibreAt p O b₀
    rw [zero_add]
    exact h₀ b a
  obtain ⟨U, ho, hu, M, hm, hi, hr, hmδ⟩ :=
    seam_product (shift '' atlas) hb hc hs hq ha' cover' hδ
  let V := (Homeomorph.subRight b₀) ⁻¹' U
  let j : ↥V ≃ₜ ↥U := (Homeomorph.subRight b₀).sets (s := V) (t := U) rfl
  let d : ↥(fibreAt p O b₀) ≃ₜ ↥(fibre q O) := Homeomorph.setCongr hf
  let N : C(↥V × ↥(fibreAt p O b₀), X) :=
    ⟨fun t => M (j t.1, d t.2), M.continuous.comp
      ((j.continuous.comp continuous_fst).prodMk (d.continuous.comp continuous_snd))⟩
  have eq (s : V) (x : X) : q x = (j s).val ↔ p x = s.val := by
    change p x - b₀ = s.val - b₀ ↔ _
    exact sub_left_inj
  refine ⟨V, ho.preimage (Homeomorph.subRight b₀).continuous, ?_, N, ?_, ?_, ?_, ?_⟩
  · change b₀ - b₀ ∈ U
    rwa [sub_self]
  · intro s z
    obtain ⟨hb, hfix⟩ := hm (j s) (d z)
    refine ⟨(eq s _).mp hb, fun he => ?_⟩
    exact hfix (show s.val - b₀ = 0 from sub_eq_zero.mpr he)
  · intro s z z' h
    change M (j s, d z) = M (j s, d z') at h
    exact d.injective (hi (j s) h)
  · intro s y
    rw [← eq s y, ← hr (j s) y]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨d z, hz⟩
    · rintro ⟨z, hz⟩
      obtain ⟨w, rfl⟩ := d.surjective z
      exact ⟨w, hz⟩
  · intro s b a
    have hz : d ⟨boundary b b₀ a, h₀ b a⟩ = ⟨δ b 0 a, hδ b a⟩ := by
      apply Subtype.ext
      change boundary b b₀ a = boundary b (0 + b₀) a
      rw [zero_add]
    change M (j s, d ⟨boundary b b₀ a, h₀ b a⟩) = _
    rw [hz, hmδ]
    change boundary b (s.val - b₀ + b₀) a = _
    rw [sub_add_cancel]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
