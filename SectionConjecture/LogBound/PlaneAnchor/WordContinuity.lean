import SectionConjecture.LogBound.PlaneAnchor.ShortLifts

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open scoped unitInterval

/-- Continuous variation of a word, including the empty word, when the
base spaces of the individual covers vary with the parameter. -/
theorem word_continuity {S T A : Type} [TopologicalSpace S] [TopologicalSpace T]
    {B : S → Type} [∀ s, TopologicalSpace (B s)] (b : ∀ s, B s)
    (γ : ∀ s, A → Path (b s) (b s)) (j : ∀ s, B s → T)
    (hb : Continuous (fun s => j s (b s)))
    (hγ : ∀ a, Continuous (fun u : I × S => j u.2 (γ u.2 a u.1)))
    (w : List A) :
    Continuous (fun u : I × S => j u.2 (routeWord (γ u.2) w u.1)) := by
  induction w with
  | nil => exact hb.comp continuous_snd
  | cons a w ih =>
    -- Only the evaluated paths are known to be continuous in the common target.
    let u (s : S) : Path (j s (b s)) (j s (b s)) :=
      ⟨⟨fun t => j s (γ s a t), (hγ a).comp (Continuous.prodMk_left s)⟩,
        congrArg (j s) (γ s a).source, congrArg (j s) (γ s a).target⟩
    let v (s : S) : Path (j s (b s)) (j s (b s)) :=
      ⟨⟨fun t => j s (routeWord (γ s) w t), ih.comp (Continuous.prodMk_left s)⟩,
        congrArg (j s) (routeWord (γ s) w).source, congrArg (j s) (routeWord (γ s) w).target⟩
    have h := Path.trans_continuous_family u ((hγ a).comp continuous_swap)
      v (ih.comp continuous_swap)
    refine (h.comp continuous_swap).congr ?_
    rintro ⟨t, s⟩
    change ((u s).trans (v s)) t = j s (((γ s a).trans (routeWord (γ s) w)) t)
    rw [Path.trans_apply, Path.trans_apply]
    split <;> rfl

end SectionConjecture.LogBound.PlaneAnchor.Comb
