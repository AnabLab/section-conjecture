import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLifts

/-!
# Complete fibres in the packet estimate for (12.3)

The Lean packet theorem allows arbitrary requests meeting each nonempty
fibre over the disk. Request an omitted point at every incomplete fibre
and a single point on each complete one. This counts base values over
which every lift occurs as an embedding of the chosen residue field.
In particular it imposes no analytic continuation requirement on the
marked divisions.
-/

open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Fibres

noncomputable section

variable {E T F ι : Type} [Field E] [CommRing T] [Algebra E T] [Field F]
  {s : Sample E T} {a : Set (ι → F)} {coord : ι → T} {e : E →+* F}

/-- The specialization of the affine algebra by a residue field embedding. -/
def lift (s : Sample E T) (τ : s.L →+* F) : T →+* F := τ.comp s.point.toRingHom

theorem lift_injective (s : Sample E T) : Function.Injective (lift (F := F) s) := by
  intro σ τ h
  ext x
  obtain ⟨b, rfl⟩ := s.onto x
  exact DFunLike.congr_fun h b

/-- All affine points over z and e come from embeddings. -/
def Complete (s : Sample E T) (coord : ι → T) (e : E →+* F) (z : ι → F) : Prop :=
  ∀ u : T →+* F, u.comp (algebraMap E T) = e → u ∘ coord = z →
    ∃ τ : s.L →+* F, lift s τ = u

/-- One representative embedding for each of a set of complete fibres. -/
structure Representatives (s : Sample E T) (a : Set (ι → F)) (coord : ι → T)
    (e : E →+* F) where
  reps : Set (s.L →+* F)
  «over» : ∀ τ ∈ reps, τ.comp (algebraMap E s.L) = e
  inside : ∀ τ ∈ reps, lift s τ ∘ coord ∈ a
  all_lifts : ∀ τ ∈ reps, Complete s coord e (lift s τ ∘ coord)
  distinct : reps.InjOn fun τ => lift s τ ∘ coord

/-- The same sample works for every embedding and request. -/
theorem representatives {H ρ : ℝ} (h : s.Gives a coord H ρ) (e : E →+* F) :
    ∃ R : Representatives s a coord e,
      ρ / sheetDegree E coord ≤ (R.reps.ncard : ℝ) / Module.finrank E s.L := by
  classical
  let X := {u : T →+* F | u.comp (algebraMap E T) = e ∧ u ∘ coord ∈ a}
  let f := fun u : T →+* F => u ∘ coord
  obtain ⟨U, hU, hi, he⟩ :=
    (show X.SurjOn f (f '' X) from Set.Subset.rfl).exists_subset_injOn_image_eq
  let S := {u : T →+* F | (¬ ∃ τ, lift s τ = u) ∨
    u ∈ U ∧ Complete s coord e (f u)}
  have hr : Requests a coord e S := by
    intro u hu hz
    by_cases hc : Complete s coord e (f u)
    · have hm : f u ∈ f '' U := he.symm ▸ Set.mem_image_of_mem f (show u ∈ X from ⟨hu, hz⟩)
      obtain ⟨v, hv, heq⟩ := hm
      exact ⟨v, Or.inr ⟨hv, heq.symm ▸ hc⟩, (hU hv).1, heq⟩
    · unfold Complete at hc
      push Not at hc
      obtain ⟨v, hv, heq, hn⟩ := hc
      exact ⟨v, Or.inl (fun ⟨τ, hτ⟩ => hn τ hτ), hv, heq⟩
  have hit (τ) (hτ : τ ∈ s.packet e S) :
      lift s τ ∈ U ∧ Complete s coord e (f (lift s τ)) :=
    Or.resolve_left hτ.2 (fun hn => hn ⟨τ, rfl⟩)
  refine ⟨⟨s.packet e S, fun τ hτ => hτ.1, fun τ hτ => (hU (hit τ hτ).1).2,
    fun τ hτ => (hit τ hτ).2, ?_⟩, h.count e S hr⟩
  intro σ hσ τ hτ heq
  exact lift_injective s (hi (hit σ hσ).1 (hit τ hτ).1 heq)

end
end SectionConjecture.LogBound.Fibres
