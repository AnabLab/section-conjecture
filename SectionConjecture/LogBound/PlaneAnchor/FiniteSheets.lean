import OAI.Geometry.SplitTangent.GenericFiniteCovering

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

/-- A continuous open projection with a fixed finite number of sheets
is a covering, without compactness of the source. -/
theorem finite_sheets {E B : Type} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace B] (p : E → B) {d : ℕ} (hc : Continuous p)
    (ho : IsOpenMap p) (hf : ∀ b, Nonempty (Fin d ≃ {x : E // p x = b})) :
    IsCoveringMap p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty E := ⟨fun x ↦ ((hf (p x)).some.symm ⟨x, rfl⟩).elim0⟩
    exact IsCoveringMap.of_isEmpty p
  intro b
  obtain ⟨σ⟩ := hf b
  have : NeZero d := ⟨hd.ne'⟩
  have : Nonempty E := ⟨(σ 0).1⟩
  obtain ⟨W, hW, hWd⟩ := (Set.finite_range fun i ↦ (σ i).1).t2_separation
  have hσ : Function.Injective fun i ↦ (σ i).1 := Subtype.val_injective.comp σ.injective
  set S : Fin d → Set E := fun i ↦ W (σ i).1
  have hSd : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
    hWd ⟨i, rfl⟩ ⟨j, rfl⟩ (hσ.ne hij)
  set N : Set B := ⋂ i, p '' S i
  have hNo : IsOpen N := isOpen_iInter_of_finite fun i ↦ ho _ (hW _).2
  have hbN : b ∈ N := Set.mem_iInter.2 fun i ↦ ⟨(σ i).1, (hW _).1, (σ i).2⟩
  -- Over a point of `N`, the sheets pick out the whole fibre, one point in each.
  have fib : ∀ b' ∈ N, ∃ c : Fin d → E, (∀ i, c i ∈ S i) ∧ ∀ y, p y = b' → ∃ i, y = c i := by
    intro b' hb'
    choose c hcS hcp using fun i ↦ Set.mem_iInter.1 hb' i
    obtain ⟨τ⟩ := hf b'
    let c' : Fin d → {y : E // p y = b'} := fun i ↦ ⟨c i, hcp i⟩
    have hc' : Function.Injective c' := fun i j h ↦ by
      by_contra hij
      have hij' : c i = c j := congrArg Subtype.val h
      exact Set.disjoint_left.1 (hSd hij) (hcS i) (hij' ▸ hcS j)
    have hsurj : Function.Surjective c' := by
      have : Function.Surjective (τ.symm ∘ c') :=
        Finite.injective_iff_surjective.1 (τ.symm.injective.comp hc')
      intro y
      obtain ⟨i, hi⟩ := this (τ.symm y)
      exact ⟨i, τ.symm.injective hi⟩
    refine ⟨c, hcS, fun y hy ↦ ?_⟩
    obtain ⟨i, hi⟩ := hsurj ⟨y, hy⟩
    exact ⟨i, (congrArg Subtype.val hi).symm⟩
  have mem_iff : ∀ {i j : Fin d} {x : E}, x ∈ S i → x ∈ S j → i = j := fun {i j x} hi hj ↦ by
    by_contra hij
    exact Set.disjoint_left.1 (hSd hij) hi hj
  let T := IsOpen.trivializationDiscrete (f := p) (ι := Fin d)
    (fun i ↦ S i ∩ p ⁻¹' N) N hNo
    (fun i {V} hVN ↦ by
      refine ⟨fun hV ↦ (hV.preimage hc).inter ((hW _).2.inter (hNo.preimage hc)), fun hV ↦ ?_⟩
      have : p '' (p ⁻¹' V ∩ (S i ∩ p ⁻¹' N)) = V := by
        refine Set.Subset.antisymm (fun _ ⟨x, ⟨hx, _⟩, hxb⟩ ↦ hxb ▸ hx) fun v hv ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Set.mem_iInter.1 (hVN hv) i
        exact ⟨x, ⟨hv, hx, hVN hv⟩, rfl⟩
      exact this ▸ ho _ hV)
    (fun i x hx y hy hxy ↦ by
      obtain ⟨c, hcS, hcf⟩ := fib _ hx.2
      obtain ⟨j, rfl⟩ := hcf x rfl
      obtain ⟨k, rfl⟩ := hcf y hxy.symm
      obtain rfl := mem_iff (hcS j) hx.1
      obtain rfl := mem_iff (hcS k) hy.1
      rfl)
    (fun i b' hb' ↦ by
      obtain ⟨x, hx, rfl⟩ := Set.mem_iInter.1 hb' i
      exact ⟨x, ⟨hx, hb'⟩, rfl⟩)
    (fun i j hij ↦ (hSd hij).mono Set.inter_subset_left Set.inter_subset_left)
    (fun x hx ↦ by
      obtain ⟨c, hcS, hcf⟩ := fib _ hx
      obtain ⟨i, rfl⟩ := hcf x rfl
      exact Set.mem_iUnion.2 ⟨i, hcS i, hx⟩)
  exact (IsEvenlyCovered.of_trivialization (t := T) hbN).to_isEvenlyCovered_preimage

end SectionConjecture.LogBound.PlaneAnchor.Comb
