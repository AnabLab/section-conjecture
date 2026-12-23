import SectionConjecture.Curves.Pi1

/-!
# Invariant coarsenings of valuation rings

The valuative classification in the proof of surjectivity in the p-adic section
conjecture, Section 7 (`sec:sections`), uses coarsenings stabilized by the section.
The greatest coarsening excluding a fixed element is preserved by every
valuation-ring automorphism that fixes that element.
-/

namespace SectionConjecture.Phase2

/-- The greatest coarsening excluding `u` is preserved by automorphisms preserving `W`
and fixing `u`. -/
theorem exists_maximal_coarsening_avoiding {L : Type*} [Field L]
    (W : ValuationSubring L) {u : L} (hu : u ∉ W) :
    ∃ Z : ValuationSubring L, W ≤ Z ∧ u ∉ Z ∧ (∀ V, Z < V → u ∈ V) ∧
      ∀ σ : L ≃+* L, σ u = u → (∀ x, σ x ∈ W ↔ x ∈ W) → (∀ x, σ x ∈ Z ↔ x ∈ Z) := by
  let C := {V : ValuationSubring L // W ≤ V ∧ u ∉ V}
  let : Nonempty C := ⟨⟨W, le_rfl, hu⟩⟩
  let S : Subring L := ⨆ V : C, V.val.toSubring
  have hdir : Directed (· ≤ ·) (fun V : C ↦ V.val.toSubring) := by
    intro V V'
    rcases le_total (⟨V.val, V.property.1⟩ : {V : ValuationSubring L // W ≤ V})
        ⟨V'.val, V'.property.1⟩ with h | h
    · exact ⟨V', h, le_rfl⟩
    · exact ⟨V, le_rfl, h⟩
  have hS (x : L) : x ∈ S ↔ ∃ V : C, x ∈ V.val := Subring.mem_iSup_of_directed hdir
  have hWS : W.toSubring ≤ S := fun x hx ↦ (hS x).mpr ⟨⟨W, le_rfl, hu⟩, hx⟩
  let Z := W.ofLE S hWS
  have hWZ : W ≤ Z := hWS
  have hZu : u ∉ Z := fun h ↦ by
    obtain ⟨V, hV⟩ := (hS u).mp h
    exact V.property.2 hV
  have hgreatest (V : ValuationSubring L) (hWV : W ≤ V) (huV : u ∉ V) : V ≤ Z :=
    fun x hx ↦ (hS x).mpr ⟨⟨V, hWV, huV⟩, hx⟩
  refine ⟨Z, hWZ, hZu, fun V hV ↦ ?_, ?_⟩
  · by_contra huV
    exact hV.not_ge (hgreatest V (hWZ.trans hV.le) huV)
  have stable (e : L ≃+* L) (he : e u = u) (heW : ∀ x, e x ∈ W ↔ x ∈ W) :
      Z.comap e.toRingHom ≤ Z := by
    apply hgreatest
    · exact fun x hx ↦ hWZ ((heW x).mpr hx)
    · change e u ∉ Z
      rwa [he]
  intro σ hσu hσW x
  constructor
  · intro hx
    exact stable σ hσu hσW (show x ∈ Z.comap σ.toRingHom from hx)
  · intro hx
    have hinv (y : L) : σ.symm y ∈ W ↔ y ∈ W := by
      simpa only [σ.apply_symm_apply] using (hσW (σ.symm y)).symm
    apply stable σ.symm (σ.symm_apply_eq.mpr hσu.symm) hinv
    change σ.symm (σ x) ∈ Z
    rwa [σ.symm_apply_apply]

/-- Adjoining `u` to a valuation ring gives the least coarsening in which it
is integral. Automorphisms fixing `u` and stabilizing the original ring preserve it. -/
theorem exists_least_coarsening_containing {L : Type*} [Field L]
    (W : ValuationSubring L) (u : L) :
    ∃ Z : ValuationSubring L, W ≤ Z ∧ u ∈ Z ∧ (∀ V, W ≤ V → u ∈ V → Z ≤ V) ∧
      ∀ σ : L ≃+* L, σ u = u → (∀ x, σ x ∈ W ↔ x ∈ W) → (∀ x, σ x ∈ Z ↔ x ∈ Z) := by
  let S := Subring.closure (insert u (W : Set L))
  have hWS : W.toSubring ≤ S := fun _ hx => Subring.subset_closure (Set.mem_insert_of_mem _ hx)
  let Z := W.ofLE S hWS
  have hWZ : W ≤ Z := hWS
  have hu : u ∈ Z := Subring.subset_closure (Set.mem_insert u (W : Set L))
  have least (V : ValuationSubring L) (hWV : W ≤ V) (huV : u ∈ V) : Z ≤ V :=
    Subring.closure_le (t := V.toSubring) |>.mpr (Set.insert_subset_iff.mpr ⟨huV, hWV⟩)
  refine ⟨Z, hWZ, hu, least, ?_⟩
  have stable (e : L ≃+* L) (he : e u = u) (heW : ∀ x, e x ∈ W ↔ x ∈ W) :
      Z ≤ Z.comap e.toRingHom := by
    refine least _ (fun x hx => hWZ ((heW x).mpr hx)) ?_
    change e u ∈ Z
    rwa [he]
  intro σ hσu hσW x
  refine ⟨fun hx => ?_, fun hx => stable σ hσu hσW hx⟩
  have hinv (y : L) : σ.symm y ∈ W ↔ y ∈ W := by
    simpa only [σ.apply_symm_apply] using (hσW (σ.symm y)).symm
  have h := stable σ.symm (σ.symm_apply_eq.mpr hσu.symm) hinv hx
  change σ.symm (σ x) ∈ Z at h
  rwa [σ.symm_apply_apply] at h

open _root_.ValuationSubring
open scoped Pointwise

/-- Preservation of the valuation ring characterizes membership in its decomposition group. -/
private theorem mem_decomposition_iff {F : Type} [Field F] {W : ValuationSubring (Ω F)}
    {σ : Gal(Ω F / F)} : σ ∈ decompositionSubgroup F W ↔ ∀ x, σ x ∈ W ↔ x ∈ W := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h x
    simpa only [h, AlgEquiv.smul_def] using
      (smul_mem_pointwise_smul_iff (g := σ) (x := x) (S := W))
  · intro h
    ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem, ← h, AlgEquiv.smul_def, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply]

/-- At the residue prime, either the largest coarsening with `p` still a nonunit
has rank one, or inverting `p` gives a nontrivial coarsening. Both constructions
respect the decomposition group. -/
theorem exists_stable_coarsening (p : ℕ) {F : Type} [Field F]
    (W : ValuationSubring (Ω F)) (hp : (p : Ω F)⁻¹ ∉ W) :
    ∃ V : ValuationSubring (Ω F), W ≤ V ∧
      decompositionSubgroup F W ≤ decompositionSubgroup F V ∧
      ((p : Ω F)⁻¹ ∈ V ∧ V ≠ ⊤ ∨ (p : Ω F)⁻¹ ∉ V ∧ IsCoatom V) := by
  have hstable (V : ValuationSubring (Ω F))
      (hs : ∀ σ : Ω F ≃+* Ω F, σ (p : Ω F)⁻¹ = (p : Ω F)⁻¹ →
        (∀ x, σ x ∈ W ↔ x ∈ W) → (∀ x, σ x ∈ V ↔ x ∈ V)) :
      decompositionSubgroup F W ≤ decompositionSubgroup F V := fun σ hσ =>
    mem_decomposition_iff.mpr <| hs σ.toRingEquiv (by simp) (mem_decomposition_iff.mp hσ)
  obtain ⟨Z, hZ, hu, hmax, hfix⟩ := exists_maximal_coarsening_avoiding W hp
  obtain ⟨V, hV, hpV, hmin, hfix'⟩ := exists_least_coarsening_containing W (p : Ω F)⁻¹
  by_cases hv : V = ⊤
  · refine ⟨Z, hZ, hstable Z hfix, Or.inr ⟨hu, ?_, ?_⟩⟩
    · exact fun hz => hu (hz.symm ▸ (show (p : Ω F)⁻¹ ∈ (⊤ : ValuationSubring (Ω F)) from trivial))
    · intro U hU
      exact eq_top_iff.mpr (hv ▸ hmin U (hZ.trans hU.le) (hmax U hU))
  · exact ⟨V, hV, hstable V hfix', Or.inl ⟨hpV, hv⟩⟩

end SectionConjecture.Phase2
