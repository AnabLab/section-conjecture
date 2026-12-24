import SectionConjecture.LogBound.RationalJets.Validity
import SectionConjecture.LogBound.SmallDivision.Patch

/-!
# Coordinates normalized at the origin

Lemma 12.2 (`lem:equations`) and §14. Only the fixed affine
generators used for duplication are shifted. Later torus values
retain their original constants.
-/

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AV Division SmallDivision MvPolynomial RationalJets

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {σ τ ρ : Type} {n : ℕ} {u : σ → O.R}

/-- Shift an affine generator so its value at zero is one. -/
def shiftOne (O : OriginChart G) (x : O.R) : O.R :=
  x + algebraMap k O.R (1 - O.origin x)

/-- The new coordinates are units at the origin. -/
theorem shift_origin (O : OriginChart G) (x : O.R) : O.origin (shiftOne O x) = 1 := by
  rw [shiftOne, map_add, AlgHom.commutes]
  change O.origin x + (1 - O.origin x) = 1
  abel

/-- A finite generating set with prescribed value one. Translation
by scalars works in arbitrary characteristic. -/
theorem generators (O : OriginChart G) :
    ∃ s : Finset O.R, Algebra.adjoin k (s : Set O.R) = ⊤ ∧ ∀ x ∈ s, O.origin x = 1 := by
  classical
  obtain ⟨t, ht⟩ := O.toChart.generators
  let s := t.image (shiftOne O)
  refine ⟨s, eq_top_iff.mpr ?_, ?_⟩
  · rw [← ht]
    refine Algebra.adjoin_le ?_
    intro x hx
    let A := Algebra.adjoin k (s : Set O.R)
    have hy : shiftOne O x ∈ A :=
      Algebra.subset_adjoin (show shiftOne O x ∈ (s : Set O.R) from Finset.mem_image_of_mem _ hx)
    have := A.sub_mem hy (A.algebraMap_mem (1 - O.origin x))
    rwa [shiftOne, add_sub_cancel_right] at this
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact shift_origin O y

/-- Choose the normalized group generators and doubling law
together, before any extra torus coordinates or degree cutoffs. -/
theorem tower (O : OriginChart G) {V : Vertical.Family G n} (s : V.Normalized O)
    (L : Type) [NormedField L] [Algebra k L] :
    ∃ Y : Finset O.R, (∀ x ∈ Y, O.origin x = 1) ∧
      Algebra.adjoin k (Set.range fun a : Y => a.val) = ⊤ ∧
      Nonempty (Tower s (fun a : Y => a.val)) := by
  obtain ⟨Y, hy, h⟩ := generators O
  have hg : Algebra.adjoin k (Set.range fun a : Y => a.val) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hy]
    exact Algebra.adjoin_mono (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
  exact ⟨Y, h, hg, Tower.exists_for L s hg⟩

end
end SectionConjecture.LogBound.TorusCharts
