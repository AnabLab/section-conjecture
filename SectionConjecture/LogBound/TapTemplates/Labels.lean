import SectionConjecture.LogBound.Taps.Generator
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Sparse

/-!
# The coordinate partitions of a generator determine the local maps

Section 16, [S, cloud-templates]. The tapped generator and the
product of independent shared labels may have different ports,
including duplicate ports at zero. Use the extension theorem at
the vertical sites to compare them on the given input alphabet.
-/

namespace SectionConjecture.LogBound.TapTemplates

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Matrix Filter
open scoped Classical Kronecker

variable {X Y : Type}


/-- The equality tests on the rows at every vertical position. -/
abbrev Tests (X : Type) := ℝ → X → X → Prop

/-- A probe whose row labels distinguish exactly the given
pairs at each site. Only equality tests are retained. -/
def Reads (g : Gen X) (R : Tests X) : Prop :=
  ∃ f : X → g.portLayout.port, g.mat = probe f ∧
    ∀ u x y, g.portLayout.net.rel u (f x) (f y) ↔ R u x y

variable {g : Gen X} {h : Gen Y} {R : Tests X} {S : Tests Y}

/-- Use the same permutation on rows at every site. -/
theorem Reads.rows (hg : Reads g R) (e : Y ≃ X) :
    Reads (g.rows e e.injective) (fun u x y => R u (e x) (e y)) := by
  obtain ⟨f, hf, he⟩ := hg
  refine ⟨f ∘ e, ?_, fun u x y => he u (e x) (e y)⟩
  change g.mat.submatrix e id = _
  rw [hf]
  rfl

/-- Independent labels are compared separately at each site. -/
theorem Reads.prod (hg : Reads g R) (hh : Reads h S) :
    Reads (g.prod h) (fun u x y => R u x.1 y.1 ∧ S u x.2 y.2) := by
  obtain ⟨f, hf, ht⟩ := hg
  obtain ⟨q, hq, hy⟩ := hh
  refine ⟨Prod.map f q, ?_, fun u x y => (Layout.rel_prod ..).trans
    (and_congr (ht ..) (hy ..))⟩
  change g.mat ⊗ₖ h.mat = _
  rw [hf, hq]
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [kroneckerMap_apply, probe_apply, Prod.map_apply]
  split_ifs <;> simp <;> grind

/-- Extend a partial matching of labels to all ports. -/
theorem extension {I : Type} {L : Layout ℝ X} {M : Layout ℝ Y} [Nonempty Y]
    {f : I → X} {q : I → Y}
    (h : ∀ u x y, L.rel u (f x) (f y) → M.rel u (q x) (q y)) :
    ∃ F, L.Local M F ∧ ∀ x, F (f x) = q x := by
  obtain ⟨F,hF,he⟩ := LocalPrice.extend_local (p := f) (q := q)
    (LX := L.map wall) (LY := M.map wall)
    (fun x y _ r u hu => h u x y (r u hu))
  refine ⟨F, fun u x y hxy => hF (wall u) ?_ u rfl, he⟩
  intro v hv
  rw [wall_injective hv]
  exact hxy

end
end SectionConjecture.LogBound.TapTemplates
