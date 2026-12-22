import SectionConjecture.AbelianVarieties.FieldOfDefinition
import SectionConjecture.LogBound.Kummer

/-!
# The fixed arithmetic projection in source coordinates, §11

The chosen projection has its target over F, but the source chart
is over k. Specialize the map on the chart by restriction of scalars.
-/

open Filter SAV CategoryTheory AlgebraicGeometry IntermediateField

namespace SectionConjecture.LogBound.Counterexample.Coordinates

open AV

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}

namespace Projector

variable (π : Projector G p) (C : Chart G)

local instance base : Algebra π.F C.R :=
  ((algebraMap k C.R).comp π.incl).toAlgebra

/-- The point over the source chart's coordinate ring. -/
def plot : π.A.Point C.R :=
  Additive.ofMul (Over.homMk (C.inclusion.left ≫ π.morphism) (by
    rw [Category.assoc, π.over, ← Category.assoc, C.inclusion.w]
    exact (Spec.map_comp (CommRingCat.ofHom π.incl)
      (CommRingCat.ofHom (algebraMap k C.R))).symm))

def restrict (q : C.R →ₐ[k] ℂ_[p]) : C.R →ₐ[π.F] ℂ_[p] :=
  ⟨q.toRingHom, fun a => (q.commutes (π.incl a)).trans (π.compatible a)⟩

theorem apply_plot (q : C.R →ₐ[k] ℂ_[p]) :
    π.A.map (π.restrict C q) (π.plot C) = π.point (C.point q) := by
  apply Additive.toMul.injective
  ext1
  rw [π.interp]
  exact (Category.assoc (specMap q).left C.inclusion.left π.morphism).symm

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- A single affine formula at q₀ suffices at every q in this open.
The field of coefficients also works for all q there. -/
theorem descent_formula {s : Finset C.R} (hs : Algebra.adjoin k (s : Set C.R) = ⊤)
    (q₀ : C.R →ₐ[k] ℂ_[p]) :
    ∃ (B : IntermediateField π.F ℂ_[p]) (r : C.R), FiniteDimensional π.F B ∧ q₀ r ≠ 0 ∧
      ∀ (q : C.R →ₐ[k] ℂ_[p]) (L : IntermediateField π.F ℂ_[p]),
        q r ≠ 0 → B ≤ L → (∀ i : s, q i ∈ L) →
          ∃ v : π.A.Point L, π.A.map L.val v = π.point (C.point q) := by
  obtain ⟨D, hr⟩ := Plot.exists_formula (π.plot C) (π.restrict C q₀)
  obtain ⟨B, hf, hb⟩ := field_of_definition π.F ℂ_[p] hs (fun i : Option D.s =>
    i.elim D.r D.b)
  refine ⟨B, D.r, hf, hr, fun q L hq hl hi => ?_⟩
  rw [← π.apply_plot C q]
  exact D.descend (π.restrict C q) hq L (hb q L hl hi none) (fun i => hb q L hl hi (some i))

end Projector

end
end SectionConjecture.LogBound.Counterexample.Coordinates
