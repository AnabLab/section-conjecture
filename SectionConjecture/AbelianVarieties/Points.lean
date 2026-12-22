import OAI.NumberTheory.ShaAV.Statement.Spec
import Mathlib.Topology.KrullDimension

/-!
# Abelian varieties and their algebraic points

We use the same proper geometrically integral group schemes as the Sha theorem.
A geometric point maps to a point of the underlying scheme. This allows a single
locally closed locus to be tested over different fields in Theorem 1.2.
-/

open CategoryTheory AlgebraicGeometry SAV

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}
variable {L : Type} [Field L] [Algebra k L]

/-- Underlying scheme point, also for transcendental field extensions. -/
def image (y : G.Point L) : G.sch.left :=
  (Additive.toMul y).left (default : PrimeSpectrum L)

theorem image_map {M : Type} [Field M] [Algebra k M] (e : L →ₐ[k] M) (y : G.Point L) :
    image (G.map e y) = image y := by
  change (Additive.toMul y).left ((specMap e).left (default : PrimeSpectrum M)) =
    (Additive.toMul y).left (default : PrimeSpectrum L)
  congr 1
  exact Subsingleton.elim (α := PrimeSpectrum L) _ _

/-- The Zariski closure of the full cyclic group, before passing to its identity
component. Here the point is rational over the algebraically closed base in (L). -/
def cyclicClosure (y : G.Point k) : Set G.sch.left :=
  closure (Set.range fun n : ℤ => image (n • y))

theorem zero_mem_cyclicClosure (y : G.Point k) :
    image (0 : G.Point k) ∈ cyclicClosure y :=
  subset_closure ⟨0, by simp⟩

/-- The connected cyclic closure `G_y` of §1, as a subspace of the scheme. -/
def cyclicComponent (y : G.Point k) : Set G.sch.left :=
  connectedComponentIn (cyclicClosure y) (image (0 : G.Point k))

/-- Dimension of the connected cyclic closure in (1.1) (`eq:ulcondition`).
The extended dimension type avoids silently converting a dimension to zero. -/
def cyclicDim (y : G.Point k) : WithBot ℕ∞ :=
  topologicalKrullDim (cyclicComponent y)

/-- An affine open of an abelian variety, with its coordinate algebra. -/
structure Chart (G : AbVar k) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra k R]
  inclusion : spec k R ⟶ G.sch
  [isOpen : IsOpenImmersion inclusion.left]

attribute [instance] Chart.ring Chart.alg Chart.isOpen

namespace Chart

variable (C : Chart G)

instance : Algebra.FiniteType k C.R := SAV.finiteType_patch C.inclusion

/-- A homomorphism on the coordinate ring evaluated as a point of the group. -/
def point (f : C.R →ₐ[k] L) : G.Point L :=
  Additive.ofMul (specMap f ≫ C.inclusion)

theorem point_injective : Function.Injective (C.point (L := L)) := by
  intro f g h
  exact SAV.specMap_patch_injective C.inclusion (congrArg Additive.toMul h)

theorem map_point {M : Type} [Field M] [Algebra k M] (e : L →ₐ[k] M) (f : C.R →ₐ[k] L) :
    G.map e (C.point f) = C.point (e.comp f) := by
  change Additive.ofMul (specMap e ≫ specMap f ≫ C.inclusion) =
    Additive.ofMul (specMap (e.comp f) ≫ C.inclusion)
  rw [SAV.specMap_comp, Category.assoc]

end Chart

theorem exists_chart (y : G.Point L) :
    ∃ (C : Chart G) (f : C.R →ₐ[k] L), C.point f = y := by
  obtain ⟨R, r, a, i, hi, hy⟩ := SAV.exists_spec_patch (X := G.sch) (image y)
  let C : Chart G := { R := R, inclusion := i }
  obtain ⟨f, hf⟩ := SAV.lift_spec_patch i (Additive.toMul y) (by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum L) x default]
    exact hy)
  exact ⟨C, f, congrArg Additive.ofMul hf⟩

/-- Local functions near the neutral element together with evaluation there. -/
structure OriginChart (G : AbVar k) extends Chart G where
  origin : toChart.R →ₐ[k] k
  point_origin : toChart.point origin = 0

theorem originChart_nonempty (G : AbVar k) : Nonempty (OriginChart G) := by
  obtain ⟨C, f, hf⟩ := exists_chart (0 : G.Point k)
  exact ⟨⟨C, f, hf⟩⟩

end

end SectionConjecture.AV
