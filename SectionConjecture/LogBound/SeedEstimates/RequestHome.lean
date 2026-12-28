import SectionConjecture.LogBound.SeedEstimates.PlacedGrade
import SectionConjecture.LogBound.SeedEstimates.CuspPhase
import SectionConjecture.LogBound.SeedEstimates.RequestVariation

/-!
# One integral change of marking on the whole sampling circle

The change acts on the right. The diagonal lifts have the prescribed
horizontal value and full logarithm, so a tensor of two hits is a hit
at the same parameters.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Matrix VariationTuple HodgeBounds HodgeBounds.FourierGates HodgeBounds.DiagramBounds
open ArchSlice.Wire.Letters
open scoped LaurentSeries

namespace GradePresentation

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem place_move {x : Smooth I} (h : x.Regular) (d : GL I ℤ_[2]) :
    (placed d x).m = x.m * padic d := by
  change padic (x.moveZ * d) = _
  rw [map_mul, h.move]

private theorem place_dual {x : Smooth I} (h : x.Regular) (d : GL I ℤ_[2]) :
    (placed d x).dual = placed (glDual d) x.dual := by
  refine Smooth.ext rfl rfl ?_
  change glDual (placed d x).m = _
  rw [place_move h, place_move h.dual, map_mul]
  rfl

private theorem place_tensor {x : Smooth I} {y : Smooth J} (h : x.Regular)
    (k : y.Regular) (d : GL I ℤ_[2]) (e : GL J ℤ_[2]) :
    (placed d x).tensor (placed e y) = placed (glTens (d,e)) (x.tensor y) := by
  refine Smooth.ext rfl rfl ?_
  change glTens ((placed d x).m, (placed e y).m) = _
  rw [place_move h, place_move k, place_move (h.tensor k)]
  change glTens ((x.m, y.m) * (padic d, padic e)) = _
  rw [map_mul]
  exact congrArg (fun a => (x.tensor y).m * a) (map_glTens _ d e).symm

variable [Tangent.Current] {m n : FI} {A : GradePresentation m} {B : GradePresentation n}
    {ℓ : PrescribedBranch ℂ} {x x' : Spin → Smooth m.α} {y y' : Spin → Smooth n.α}

/-- The same change at every angle, with a marked lift to the specified
presentation at every diagonal sample. -/
def Home (A : GradePresentation m) (ℓ : PrescribedBranch ℂ) (x x' : Spin → Smooth m.α) : Prop :=
  (∃ d : GL m.α ℤ_[2], ∀ z, x z = placed d (x' z)) ∧
  ∀ z, A.V.Hit (RingHom.id ℂ) (swirl (ℓ.S true) z) (M5.cuspLog ℓ (M5.rootAngle ℓ z)) (x' z)

namespace Home

theorem regular (h : A.Home ℓ x x') (z : Spin) : (x' z).Regular := by
  obtain ⟨f, e⟩ := h.2 z
  rw [e]
  exact ⟨A.V.positive _, A.V.tr f.route, rfl⟩

theorem of_hits (h : ∀ z, A.V.Hit (RingHom.id ℂ) (swirl (ℓ.S true) z)
    (M5.cuspLog ℓ (M5.rootAngle ℓ z)) (x z)) : A.Home ℓ x x := by
  refine ⟨⟨1, fun z => ?_⟩, h⟩
  obtain ⟨f, e⟩ := h z
  have reg : (x z).Regular := by
    rw [e]
    exact ⟨A.V.positive _, A.V.tr f.route, rfl⟩
  refine Smooth.ext rfl rfl ?_
  rw [place_move reg, map_one, mul_one]

theorem identity (h : A.Home ℓ x x') (z : Spin) : x' z = placed 1 (x' z) := by
  refine Smooth.ext rfl rfl ?_
  rw [place_move (h.regular z), map_one, mul_one]

theorem unit (ℓ : PrescribedBranch ℂ) :
    GradePresentation.unit.Home ℓ (fun _ => Smooth.unit Unit) (fun _ => Smooth.unit Unit) := by
  refine ⟨⟨1, fun z => ?_⟩, fun z => TensorPresentation.unit_hit Unit _ _ _⟩
  refine Smooth.ext rfl rfl ?_
  rw [place_move Smooth.Regular.unit, map_one, mul_one]

theorem dual (h : A.Home ℓ x x') :
    A.dual.Home ℓ (fun z => (x z).dual) (fun z => (x' z).dual) := by
  obtain ⟨d, e⟩ := h.1
  refine ⟨⟨glDual d, fun z => ?_⟩, fun z => (h.2 z).dual⟩
  dsimp only
  rw [e]
  exact place_dual (h.regular z) d

theorem tensor (h : A.Home ℓ x x') (k : B.Home ℓ y y') :
    (A.tensor B).Home ℓ (fun z => (x z).tensor (y z)) (fun z => (x' z).tensor (y' z)) := by
  obtain ⟨d, e⟩ := h.1
  obtain ⟨d', e'⟩ := k.1
  refine ⟨⟨glTens (d,d'), fun z => ?_⟩, fun z => (h.2 z).tensor (k.2 z)⟩
  dsimp only
  rw [e, e']
  exact place_tensor (h.regular z) (k.regular z) d d'

theorem reindex (e : m = n) (h : A.Home ℓ x x') :
    Home (m := n) (e ▸ A) ℓ (fun z => e ▸ x z) (fun z => e ▸ x' z) := by
  subst n
  exact h

end Home
end GradePresentation

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {i : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E i} {a : q.Emission}

/-- The same assembly applies to the direct and diagonal functions,
with just one change of marking at the resulting product rank. -/
theorem Requests.Assembly.home (u : Requests.Assembly q a) {ℓ : PrescribedBranch ℂ}
    (x : q.Arcs) (y y' : Spin → q.Samples)
    (h : ∀ j, ((q.ask j).presentation (x j)).Home ℓ (fun z => y z j) (fun z => y' z j)) :
    (u.atArcs x).Home ℓ (fun z => a.play (y z)) (fun z => a.play (y' z)) := by
  induction u with
  | pair r => exact GradePresentation.Home.reindex r.frame_eq (h ())
  | unit => exact GradePresentation.Home.unit ℓ
  | dual _ ih => exact (ih x y y' h).dual
  | tensor _ _ ih jh =>
    exact (ih (fun i => x (.inl i)) (fun z i => y z (.inl i))
      (fun z i => y' z (.inl i)) (fun i => h (.inl i))).tensor
        (jh (fun i => x (.inr i)) (fun z i => y z (.inr i))
          (fun z i => y' z (.inr i)) (fun i => h (.inr i)))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
