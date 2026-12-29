import SectionConjecture.LogBound.PlaneAnchor.CentralComparison
import SectionConjecture.LogBound.PlaneAnchor.CollapseGraph
import SectionConjecture.LogBound.PlaneAnchor.CollapseFiber
import SectionConjecture.LogBound.PlaneAnchor.ComponentRestriction
set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial LimitWeight LinkFrame
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell PeriodBounds.FlagInterpolation

variable {H : Hall} {I : IncidenceSpread H}
  {o a B : Type} [Fintype B] [Fintype o] [Fintype a]
  [DecidableEq B] [DecidableEq o] [DecidableEq a]

local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)
local notation "φ" => algebraMap ℚ ℂ
variable {M : I.Marked} {Y : I.Face o a B}
variable {D : Hall}

set_option maxHeartbeats 400000 in
/-- All fields consumed by the section comparison, with one fixed
rational B₀ and the given de Rham K on every mark. -/
theorem Assigned.continued [Cell.HBFinite] {K : Matrix N M.c H.A}
    {F : D.Mark → LinkFrame N} (h : Assigned M Y K)
    (C : Continuation F) (ι : Pass H D) (B₀ : Matrix N M.c ℚ)
    (p : H.Mark → G → ℤ) (A : H.Mark → Matrix N M.c ℚ)
    (paths : ∀ s, Paths (B := B) M Y.eo Y.ea s (Y.view s) (p s) (A s))
    (read : ∀ s, (paths s).Reads (F (ι.lift s)).U.val (Y.f s) (Y.col s) (Y.node s))
    (hb : ∀ s, (F (ι.lift s)).g.val * A s = B₀)
    (hN : ∀ s, (F (ι.lift s)).g.val * Smoothing.logRows B (p s) * (F (ι.lift s)).g.inv = C.N) :
    Function.Injective B₀.mulVec ∧ C.N * B₀ = 0 ∧
    (∀ s, (F (ι.lift s)).continued * K.map (H.eval s) = B₀.map φ * (M.C₀.P s).val) ∧
    ∃ X : ∀ s, PlaneFiber C (ι.lift s) (regularDegrees Y.low),
      ∀ s, (M.C₀.fiber s).IsHom (X s).M (B₀.map φ) := by
  have inj : Function.Injective B₀.mulVec := by
    rw [← hb H.zero]
    intro x y hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    exact (paths H.zero).inj ((Matrix.mulVec_injective_of_isUnit (F (ι.lift H.zero)).g.isUnit) hxy)
  have period (s : H.Mark) := period_in_marking (F (ι.lift s)) (A s) B₀
    (K.map (H.eval s)) (M.C₀.P s) (h.raw s _ _ (paths s) _ (read s)).1 (hb s)
  have weights (s : H.Mark) := collapse_graph (p s) (A s) B₀ C.N (F (ι.lift s)).g
    (hN s) (hb s) (paths s).exactRows _
    (M.central.component_restriction s (A s) (paths s).component (paths s).detects
      (paths s).restriction)
  have zero : C.N * B₀ = 0 := by
    have hh : C.N.map φ * B₀.map φ = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
      exact LinearMap.mem_ker.mp ((weights H.zero).1.le
        ⟨_, rfl⟩ : (B₀.map φ).mulVecLin (Pi.single j 1) ∈ _)
    rw [← Matrix.map_mul] at hh
    ext i j
    apply (algebraMap ℚ ℂ).injective
    rw [Matrix.zero_apply, map_zero]
    exact congrFun (congrFun hh i) j
  have fibers (s : H.Mark) :=
    C.collapse_fiber M.central s (ι.lift s) Y.low Y.half B₀ K
      ((B₀.injective_mulVec_map_iff φ).mpr inj) (weights s).1 (weights s).2
      (period s) (h.regular s)
  exact ⟨inj, zero, period, fun s => (fibers s).choose, fun s => (fibers s).choose_spec⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
