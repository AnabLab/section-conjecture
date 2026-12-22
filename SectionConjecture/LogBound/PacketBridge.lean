import SectionConjecture.Inputs.SplitSheets
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedLiftsProofs
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
/-!
# Closed points on a finite étale cover, §11

We deduce the simultaneous sheet count of S, Proposition `approx:packets`
(iii), from the Lean PeriodBounds theorem. Its requests can specify the
image of any section. The affine algebra is finite over a principal
open, so its rank over the polynomial ring is exactly the degree used
in the draft.
-/

open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open Filter Metric MvPolynomial TensorProduct
namespace SectionConjecture.Inputs.SplitSheets
noncomputable section
variable {p m : ℕ} [Fact p.Prime] {E : Type} [Field E]
namespace Cover
variable (C : Cover E m)

theorem domain : IsDomain C.B := by
  have := C.integral
  exact Function.Injective.isDomain _
    (Algebra.TensorProduct.includeRight_injective
      (B := C.B) (algebraMap E (AlgebraicClosure E)).injective)

theorem finiteType : Algebra.FiniteType E C.B := by
  have := C.finite
  have : Algebra.FiniteType E (Localization.Away C.q) :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin m) E) inferInstance inferInstance
  exact Algebra.FiniteType.trans (S := Localization.Away C.q)
    inferInstance (Module.Finite.finiteType _)

/-- The generic rank used in PeriodBounds agrees with the cover degree. -/
theorem sheetDegree_eq : sheetDegree E C.coord = C.degree := by
  let R := MvPolynomial (Fin m) E
  let D := Localization.Away C.q
  have he : (aeval (R := E) C.coord).toRingHom =
      (algebraMap D C.B).comp (algebraMap R D) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change aeval C.coord (MvPolynomial.C x) =
        algebraMap D C.B (algebraMap R D (algebraMap E R x))
      rw [aeval_C, ← IsScalarTower.algebraMap_apply E R D,
        ← IsScalarTower.algebraMap_apply E D C.B]
    · intro i
      exact aeval_X C.coord i
  let := (aeval (R := E) C.coord).toRingHom.toAlgebra
  have : IsScalarTower R D C.B :=
    IsScalarTower.of_algebraMap_eq (fun x => DFunLike.congr_fun he x)
  exact (IsLocalization.finrank_eq D (Submonoid.powers C.q)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr C.nz)) (N := C.B)).symm


variable {C} {a : Fin m → ℂ_[p]} {r : ℝ} {e : E →+* ℂ_[p]}

/-- Request all points on a specified sheet. -/
def Sheet.request (s : C.Sheet a r e) : Set (C.B →+* ℂ_[p]) :=
  {u | ∃ z ∈ ball a r, ∀ b, u b = s.val z b}

theorem Sheet.meets (s : C.Sheet a r e) :
    Requests (ball a r) C.coord e s.request := by
  intro t _ h
  obtain ⟨u, hu, he, hz⟩ := s.hom _ h
  exact ⟨u, ⟨_, h, fun b => (hu b).symm⟩, RingHom.ext he, funext hz⟩

/-- In particular the conjugates are counted in the actual residue field. -/
def ofSample (t : Sample E C.B) : C.Point :=
  ⟨t.L, t.point, t.onto⟩

theorem hits_eq (t : Sample E C.B) (s : C.Sheet a r e) :
    (ofSample t).hits s = t.packet e s.request := by
  ext τ
  exact ⟨fun h => ⟨RingHom.ext h.1, h.2⟩,
    fun h => ⟨fun c => DFunLike.congr_fun h.1 c, h.2⟩⟩

variable (C) [NumberField E]

/-- Passage from affine packets to all split sheets at once. -/
theorem good_of_packets {γ K ρ : ℝ}
    (h : Packets (omega a K) (K ^ (1 - γ) * ρ) ρ) : C.Good a K γ 1 ρ := by
  have := C.domain
  have := C.finiteType
  intro b hb
  obtain ⟨t, ht, hn⟩ := h E C.B C.coord
    (C.sheetDegree_eq.symm ▸ C.positive) b hb
  refine ⟨ofSample t, hn, ht.height, fun e s => ?_⟩
  rw [hits_eq, one_mul, ← C.sheetDegree_eq]
  exact ht.count e s.request s.meets

end Cover
end
end SectionConjecture.Inputs.SplitSheets
