import SectionConjecture.LogBound.LegendreBlock.Joint
import SectionConjecture.LogBound.LegendreBlock.Plays
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CenteredArcs

/-!
# A common cover over the actual punctured domain

Use all the holes of the line of the spread, including any extra
ones for other blocks. The base may be any continuously parametrized
family of readings of the ring, in particular the complex base or
the lifts over a single centre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems HodgeBounds

variable {R I T : Type} [CommRing R] [TopologicalSpace T]
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}

/-- Tests on a line with the indicated coordinate functions. -/
structure Common (C : PuncturedLineData R) (c : E) (y : I → R) : Prop where
  aux : C.aux = 1
  cusp : C.cusp
  large : C.large
  regular (f : R →+* ℂ) (i : I) (w : ℂ) (hw : ∀ h : ↥C.holes, w ≠ f h) :
    splice (fun _ => f (y i)) w ∈ (chart c).open.good
  apart (f : R →+* ℂ) (i : I) :
    Disjoint (punctures (c : ℂ)⁻¹ (f (y i))) (punctures (c : ℂ)⁻¹ 1)

namespace Common

variable {C : PuncturedLineData R} {y : I → R} (d : Common C c y)
    (f : T → R →+* ℂ) (hc : ∀ r, Continuous fun t => f t r)

def domain (C : PuncturedLineData R) (f : T → R →+* ℂ)
    (hc : ∀ r, Continuous fun t => f t r) : TopologicalSpace.Opens (T × ℂ) where
  carrier := {z | ∀ h : ↥C.holes, z.2 ≠ f z.1 h}
  is_open' := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun h => isOpen_ne_fun continuous_snd ((hc h).comp continuous_fst)

def base (i : I) : C(↥(domain C f hc), (chart c).U.Pt) where
  toFun z := (chart c).open.point _ (d.regular (f z.val.1) i z.val.2 z.prop)
  continuous_toFun := by
    apply (chart c).open.continuous_of_coord
    simp only [Plain.coord_point]
    apply continuous_pi
    rintro (_|_)
    · exact continuous_subtype_val.snd
    · exact (hc _).comp continuous_subtype_val.fst

variable [Finite I]

def lines : MarkedLines T where
  dom := domain C f hc
  aux _ := 1
  aux_cont := continuous_const
  aux_mem t := by
    intro h
    have n := ((C.clear h h.prop).map (f t)).ne_zero
    rw [map_sub, d.aux, map_one, sub_ne_zero] at n
    exact n
  Y := Joint.Space (H := fun _ => (chart c).U) (d.base f hc)
  loc := Joint.loc (d.base f hc)
  cover := Joint.covering _
  surj := Joint.surjective _

theorem mem (t : T) (w : ℂ) :
    w ∈ (d.lines f hc).U t ↔ ∀ h : ↥C.holes, w ≠ f t h := Iff.rfl

theorem punctured : (d.lines f hc).Punctured := by
  have : Nontrivial ↥C.holes :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; exact d.large)
  refine ⟨↥C.holes, inferInstance, this, fun h t => f t h, fun h => hc h, ?_, d.mem f hc⟩
  intro t h k he
  by_contra n
  have u := ((C.sep h h.prop k k.prop (fun e => n (Subtype.ext e))).map (f t)).ne_zero
  rw [map_sub, sub_ne_zero] at u
  exact u he

theorem centered (S : Set T) (hS : IsCompact S) : (d.lines f hc).Centered S True := by
  refine MarkedLines.centered_of hS (fun (h : ↥C.holes) t => f t h) (fun h => hc h)
    (fun h => ?_) (d.mem f hc)
  by_cases hz : h.val = 0
  · exact .inl ⟨trivial, fun t _ => by rw [hz, map_zero]⟩
  · exact .inr fun t _ => by
      simpa using ((C.sep _ h.prop 0 d.cusp hz).map (f t)).ne_zero

def block (a : Pair c) (i : I) : Lines (d.lines f hc) a where
  base := d.base f hc i
  mark := Joint.mark (d.base f hc) i
  agrees x := x.prop i
  y t := f t (y i)
  place z := Plain.coord_point _ _ (d.regular (f z.val.1) i z.val.2 z.prop)
  finite t := by
    apply (Set.finite_range (fun h : ↥C.holes => f t h)).subset
    intro w hw
    by_contra n
    exact hw fun h he => n ⟨h, he.symm⟩
  apart t := d.apart (f t) i

theorem plays (a : Pair c) (i : I) {N : ℕ} (hN : 1 ≤ N) :
    ((d.block f hc a i).arch (fun _ => rfl)).Plays N :=
  (d.block f hc a i).plays _ hN

end Common
end
end SectionConjecture.LogBound.LegendreBlock
