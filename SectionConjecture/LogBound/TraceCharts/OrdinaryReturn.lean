import SectionConjecture.LogBound.TraceCharts.SeedRooms
import OAI.AlgebraicGeometry.ZilberPink.Availability.EmbeddingReturn
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# One embedding return at an ordinary vertex of the seed graph

Trmark 189–211, 372–379. Two points of the translated cover give marked
endpoints on the ordinary fibre of the same seed, before choosing tickets.
The embedding only has to transport the functions of that seed's base.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink.Availability

/-- A mark of the line `W` over a hall, located at a complex point read through `base`, with
line coordinate the image of a vertex `c` that is not a hole and stays apart from the holes
after `base`. -/
theorem exists_mark_of_clear {H : Hall} (W : Cage H) {E : Type} [CommRing E] (base : H.A →+* E)
    {c : H.A} (hc : c ∉ W.holes) (clear : SheetAlgebras.ClearOver W c base) (x : E →+* ℂ)
    (hx : ∀ r : H.E, x (base (algebraMap H.E H.A r)) = r) :
    ∃ m : W.W.Mark, (∀ u : H.A, W.W.loc m (algebraMap H.A W.B u) = x (base u)) ∧
      W.W.loc m W.w = x (base c) := by
  have hz : ∀ i ∈ W.holes, x (base c) ≠ (⟨x.comp base, hx⟩ : H.Pt) i := by
    intro i hi he
    by_cases hic : i = c
    · exact hc (hic ▸ hi)
    · have := ((clear i hi hic).map x).ne_zero
      rw [map_sub] at this
      exact this (sub_eq_zero.mpr he)
  obtain ⟨m, hm⟩ := W.W.surjective (W.pt ⟨x.comp base, hx⟩ (x (base c)) hz)
  refine ⟨m, fun u => ?_, ?_⟩
  · rw [hm]
    exact W.ptHom_base _ _
      (fun i hi => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hz i hi))) u
  · rw [hm]
    exact W.ptW _ _ _

/-- Two such marks, related by `φ` on the base and at the vertex, form an embedding return. -/
theorem exists_embeddingReturn_of_clear {H : Hall} (W : Cage H) {E : Type} [CommRing E]
    (base : H.A →+* E) {c : H.A} (hc : c ∉ W.holes) (clear : SheetAlgebras.ClearOver W c base)
    (x y : E →+* ℂ) (hx : ∀ r : H.E, x (base (algebraMap H.E H.A r)) = r)
    (hy : ∀ r : H.E, y (base (algebraMap H.E H.A r)) = r)
    (φ : ℂ →+* ℂ) (hφ : φ.comp (x.comp base) = y.comp base) :
    ∃ p₀ : EmbeddingReturn W.W, p₀.φ = φ ∧
      (∀ u : H.A, W.W.loc p₀.x (algebraMap H.A W.B u) = x (base u)) ∧
      W.W.loc p₀.x W.w = x (base c) ∧
      (∀ u : H.A, W.W.loc p₀.y (algebraMap H.A W.B u) = y (base u)) ∧
      W.W.loc p₀.y W.w = y (base c) := by
  obtain ⟨mx, hxb, hxw⟩ := exists_mark_of_clear W base hc clear x hx
  obtain ⟨my, hyb, hyw⟩ := exists_mark_of_clear W base hc clear y hy
  have hφu (u : H.A) : φ (x (base u)) = y (base u) := DFunLike.congr_fun hφ u
  refine ⟨⟨mx, my, φ, W.hom_ext (fun u => ?_) ?_⟩, rfl, hxb, hxw, hyb, hyw⟩
  · change φ (W.W.loc mx (algebraMap H.A W.B u)) = W.W.loc my (algebraMap H.A W.B u)
    rw [hxb, hyb, hφu]
  · change φ (W.W.loc mx W.w) = W.W.loc my W.w
    rw [hxw, hyw, hφu]

namespace SeedLine

/-- Both endpoint equations, in the marks of one return at the given embedding. -/
theorem ordinary_return [IsAlgClosed k] [IsDomain T] {c₀ : T} (R : SeedLine C p q P Q c₀)
    (j : J) (hj : R.M.centre j ∉ R.M.line.holes)
    (clear : SheetAlgebras.ClearOver R.M.line (R.M.centre j) R.coverBase)
    (x y : C.P.Cover B.ring →+* ℂ)
    (hx : ∀ a : R.M.A.F, x (R.coverBase (R.M.D.fieldMap a)) = σ a)
    (hy : ∀ a : R.M.A.F, y (R.coverBase (R.M.D.fieldMap a)) = σ a)
    (φ : ℂ →+* ℂ) (hφ : φ.comp (x.comp R.coverBase) = y.comp R.coverBase) :
    ∃ p₀ : EmbeddingReturn R.cage.W, p₀.φ = φ ∧
      (∀ u : R.M.D.R, R.cage.W.loc p₀.x (algebraMap R.M.D.R R.M.line.B u) =
        x (R.coverBase u)) ∧
      R.cage.W.loc p₀.x R.M.line.w = x (R.coverBase (R.M.centre j)) ∧
      (∀ u : R.M.D.R, R.cage.W.loc p₀.y (algebraMap R.M.D.R R.M.line.B u) =
        y (R.coverBase u)) ∧
      R.cage.W.loc p₀.y R.M.line.w = y (R.coverBase (R.M.centre j)) := by
  have hσ (t : C.P.Cover B.ring →+* ℂ)
      (ht : ∀ a : R.M.A.F, t (R.coverBase (R.M.D.fieldMap a)) = σ a)
      (r : R.hall.E) : t (R.coverBase (algebraMap R.hall.E R.hall.A r)) = r := by
    change t (R.coverBase (R.M.D.fieldMap _)) = _
    rw [ht]
    exact congrArg Subtype.val
      ((IntermediateField.equivMap R.M.A.F σ.toRatAlgHom).apply_symm_apply r)
  exact exists_embeddingReturn_of_clear R.cage R.coverBase hj clear x y (hσ x hx) (hσ y hy) φ hφ

end SeedLine
end SectionConjecture.LogBound.TraceCharts
