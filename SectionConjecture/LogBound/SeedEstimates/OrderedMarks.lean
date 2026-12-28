import SectionConjecture.LogBound.MarkedCharts.OrderedHall
import SectionConjecture.LogBound.MarkedCharts.HallFrames

/-!
# Start the issued paths at the auxiliary section of the ordered model

Trmark 163–186. Each reference lift reads its chosen zero section.
At an unused index we still need an initial point for interpolation.
The anchor supplies one without changing any of the prescribed values.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems
open MarkedCharts MarkedCharts.HallFrames Function
open scoped Polynomial

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] [IsDomain R] {d : ℕ}
    {f : MvPolynomial (Fin d) k →+* E} {A : RationalChart f}
    {p : E[X] →+* R} {q : R →+* E} (D : MovingChart A p q)
    (σ : k →+* ℂ) (z : E →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)


/-- Each point over the fixed embedding gives a point of the same hall. -/
def referencePoint (e : E →+* ℂ) (he : ∀ x : k, e (f (MvPolynomial.C x)) = σ x) :
    (D.orderedHall σ z hz).Pt :=
  (D.orderedHall σ e he).a

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {L : Cage (D.orderedHall σ z hz)}
    {π : T → (D.orderedHall σ z hz).Pt}
    (c : Placement L P (fun t => (π t).toRingHom))
    {J F : Type} (ρ : J → F) (e : J → E →+* ℂ)

include c in
/-- Agreement on the descended chart suffices at repeated indices.
When `ρ` is injective this follows from `Injective.factorsThrough`. -/
theorem ordered_marks (aux : L.aux = 1) (onto : Surjective π)
    (he : ∀ j, ∀ x : k, e j (f (MvPolynomial.C x)) = σ x)
    (same : (fun j => (e j).comp D.toSpread).FactorsThrough ρ) :
    ∃ y : F → P.Y, (∀ i, P.z (y i) = 1) ∧ (∀ i, P.aux (P.base (y i)) = 1) ∧
      ∀ j, (π (P.base (y (ρ j)))).toRingHom = (e j).comp D.toSpread := by
  let u (j) := referencePoint D σ z hz (e j) (he j)
  have through : u.FactorsThrough ρ := by
    intro j j' h
    exact Sol.ext (RingHom.congr_fun (same h))
  let t := Function.extend ρ u (fun _ => (D.orderedHall σ z hz).a)
  choose v hv using fun i => onto (t i)
  choose y hy using fun i => P.exists_over (P.aux_mem (v i))
  have base (i) : P.base (y i) = v i := congrArg Prod.fst (hy i)
  have one (i) : P.aux (v i) = 1 := by rw [← c.aux, aux, map_one]
  refine ⟨y, fun i => (show P.z (y i) = P.aux (v i) from congrArg Prod.snd (hy i)).trans
    (one i), fun i => by rw [base, one], ?_⟩
  intro j
  rw [base, hv, show t (ρ j) = u j from through.extend_apply _ _]
  rfl

include c in
/-- Continuity and the entire list of excluded points are supplied by
the same placement used to form the notes. -/
theorem chart_lines :
    (∀ h : D.R, Continuous (fun w : T => (π w).toRingHom h)) ∧
    ∀ w, P.aux w = (π w).toRingHom L.aux ∧
      ∀ z : ℂ, z ∈ P.U w ↔ ∀ h ∈ L.holes, z ≠ (π w).toRingHom h := by
  exact ⟨c.cont, fun w => ⟨(c.aux w).symm, fun z => (c.mem w z).trans Subtype.forall⟩⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
