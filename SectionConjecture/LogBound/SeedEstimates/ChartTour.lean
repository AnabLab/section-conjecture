import SectionConjecture.LogBound.SeedEstimates.SelectedTour
import SectionConjecture.LogBound.TorusCharts.AvailableSpread
import SectionConjecture.LogBound.MarkedCharts.AdaptedBottom

/-!
# Interpolate after fixing the chart

Trmark 163–186. Request finitely many separating functions and the
three prescribed endpoints. They are the only requests made here before
descent. After choosing the chart, the marked systems and paths may be
selected on that very chart. Their intermediate vertices have lifts on
its rational base, without a new choice of ordering or model.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open Vertical AV TorusCharts MarkedCharts PeriodBounds HodgeBounds
open scoped Polynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {U₀ : Universal G g} {U : ScalarOpen U₀.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} (σ : k →+* ℂ) (b : Option Bool → H.ring)

/-- The finite request is made even before choosing the eventual
lifted base and its map out of the original spread. -/
theorem chart_request :
    ∃ s : Set H.ring, s.Finite ∧ Set.range b ⊆ s ∧
      ∀ {E A : Type} [CommRing E] [CommRing A] (base : H.ring →+* E) (incl : A →+* E),
        (ℚ →+* A) → (∀ a ∈ s, base a ∈ Set.range incl) →
        DenseRange (fun w : available base incl => fun x : H.Fibre => σ (x w.val)) := by
  obtain ⟨s, fin, use⟩ := H.extra_vertices σ
  exact ⟨s ∪ Set.range b, fin.union (Set.finite_range _), Set.subset_union_right,
    fun base incl rat h => use base incl rat (fun a ha => h a (.inl ha))⟩

variable {Q : Type} [Finite Q] (hole : Q → H.ring) (q₀ : Q)
    (sep : ∀ x : H.Fibre, ∀ e q, e ≠ none ∨ q ≠ q₀ → x (b e) ≠ x (hole q))
    {O : OriginChart G} (r₀ : U₀.family.Normalized O) {ι : Type} (z₀ : ι → O.R)
    {E R : Type} [CommRing E] [CommRing R] {d : ℕ}
    {f : MvPolynomial (Fin d) k →+* E} {A : RationalChart f}
    {p : E[X] →+* R} {q : R →+* E} (D : MovingChart A p q) (base : H.ring →+* E)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T : H.Fibre → Type} [∀ j, TopologicalSpace (T j)] {P : ∀ j, MarkedLines (T j)}
    {B : ∀ j, MarkedBlock (P j) I} {y : ∀ j, (P j).Y}
    (a : ∀ j, PathDesign (B j).gen (y j))

/-- Every name, including the cusp, reads the chosen function under
the original map to the lifted base. No inverse to that map is used. -/
theorem chart_tour
    (extra : ∀ h ∈ (chart_request σ b).choose, base h ∈ Set.range A.incl)
    (hz : Algebra.adjoin k (Set.range z₀) = ⊤)
    (start : ∀ j : H.Fibre, (P j).z (y j) = σ (j (b (some false))))
    (aux : ∀ j : H.Fibre, (P j).aux ((P j).base (y j)) = σ (j (b (some true)))) :
    ∃ (u : SelectedTour b hole q₀ sep σ r₀ z₀ (B := B) a)
      (lift : Vertex I u.m → A.R), ∀ j,
      A.incl (lift j) = base (u.R.w j) ∧
      D.toSpread (D.ψ (Polynomial.C (lift j))) = base (u.R.w j) := by
  obtain ⟨-, fixed, dense⟩ := (chart_request σ b).choose_spec
  have approx := dense base A.incl (A.chart.comp MvPolynomial.C) extra
  obtain ⟨u, hu⟩ := select_inside b hole q₀ sep σ r₀ z₀ (B := B) a hz start aux
    (available base A.incl) approx (fun e => extra _ (fixed ⟨e, rfl⟩))
  have lifts (j) : ∃ x, A.incl x = base (u.R.w j) := hu j
  choose lift he using lifts
  exact ⟨u, lift, fun j => ⟨he j, by rw [D.toSpread_ψ, Polynomial.eval_C, he]⟩⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
