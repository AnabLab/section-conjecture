import SectionConjecture.LogBound.SeedEstimates.SelectedTour
import SectionConjecture.LogBound.TorusCharts.ListedHoles
import SectionConjecture.LogBound.TraceCharts.SelectedMarkings

/-!
# The actual algebraic route of the interpolated traversal

Trmark 163–220. The auxiliary section and the displacement-one stop
coincide. Every vertex except the cusp is ordinary. In particular all
interior increments vanish, even on repeated visits.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open Vertical AV TorusCharts PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Transport MarkedCharts TraceCharts

variable {I : Type} {m n : ℕ}

theorem word_interior (o : ExcursionOrder (fun _ : I => m + 2) n)
    (i : Fin (n + 1)) (nz : i ≠ 0) (last : i ≠ Fin.last n) : word o i ≠ cusp := by
  rw [word, ite_eq_right (not_or.mpr ⟨nz, last⟩)]
  rcases o.atStep i with _ | ⟨j, v⟩
  · simp [ExcursionOrder.read, origin, cusp]
  · rw [ExcursionOrder.read, label_eq]
    split_ifs <;> simp [origin, tip, cusp]

variable {k : Type} [Field k] {G : AbVar k} {g N : ℕ} {U₀ : Universal G g}
    {U : ScalarOpen U₀.family} {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {S : Bottom} {W : Coords S}

/-- The three fixed entries, as functions on the original spread. -/
def endpoints (R : Type) [CommRing R] : Option Bool → R
  | none => 0
  | some _ => 1

theorem separated_stops (φ : S.A →+* H.ring) (zero : S.c = 0)
    (aux : S.C.aux = 1) (hc : S.c ∈ S.C.holes) :
    ∀ x : H.Fibre, ∀ e (i : S.C.holes), e ≠ none ∨ i ≠ ⟨S.c, hc⟩ →
      x (endpoints H.ring e) ≠ x (φ i) := by
  rintro x (_ | v) i ne
  · have hi : S.c ≠ i.val :=
      fun eq => ne.elim (fun h => h rfl) (fun h => h (Subtype.ext eq.symm))
    have sep := ((S.C.sep _ hc _ i.property hi).map (x.toRingHom.comp φ)).ne_zero
    rw [map_sub, zero, map_zero] at sep
    rw [endpoints, map_zero]
    exact sub_ne_zero.mp sep
  · have clear := ((S.C.clear _ i.property).map (x.toRingHom.comp φ)).ne_zero
    rw [map_sub, aux, map_one] at clear
    rw [endpoints, map_one]
    exact sub_ne_zero.mp clear

variable {Q : Type} [Fintype I] [DecidableEq I] {b : Option Bool → H.ring}
    {hole : Q → H.ring} {q₀ : Q}
    {sep : ∀ x : H.Fibre, ∀ e q, e ≠ none ∨ q ≠ q₀ → x (b e) ≠ x (hole q)}
    {σ : k →+* ℂ} {O : OriginChart G} {r₀ : U₀.family.Normalized O}
    {ι : Type} {z₀ : ι → O.R}
    {T : H.Fibre → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) I}
    {y : ∀ j, (P j).Y} {a : ∀ j, PathDesign (B j).gen (y j)}
    (u : SelectedTour b hole q₀ sep σ r₀ z₀ (B := B) a)

namespace SelectedTour

/-- Lift the interpolated vertex functions to the bottom of the
actual spread, with no new choice of puncture tests. -/
def onSpread (present : Nonempty H.Fibre) (φ : S.A →+* H.ring) (axis : φ (W.u 0) = 0)
    (centre : Vertex I u.m → S.A) (eq : ∀ j, φ (centre j) = u.R.w j)
    (start : centre cusp = S.c)
    (list : ∀ i ∈ S.C.holes, ∃ q, hole q = φ i ∧ (q = q₀ → i = S.c)) :
    OverSpread S W u.R where
  toSpread := φ
  sigma := axis
  centre := centre
  centre_eq := eq
  vertex j := by
    by_cases h : j = cusp
    · exact .inl (h ▸ start)
    refine .inr fun hi => ?_
    obtain ⟨q, hq, _⟩ := list _ hi
    exact u.R.ne_of_listed present ⟨⟨(j, q), Or.inl h⟩, rfl⟩ ((eq j).symm.trans hq.symm)
  avoid j i hi ne := by
    obtain ⟨q, hq, avoid⟩ := list _ hi
    have h : j ≠ cusp ∨ q ≠ q₀ := or_iff_not_imp_left.mpr fun hj hq =>
      ne ((avoid hq).trans (by rw [not_not.mp hj, start]))
    exact ⟨⟨(j, q), h⟩, congrArg (Prod.mk j) hq⟩

variable (X : OverSpread S W u.R)

/-- A repeated visit at a middle index is still ordinary. The argument
uses the puncture test at the cusp on the original cover. -/
theorem middle_clear (present : Nonempty H.Fibre)
    (start : X.centre cusp = S.c) (zero : hole q₀ = b none)
    (i : Fin (u.n + 1)) (nz : i ≠ 0) (last : i ≠ Fin.last u.n) :
    X.centre (word u.order i) ∉ S.C.holes := by
  intro hi
  have eq := X.centre_eq_cusp _ hi
  have listed : u.R.w (word u.order i) ≠ hole q₀ :=
    u.R.ne_of_listed present ⟨⟨(word u.order i, q₀), .inl (word_interior u.order i nz last)⟩, rfl⟩
  exact listed (by rw [← X.centre_eq, eq, ← start, X.centre_eq, cusp, u.fixed, zero])

open scoped Classical

local notation "run₀" => X.route (word u.order) (fun _ => Equiv.refl Unit)

theorem traversal (present : Nonempty H.Fibre)
    (start : X.centre cusp = S.c) (zero : hole q₀ = b none)
    (endpt : X.centre tip = S.C.aux) (hc : S.c ∈ S.C.holes) :
    (run₀).centre 0 = S.c ∧ (run₀).arc 0 = Polynomial.X ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last u.n → (run₀).arc i = 0) ∧
      (∀ j, (run₀).centre (u.order.pos j).succ = S.C.aux) ∧
      (∀ j, (run₀).arc (u.order.pos j).succ = 0) ∧
      ∀ (M : MarkedChart S) (g : Vertex I u.m → M.G) (hr : (run₀).Fit M),
        (X.selected g _ _ hr (Fin.last u.n)).1 = (X.selected g _ _ hr 0).1 := by
  have aux : S.C.aux ∉ S.C.holes := by
    intro hi
    have h := ((S.C.clear _ hi).map (present.some.toRingHom.comp X.toSpread)).ne_zero
    exact h (by rw [sub_self, map_zero])
  have init := (congrArg X.centre (word_start u.order)).trans start
  refine ⟨init, ite_eq_left (init.symm ▸ hc), ?_, ?_, ?_, ?_⟩
  · intro i nz last
    simp [OverSpread.route, u.middle_clear X present start zero i nz last]
  · intro j
    simp [OverSpread.route, word_tip, endpt]
  · intro j
    simp [OverSpread.route, word_tip, endpt, aux]
  · intro M g hr
    exact X.selected_same g hr hr ((word_end u.order).trans (word_start u.order).symm)

end SelectedTour

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
