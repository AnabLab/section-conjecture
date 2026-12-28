import SectionConjecture.LogBound.SeedEstimates.ChartTour

/-!
# The same ordered columns on the interpolated chart

Trmark 155–220. Each central lift may have its own paths, but the
reserved positions refer to one list of names. Retain the determinant
budget fixed before the chart, even on the perturbed fibres.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open Vertical AV TorusCharts MarkedCharts PeriodBounds HodgeBounds
open scoped Polynomial

section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {U₀ : Universal G g} {U : ScalarOpen U₀.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} (σ : k →+* ℂ) (b : Option Bool → H.ring)

variable {Q : Type} [Finite Q] (hole : Q → H.ring) (q₀ : Q)
    (sep : ∀ x : H.Fibre, ∀ e q, e ≠ none ∨ q ≠ q₀ → x (b e) ≠ x (hole q))
    {O : OriginChart G} (r₀ : U₀.family.Normalized O) {ι : Type} (z₀ : ι → O.R)
    {E R : Type} [CommRing E] [CommRing R] {d : ℕ}
    {f : MvPolynomial (Fin d) k →+* E} {A : RationalChart f}
    {p : E[X] →+* R} {q : R →+* E} (D : MovingChart A p q) (base : H.ring →+* E)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    (B : MarkedBlock P I) (name : I → B.gen.Name)

/-- Interpolation keeps the names and the matrix of each path design.
All lifts use one excursion order and one list of sections. -/
theorem named_tour {det bound : ℕ}
    (design : ∀ y : P.Y, ∃ a : PathDesign B.gen y,
      a.name = name ∧ a.mat.det.natAbs = det ∧ a.mat.det.natAbs ≤ bound)
    (extra : ∀ h ∈ (chart_request σ b).choose, base h ∈ Set.range A.incl)
    (hz : Algebra.adjoin k (Set.range z₀) = ⊤)
    (y : H.Fibre → P.Y)
    (start : ∀ j : H.Fibre, P.z (y j) = σ (j (b (some false))))
    (aux : ∀ j : H.Fibre, P.aux (P.base (y j)) = σ (j (b (some true)))) :
    ∃ (a : ∀ j, PathDesign B.gen (y j))
      (u : SelectedTour b hole q₀ sep σ r₀ z₀ (B := fun _ => B) (y := y) a)
      (lift : Vertex I u.m → A.R),
      (∀ j, (routes (a j) u.m).name = name) ∧
      (∀ j, (routes (a j) u.m).mat.det.natAbs = det) ∧
      (∀ j, (routes (a j) u.m).mat.det.natAbs ≤ bound) ∧
      ∀ j, A.incl (lift j) = base (u.R.w j) ∧
        D.toSpread (D.ψ (Polynomial.C (lift j))) = base (u.R.w j) := by
  choose a ha using fun j => design (y j)
  obtain ⟨u, lift, hl⟩ := chart_tour σ b hole q₀ sep r₀ z₀ D base
    (T := fun _ => T) (P := fun _ => P) (B := fun _ => B) (y := y) a extra hz start aux
  exact ⟨a, u, lift, fun j => (ha j).1, fun j => (ha j).2.1, fun j => (ha j).2.2, hl⟩

end

open OAI.AlgebraicGeometry.ZilberPink Transport ShearCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates

variable {I J : Type} [Fintype I] [DecidableEq I] {T : J → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) I} {Z : J → Type}
    {c : ∀ j, ShearRoutes (B j).gen (Z j)} {n : ℕ}
    {o : ∀ j, ExcursionOrder (fun i => ((c j).line i).n) n}
    {S : Bottom} {X : Type} {loc : ∀ j, T j → S.A →+* ℂ} {V : ∀ j, Set (T j)}
    {t : ∀ j, X × ℂ → T j} {N : J → Set (X × ℂ)}
    {centre : Fin (n + 1) → S.A} {pos : I ↪ Fin n} {f₀ : ∀ j, Z j → S.A}
    {Ddet bound : ℕ} {D r : ℝ} {q : X × ℂ} {b : S.A →+* ℂ}

/-- The neighbourhood construction may output an auxiliary bound.
Read the prescribed one directly on the same routes at their original index. -/
theorem AtFoot.det_le (h : AtFoot (B := B) c o loc V t N centre pos f₀ Ddet D r q b)
    (cap : ∀ j, (c j).mat.det.natAbs ≤ bound) :
    AtFoot (B := B) c o loc V t N centre pos f₀ bound D r q b := by
  obtain ⟨j, y, f, u, near, atBase, eq, read, order, same, stops, holes, visits, mem⟩ := h
  exact ⟨j, y, f, u, near, atBase, eq, read, order, same,
    { stops with det := cap j }, holes, visits, mem⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
