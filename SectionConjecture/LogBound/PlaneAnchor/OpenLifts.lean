/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.PlaneDifferential
import OAI.NumberTheory.Transcendence.Geo.Deligne.Zariski

/-! # Lifting the affine columns past infinity

Use a second open and a regular differential there. The representatives
can differ by an exact form on the overlap. The complete-curve classes
are obtained over the parameter ring itself, before any basis test.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open CategoryTheory AlgebraicGeometry Opposite
open OAI.NumberTheory.Transcendence Geo LogFam

variable {R : Type} [CommRing R] {X V U W : SchFT R}
  {j : V ⟶ X} {k : U ⟶ X} {a : W ⟶ V} {b : W ⟶ U}

/-- The middle exactness statement on the same single cells as the columns. -/
theorem lift_on_cover [TopSite.LocalSlice.{0,0}]
    (e : IsOpenExcision j.hom k.hom) (h : IsPullback a.hom b.hom j.hom k.hom)
    (x : (Cell.single V).HN 1) (y : (Cell.single U).HN 1)
    (agree : Cell.pullN 1 (Cell.singleMap a) x = Cell.pullN 1 (Cell.singleMap b) y) :
    ∃ z : (Cell.single X).HN 1, Cell.pullN 1 (Cell.singleMap j) z = x ∧
      Cell.pullN 1 (Cell.singleMap k) z = y := by
  let F := N R
  have eq : (F.map a.op).H 1 ((Cell.cohSingleIso F V).hom.H 1 x) =
      (F.map b.op).H 1 ((Cell.cohSingleIso F U).hom.H 1 y) := by
    rw [← Cx.square_H_apply (Cell.cohSingleIso_naturality F a),
      ← Cx.square_H_apply (Cell.cohSingleIso_naturality F b)]
    exact congrArg ((Cell.cohSingleIso F W).hom.H 1) agree
  have square : Cx.IsCart (F.map j.op) (F.map k.op) (F.map a.op) (F.map b.op) :=
    (openMV_N (K := R)).square (i := j) (f := k) (a := a) (b := b) e h
  obtain ⟨v, hv, hu⟩ := (square.mid_exact (i := 1) ((Cell.cohSingleIso F V).hom.H 1 x)
    ((Cell.cohSingleIso F U).hom.H 1 y)).mp eq
  obtain ⟨z, rfl⟩ := (Cx.iso_qiso (Cell.cohSingleIso F X) 1).surjective v
  refine ⟨z, ?_, ?_⟩
  · apply (Cx.iso_qiso (Cell.cohSingleIso F V) 1).injective
    exact (Cx.square_H_apply (Cell.cohSingleIso_naturality F j) z).trans hv
  · apply (Cx.iso_qiso (Cell.cohSingleIso F U) 1).injective
    exact (Cx.square_H_apply (Cell.cohSingleIso_naturality F k) z).trans hu

open PeriodBounds MarkedSystems GeometricFamilies LogSch

namespace Column

variable {H : Hall} {V W : SchFT H.A}

/-- Pullback of a ring differential on the overlap. -/
def restrictForm (a : W ⟶ V) (w : (rd (Sp.adj V.π)).cdga.Piece 1) :
    (rd (Sp.adj W.π)).cdga.Piece 1 :=
  (((ofSFT _).map a).globalAllows.pieceMap 1) w

private theorem form_closed [Smooth V.π] (d : ∀ x, V.π.rdim x = 1)
    (w : (rd (Sp.adj V.π)).cdga.Piece 1) :
    ((Cell.single V).coh (NΓ H.A)).Cycle
      ((Cell.cohSingleIso (NΓ H.A) V).inv.f 1 ((toNΓ V).f 1 w)) := by
  apply Cx.Cycle.map
  exact (NΓ_subsingleton_high V (i := 1 + 1) (fun x => by rw [d]; decide)).allEq _ _

theorem pull_ringClass [Smooth V.π] (d : ∀ x, V.π.rdim x = 1) (a : W ⟶ V)
    (w : (rd (Sp.adj V.π)).cdga.Piece 1) :
    Cell.pullN 1 (Cell.singleMap a) (ringClass V w) = ringClass W (restrictForm a w) := by
  let F := NΓ H.A
  have sq := Cx.square_inv (Cell.cohSingleIso F V) (Cell.cohSingleIso F W)
    (Cell.cohSingleIso_naturality F a).symm
  change (Cell.pull (N H.A) (Cell.singleMap a)).H 1 (ringClass V w) = _
  unfold ringClass
  rw [Cx.square_H_apply (Cell.cohNat_naturality (Ninto H.A) (Cell.singleMap a)),
    Cx.Hom.H_cl _ (form_closed d w), Cx.square_f_apply sq, map_toNΓ]
  rfl

theorem ringClass_eq_of_exact [Smooth V.π] (d : ∀ x, V.π.rdim x = 1)
    (u v : (rd (Sp.adj V.π)).cdga.Piece 1) (f : Γ(V.X, ⊤))
    (h : u - v = (rd (Sp.adj V.π)).dx₁ f) :
    ringClass V u = ringClass V v := by
  have t : ringClass V (u - v) = 0 := by rw [h, ringClass_dx₁]
  unfold ringClass at *
  rw [map_sub, map_sub, Cx.cl_sub (form_closed d u) (form_closed d v), map_sub] at t
  exact sub_eq_zero.mp t

end Column

section Lifts

variable {H : Hall} {X V U W : SchFT H.A}
  {j : V ⟶ X} {k : U ⟶ X} {a : W ⟶ V} {b : W ⟶ U}

/-- Lift an entire prescribed list over the base. A primitive on the overlap
suffices for each column, with no basis hypothesis on the list. -/
theorem lift_columns [TopSite.LocalSlice.{0,0}] [Smooth V.π] [Smooth U.π] [Smooth W.π]
    (e : IsOpenExcision j.hom k.hom) (h : IsPullback a.hom b.hom j.hom k.hom)
    (dV : ∀ x, V.π.rdim x = 1) (dU : ∀ x, U.π.rdim x = 1) (dW : ∀ x, W.π.rdim x = 1)
    {n : Type} (u : n → (rd (Sp.adj V.π)).cdga.Piece 1)
    (v : n → (rd (Sp.adj U.π)).cdga.Piece 1) (f : n → Γ(W.X, ⊤))
    (eq : ∀ i, Column.restrictForm a (u i) - Column.restrictForm b (v i) =
      (rd (Sp.adj W.π)).dx₁ (f i)) :
    ∃ z : n → (Cell.single X).HN 1, (∀ i, Cell.pullN 1 (Cell.singleMap j) (z i) =
      Column.ringClass V (u i)) ∧ ∀ i, Cell.pullN 1 (Cell.singleMap k) (z i) =
      Column.ringClass U (v i) := by
  have agree (i) : Cell.pullN 1 (Cell.singleMap a) (Column.ringClass V (u i)) =
      Cell.pullN 1 (Cell.singleMap b) (Column.ringClass U (v i)) := by
    rw [Column.pull_ringClass dV, Column.pull_ringClass dU]
    exact Column.ringClass_eq_of_exact dW _ _ (f i) (eq i)
  choose z h₁ h₂ using fun i => lift_on_cover (j := j) (k := k) (a := a) (b := b) e h
    (Column.ringClass V (u i)) (Column.ringClass U (v i)) (agree i)
  exact ⟨z, h₁, h₂⟩

end Lifts
end SectionConjecture.LogBound.PlaneTest
