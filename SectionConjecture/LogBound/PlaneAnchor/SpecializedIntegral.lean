/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.ChartIntegral

/-! # Specializing a normalized plane form

Carry both coordinate relations and the numerator from the original
parameter ring to the chart on which the integral is taken.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Geo LogFam LogSch

variable {H : Hall} {V : SchFT H.A} {Y : SchFT ℂ} {s : H.Mark}
  (c : SFT.Cart (Sp.map (H.eval s)) Y V)

private def specializePiece (w : (rd (Sp.adj V.π)).cdga.Piece 1) :
    (rd (Sp.adj Y.π)).cdga.Piece 1 :=
  (((ofSFT _).map (c.iso (V.cart (Sp.map (H.eval s)))).hom).globalAllows.pieceMap 1)
    ((((naiveCart (H.eval s)).app V).globalAllows.pieceMap 1) w)

private lemma specializePiece_smul (p : Γ(V.X, ⊤)) (w : (rd (Sp.adj V.π)).cdga.Piece 1) :
    specializePiece c (p • w) = c.hom.appTop.hom p • specializePiece c w := by
  unfold specializePiece
  erw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
  congr 1
  change (c.iso (V.cart (Sp.map (H.eval s)))).hom.hom.appTop
    ((V.cart (Sp.map (H.eval s))).hom.appTop p) =
    c.hom.appTop p
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, SFT.Cart.iso_hom]

private lemma specializePiece_dx (x : Γ(V.X, ⊤)) :
    specializePiece c ((rd (Sp.adj V.π)).dx₁ x) =
      (rd (Sp.adj Y.π)).dx₁ (c.hom.appTop.hom x) := by
  unfold specializePiece
  erw [Diff.Allows.pieceMap_dx₁, Diff.Allows.pieceMap_dx₁]
  congr 1
  change (c.iso (V.cart (Sp.map (H.eval s)))).hom.hom.appTop
    ((V.cart (Sp.map (H.eval s))).hom.appTop x) =
    c.hom.appTop x
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, SFT.Cart.iso_hom]

variable {n : Type} [DecidableEq n] {X : Cell (SchFT H.A)}
  {j : Cell.single V ⟶ X} {m : Marking H n X 1} {C : Cycles j m}

/-- Carry one generator and both of its coordinate identities to the fibre.
The same generator is used for the chosen loops and the projected paths. -/
theorem generator_of_ring [Smooth V.π] (hd : ∀ x, V.π.rdim x = 1)
    (F : Fibre j m C s) (c : SFT.Cart (Sp.map (H.eval s)) F.Y V)
    (hv : F.v = Cell.Along.singleCart c)
    (x y p q : Γ(V.X, ⊤)) (A : n → Γ(V.X, ⊤))
    (w : (rd (Sp.adj V.π)).cdga.Piece 1) (hx : (rd (Sp.adj V.π)).dx₁ x = p • w)
    (hy : (rd (Sp.adj V.π)).dx₁ y = q • w) (l : n) :
    let f := c.hom.appTop.hom
    let D := (rd (Sp.adj F.Y.π)).dx₁
    ∃ u : (rd (Sp.adj F.Y.π)).cdga.Piece 1,
      D (f x) = f p • u ∧ D (f y) = f q • u ∧
      ((Column.ofRing V hd (fun k => A k • w) l).specialize F).ω =
        (toNΓ F.Y).f 1 (f (A l) • u) := by
  dsimp only
  refine ⟨specializePiece c w, ?_, ?_, ?_⟩
  · rw [← specializePiece_dx, hx, specializePiece_smul]
  · rw [← specializePiece_dx, hy, specializePiece_smul]
  · rw [Column.specialize_ofRing V hd _ _ F c hv, ← specializePiece_smul]
    exact map_toNΓ (c.iso (V.cart (Sp.map (H.eval s)))).hom 1
      ((((naiveCart (H.eval s)).app V).globalAllows.pieceMap 1) (A l • w))

/-- Read the normalized polynomial differential on the chosen marked fibre.
The coordinate functions on that fibre are the pullbacks along c itself. -/
theorem value_of_ring [Smooth V.π] (hd : ∀ x, V.π.rdim x = 1)
    (F : Fibre j m C s) (c : SFT.Cart (Sp.map (H.eval s)) F.Y V)
    (hv : F.v = Cell.Along.singleCart c)
    (x y p q : Γ(V.X, ⊤)) (A : n → Γ(V.X, ⊤)) (cop : IsCoprime p q)
    (w : (rd (Sp.adj V.π)).cdga.Piece 1) (hx : (rd (Sp.adj V.π)).dx₁ x = p • w)
    (hy : (rd (Sp.adj V.π)).dx₁ y = q • w) (i l : n) :
    value j m _ C F ((Column.ofRing V hd (fun k => A k • w) l).specialize F) i =
      ∫ t in (0 : ℝ)..1, chartDensity (F.path i) (c.hom.appTop.hom x) (c.hom.appTop.hom y)
        (c.hom.appTop.hom p) (c.hom.appTop.hom q) (c.hom.appTop.hom (A l)) t := by
  obtain ⟨u, ux, uy, eq⟩ := generator_of_ring hd F c hv x y p q A w hx hy l
  exact value_on_charts F _ i _ _ _ _ _ (cop.map c.hom.appTop.hom) u ux uy eq

/-- All entries of the comparison matrix on this fibre, before a basis is known.
One loop family serves all the columns. -/
theorem matrix_of_ring [Smooth V.π] (hd : ∀ x, V.π.rdim x = 1)
    (x y p q : Γ(V.X, ⊤)) (A : n → Γ(V.X, ⊤)) (cop : IsCoprime p q)
    (w : (rd (Sp.adj V.π)).cdga.Piece 1) (hx : (rd (Sp.adj V.π)).dx₁ x = p • w)
    (hy : (rd (Sp.adj V.π)).dx₁ y = q • w)
    (L : ∀ t, GeometricLoop j m t) (z : n → X.HN 1)
    (hz : ∀ k, Cell.pullN 1 j (z k) = Column.ringClass V (A k • w))
    (c : SFT.Cart (Sp.map (H.eval s)) (L s).Y V)
    (hv : (L s).v = Cell.Along.singleCart c) (i l : n) :
    (readingsOfColumns z hz L (Column.ofRing V hd (fun k => A k • w))).matrix j m _ s i l =
      ∫ t in (0 : ℝ)..1, chartDensity ((L s).path i) (c.hom.appTop.hom x)
        (c.hom.appTop.hom y) (c.hom.appTop.hom p) (c.hom.appTop.hom q)
        (c.hom.appTop.hom (A l)) t :=
  value_of_ring hd (GeometricLoop.fibre L s) c hv x y p q A cop w hx hy i l

open Opposite

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

/-- Base change of the normalized generator and its affine cohomology
classes. This works before choosing the number or the indexing of the loops. -/
theorem adjoint_pull {H : Hall} {V : SchFT H.A} [Smooth V.π]
    (hd : ∀ x, V.π.rdim x = 1) {Y : SchFT ℂ} {s : H.Mark}
    (c : SFT.Cart (Sp.map (H.eval s)) Y V)
    (x y p q : Γ(V.X, ⊤)) (w : (rd (Sp.adj V.π)).cdga.Piece 1)
    (hx : (rd (Sp.adj V.π)).dx₁ x = p • w)
    (hy : (rd (Sp.adj V.π)).dx₁ y = q • w) :
    ∃ u : (rd (Sp.adj Y.π)).cdga.Piece 1,
      (rd (Sp.adj Y.π)).dx₁ (c.hom.appTop.hom x) = c.hom.appTop.hom p • u ∧
      (rd (Sp.adj Y.π)).dx₁ (c.hom.appTop.hom y) = c.hom.appTop.hom q • u ∧
      ∀ a : Γ(V.X, ⊤), (Cell.single Y).fromN 1
        ((Cell.Along.singleCart c).pullN 1 (Column.ringClass V (a • w))) =
        Y.formsD 1 (((NΓ ℂ).obj (op Y)).cl
          ((toNΓ Y).f 1 (c.hom.appTop.hom a • u))) := by
  refine ⟨specializePiece c w, ?_, ?_, ?_⟩
  · rw [← specializePiece_dx, hx, specializePiece_smul]
  · rw [← specializePiece_dx, hy, specializePiece_smul]
  · intro a
    let r := Column.ofRing V hd (fun _ : Unit => a • w) ()
    have sq := (Cell.Along.singleCart c).pull_square (NΓbase (H.eval s)) (Nbase (H.eval s))
      (Ninto H.A) (Ninto ℂ) (fun W => congrArg (fun b => Cx.NatX.app b (op W))
        (Ninto_base (H.eval s)).symm)
    have hr : ((Cell.single V).cohNat (Ninto H.A)).H 1
        (((Cell.single V).coh (NΓ H.A)).cl r.form) = Column.ringClass V (a • w) := r.represents
    rw [Cell.Along.pullN_apply, ← hr, Cx.square_H_apply sq.symm,
      ← Cell.fromForms_eq, SFT.fromForms_eq_formsD, Cx.Hom.H_cl _ r.closed,
      Cx.Hom.H_cl _ (r.closed.map _)]
    apply congrArg (Y.formsD 1)
    apply congrArg (((NΓ ℂ).obj (op Y)).cl)
    change (Cell.cohSingleIso (NΓ ℂ) Y).hom.f 1
      (((Cell.Along.singleCart c).pull (NΓbase (H.eval s))).f 1
        ((Cell.cohSingleIso (NΓ H.A) V).inv.f 1 ((toNΓ V).f 1 (a • w)))) = _
    rw [Cx.square_f_apply (Cell.Along.pull_singleCart (NΓbase (H.eval s)) c),
      Cx.iso_inv_hom_apply, ← specializePiece_smul]
    change ((NΓ ℂ).map (c.iso (V.cart (Sp.map (H.eval s)))).hom.op).f 1
      (((NΓbase (H.eval s)).app (op V)).f 1 ((toNΓ V).f 1 (a • w))) = _
    rw [NΓbase_toNΓ]
    exact map_toNΓ (c.iso (V.cart (Sp.map (H.eval s)))).hom 1
      ((((naiveCart (H.eval s)).app V).globalAllows.pieceMap 1) (a • w))

end SectionConjecture.LogBound.PlaneTest
