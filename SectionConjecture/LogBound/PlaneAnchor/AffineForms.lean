/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.LoopFibre
import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareForms
import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
import OAI.NumberTheory.Transcendence.Geo.Log.SecBC
import OAI.NumberTheory.Transcendence.Deep.Leading.DlogD

/-! # Specializing global forms to the loops of a plane curve

A representative over the parameter ring fixes the form on every marked fibre.
The comparison uses pullback of complexes before passing to cohomology.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo

variable {n : Type} [DecidableEq n] {H : Hall} {X U : Cell (SchFT H.A)}
  {j : U ⟶ X} {m : Marking H n X 1} {a : n → U.HN 1}

/-- A closed section of the complex of forms over the base representing a column. -/
structure Column (a : n → U.HN 1) (k : n) where
  form : (U.coh (NΓ H.A)).E 1
  closed : (U.coh (NΓ H.A)).Cycle form
  represents : (U.cohNat (Ninto H.A)).H 1 ((U.coh (NΓ H.A)).cl form) = a k

namespace Column

variable {k : n} {C : Cycles j m} {s : H.Mark}

omit [DecidableEq n] in
/-- For affine cells each class has such a representative. -/
theorem exists_of_affine (ha : ∀ i, IsAffine (U.X i).X) (a : n → U.HN 1) (k : n) :
    Nonempty (Column a k) := by
  obtain ⟨w, hw⟩ := (U.qiso_cohNat_Ninto ha 1).surjective (a k)
  obtain ⟨z, hz, rfl⟩ := (U.coh (NΓ H.A)).cl_surj w
  exact ⟨z, hz, hw⟩

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

/-- The literal pullback of a representative, on the specified affine fibre. -/
def specialize (r : Column a k) (F : Fibre j m C s) : FormAt j m a C F k where
  ω := (Cell.cohSingleIso (NΓ ℂ) F.Y).hom.f 1
    ((F.v.pull (NΓbase (H.eval s))).f 1 r.form)
  closed := (r.closed.map _).map _
  rep := by
    have sq := F.v.pull_square (NΓbase (H.eval s)) (Nbase (H.eval s)) (Ninto H.A)
      (Ninto ℂ) (fun W => congrArg (fun b => Cx.NatX.app b (op W))
        (Ninto_base (H.eval s)).symm)
    rw [Cell.Along.pullN_apply, ← r.represents, Cx.square_H_apply sq.symm,
      ← Cell.fromForms_eq, SFT.fromForms_eq_formsD, Cx.Hom.H_cl _ r.closed,
      Cx.Hom.H_cl _ (r.closed.map _)]

variable (V : SchFT H.A)

/-- The affine class of a ring differential before specialization. -/
def ringClass (w : (LogFam.rd (Sp.adj V.π)).cdga.Piece 1) : (Cell.single V).HN 1 :=
  ((Cell.single V).cohNat (Ninto H.A)).H 1
    (((Cell.single V).coh (NΓ H.A)).cl
      ((Cell.cohSingleIso (NΓ H.A) V).inv.f 1 ((toNΓ V).f 1 w)))

/-- On a smooth curve each ring differential gives a closed representative. -/
def ofRing [Smooth V.π] (hd : ∀ x, V.π.rdim x = 1)
    (w : n → (LogFam.rd (Sp.adj V.π)).cdga.Piece 1) (l : n) :
    Column (fun i => ringClass V (w i)) l where
  form := (Cell.cohSingleIso (NΓ H.A) V).inv.f 1 ((toNΓ V).f 1 (w l))
  closed := by
    apply Cx.Cycle.map
    exact (NΓ_subsingleton_high V (i := 1 + 1) (fun x => by rw [hd]; decide)).allEq _ _
  represents := rfl

variable {j' : Cell.single V ⟶ X} {C' : Cycles j' m}

/-- In a cartesian singleton presentation, the form is the base change of
the *chosen differential*, transported by the indicated fibre isomorphism. -/
theorem specialize_ofRing [Smooth V.π] (hd : ∀ x, V.π.rdim x = 1)
    (w : n → (LogFam.rd (Sp.adj V.π)).cdga.Piece 1) (l : n) (F : Fibre j' m C' s)
    (c : SFT.Cart (Sp.map (H.eval s)) F.Y V) (hv : F.v = Cell.Along.singleCart c) :
    ((ofRing V hd w l).specialize F).ω =
      ((NΓ ℂ).map (c.iso (V.cart (Sp.map (H.eval s)))).hom.op).f 1
        ((toNΓ (V.baseChange (Sp.map (H.eval s)))).f 1
          (((naiveCart (H.eval s)).app V).globalAllows.pieceMap 1 (w l))) := by
  change (Cell.cohSingleIso (NΓ ℂ) F.Y).hom.f 1
    ((F.v.pull (NΓbase (H.eval s))).f 1
      ((Cell.cohSingleIso (NΓ H.A) V).inv.f 1 ((toNΓ V).f 1 (w l)))) = _
  rw [hv, Cx.square_f_apply (Cell.Along.pull_singleCart (NΓbase (H.eval s)) c),
    Cx.iso_inv_hom_apply, ← NΓbase_toNΓ]
  rfl

end Column

/-- Use one loop family and one collection of global forms for every entry.
The lifts need only restrict to the given columns. -/
def readingsOfColumns (z : n → X.HN 1) (hz : ∀ i, Cell.pullN 1 j (z i) = a i)
    (L : ∀ s, GeometricLoop j m s) (r : ∀ k, Column a k) : Readings j m a where
  lift := z
  restrict := hz
  cycles := GeometricLoop.cycles L
  fib := GeometricLoop.fibre L
  forms s k := (r k).specialize (GeometricLoop.fibre L s)

end SectionConjecture.LogBound.PlaneTest
