import SectionConjecture.LogBound.CurveAnchor.FreeUnit
import SectionConjecture.LogBound.CurveAnchor.Strict
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# One product edge for varying tangent units

In the link condition of Jacobi's projection criterion the transverse
parameter can be multiplied by any unit specializing to one. Adjoin a
free unit on the bank, use the product parameter, and lift the marking
of the projection through the required source marking.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor

open Polynomial
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

private theorem geometric (Y : AffineChart E) (F : Type) [Field F] [Algebra E F] :
    IsDomain (Y.A[X] ⊗[E] F) := by
  have : IsDomain (F ⊗[E] Y.A) :=
    (Algebra.TensorProduct.comm E F Y.A).toRingEquiv.isDomain_iff.mpr (Y.geometric F)
  let e : (Y.A[X] ⊗[E] F) ≃ₐ[E] (F ⊗[E] Y.A)[X] :=
    (Algebra.TensorProduct.comm E _ _).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[E] F) (polyEquivTensor E Y.A)).trans
    ((Algebra.TensorProduct.assoc E E E F Y.A (Polynomial E)).symm.trans
      (polyEquivTensor E (F ⊗[E] Y.A)).symm))
  exact e.toRingEquiv.isDomain_iff.mpr inferInstance

/-- The relative affine line with the extra variable based at one. -/
def lineOver (Y : AffineChart E) : AffineChart E where
  A := Y.A[X]
  smooth := by
    have : Algebra.Smooth Y.A Y.A[X] := .of_equiv (MvPolynomial.uniqueAlgEquiv Y.A Unit)
    exact Algebra.Smooth.comp E Y.A Y.A[X]
  geometric := geometric Y
  a := {
    toRingHom := eval₂RingHom Y.a.toRingHom 1
    commutes' := fun r => by
      change eval₂RingHom _ _ (C (algebraMap E Y.A r)) = _
      simp
  }

/-- A product with a free invertible coordinate, with face at δ = 1
and punctured part at tδ ≠ 0. -/
structure Multiplier {Y : AffineChart E} (t : Y.A) (D : Hall) (s : Y.A →+* D.A) where
  B : AffineChart E
  i : Hom B.H Y.H
  δ : B.A
  free : FreeUnit i.ψ δ
  r : B.A →+* D.A
  face : r.comp i.ψ = s
  one : r δ = 1
  star : B.Away (i.ψ t * δ)

namespace Multiplier

variable {Y : AffineChart E} {t : Y.A} {D : Hall} {s : Y.A →+* D.A}

/-- Construct the product by adjoining one variable and inverting it. -/
theorem exists_of_ne (ht : t ≠ 0) (s : Y.A →+* D.A) :
    Nonempty (Multiplier t D s) := by
  obtain ⟨b⟩ := AffineChart.away (X := lineOver Y) (t := (X : Y.A[X])) X_ne_zero
  let i : Hom b.U.H Y.H := {
    ψ := b.loc.ψ.comp C
    le := le_rfl
    comm := fun a => b.loc.comm a
  }
  let δ := b.loc.ψ X
  have h : FreeUnit i.ψ δ := FreeUnit.away b.loc.ψ b.inlet.away
  obtain ⟨r, hr, r1⟩ := h.lift s 1 isUnit_one
  obtain ⟨e, he, _⟩ := h.lift (RingHom.id _) 1 isUnit_one
  have hi : i.ψ t ≠ 0 := fun eq => ht (by
    simpa [eq] using (RingHom.congr_fun he t).symm)
  obtain ⟨o⟩ := AffineChart.away (X := b.U) (mul_ne_zero hi h.unit.ne_zero)
  exact ⟨⟨b.U, i, δ, h, r, hr, r1, o⟩⟩

variable (M : Multiplier t D s) (ht : (eval₂RingHom (algebraMap ℚ Y.A) t).Smooth)
    (h0 : s t = 0)

/-- The smooth parameter is the product. The added coordinate is one on the face. -/
def edge : Edge D.A M.star.U.A where
  A := M.B.A
  t := M.i.ψ t * M.δ
  base := M.r
  loc := M.star.loc.ψ
  smooth := M.free.smooth ht
  zero := by
    rw [map_mul, ← RingHom.comp_apply, M.face, h0, zero_mul]
  away := M.star.inlet.away
  conn := inferInstanceAs (ConnectedSpace (PrimeSpectrum M.star.U.H.A))

private lemma passAway {U : Hall} (b : Y.Away t)
    (g : Hom U Y.H) (hu : IsUnit (g.ψ t)) :
    ∃ p : Pass U b.U.H, p.ψ.comp b.loc.ψ = g.ψ := by
  let := b.loc.ψ.toAlgebra
  have := b.inlet.away
  let h : b.U.A →+* U.A := IsLocalization.Away.lift t hu
  have hh : h.comp b.loc.ψ = g.ψ := IsLocalization.Away.lift_comp t hu
  let k : Hom U b.U.H := {
    ψ := h
    le := g.le
    comm := fun e => by
      have he : b.loc.ψ (algebraMap E Y.A e) = algebraMap E b.U.A e := b.loc.comm e
      rw [← he, ← RingHom.comp_apply, hh]
      exact g.comm e
  }
  obtain ⟨p, hp⟩ := k.exists_pass
  exact ⟨p, by rw [hp]; exact hh⟩

/-- Projection of the punctured product onto the old punctured open. -/
theorem projection (b : Y.Away t) :
    ∃ p : Pass M.star.U.H b.U.H, p.ψ.comp b.loc.ψ = M.star.loc.ψ.comp M.i.ψ := by
  apply passAway b (M.i.comp M.star.loc)
  let := M.star.loc.ψ.toAlgebra
  have := M.star.inlet.away
  exact IsLocalization.Away.isUnit_of_dvd (M.i.ψ t * M.δ) (dvd_mul_right ..)

variable {H U : Hall} {e : Edge H.A U.A}

/-- Every multiplying unit as in the projection criterion gives a strict square.
It sends the extra coordinate to that unit and retains the old ambient map. -/
theorem strict (b : Y.Away t) (f : Pass U b.U.H) (g : Hom H D) (a : Y.A →+* e.A)
    (onOpen : f.ψ.comp b.loc.ψ = e.loc.comp a)
    (onFace : g.ψ.comp s = e.base.comp a)
    (d : e.A) (unit : IsUnit d) (one : e.base d = 1) (coord : e.t = a t * d) :
    ∃ (p : Pass U M.star.U.H) (q : e.Square (M.edge ht h0)),
      q.e = 1 ∧ q.face = g.ψ ∧ q.openMap = p.ψ ∧
      q.ambient.comp M.i.ψ = a ∧ q.ambient M.δ = d := by
  obtain ⟨F, hF, hd⟩ := M.free.lift a d unit
  have Ht : F (M.i.ψ t * M.δ) = e.t := by
    rw [map_mul, ← RingHom.comp_apply, hF, hd, coord]
  have Hs : g.ψ.comp M.r = e.base.comp F := by
    apply M.free.ext
    · rw [RingHom.comp_assoc, M.face, RingHom.comp_assoc, hF, onFace]
    · rw [RingHom.comp_apply, M.one, map_one, RingHom.comp_apply, hd, one]
  let k : Hom U M.B.H := {
    ψ := e.loc.comp F
    le := f.le
    comm := fun c => by
      have hc : M.i.ψ (algebraMap E Y.A c) = algebraMap E M.B.A c := M.i.comm c
      have hb : b.loc.ψ (algebraMap E Y.A c) = algebraMap E b.U.A c := b.loc.comm c
      rw [← hc, ← RingHom.comp_apply, RingHom.comp_assoc, hF, ← onOpen,
        RingHom.comp_apply, hb]
      exact f.comm c
  }
  obtain ⟨p, hp⟩ := passAway M.star k (by
    change IsUnit (e.loc (F _))
    rw [Ht]
    let := e.loc.toAlgebra
    have := e.away
    exact IsLocalization.Away.algebraMap_isUnit e.t)
  let q : e.Square (M.edge ht h0) := {
    ambient := F
    face := g.ψ
    openMap := p.ψ
    pos := Nat.zero_lt_one
    power := by rw [pow_one]; exact Ht
    onFace := Hs
    onOpen := hp
  }
  exact ⟨p, q, rfl, rfl, rfl, hF, hd⟩

/-- Choose the marking of the projection through the prescribed
marking on the source open. This gives equality of passes. -/
theorem through (b : Y.Away t) (f : Pass U b.U.H) (a : Y.A →+* e.A)
    (onOpen : f.ψ.comp b.loc.ψ = e.loc.comp a)
    (p : Pass U M.star.U.H) (q : e.Square (M.edge ht h0))
    (po : q.openMap = p.ψ) (qa : q.ambient.comp M.i.ψ = a) :
    ∃ l : Pass M.star.U.H b.U.H, l.ψ.comp b.loc.ψ = M.star.loc.ψ.comp M.i.ψ ∧
      l.comp p = f := by
  obtain ⟨l, hl⟩ := M.projection b
  have h : l.toHom.comp p.toHom = f.toHom := by
    apply Hom.ext
    apply b.surj
    change (p.ψ.comp l.ψ).comp b.loc.ψ = _
    rw [RingHom.comp_assoc, hl, ← RingHom.comp_assoc, ← po]
    have ho : q.openMap.comp M.star.loc.ψ = e.loc.comp q.ambient := q.onOpen
    rw [ho, onOpen]
    exact congrArg e.loc.comp qa
  obtain ⟨l', hh, he⟩ := l.toHom.through (p.lift U.zero) (f.lift U.zero) (by
    rw [p.loc_lift, f.loc_lift]
    exact congrArg (fun g => g.pt (U.loc U.zero)) h)
  exact ⟨l', by rw [hh]; exact hl, Pass.eq (by rw [Pass.comp_toHom, hh, h]) U.zero he⟩


open FlagGeneration.CurveDetection Coefficients

variable [Current] {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- To produce the link for an arbitrary edge it suffices to produce
it on the single product edge, for the given face map and every
marking of the projection to the original punctured chart. -/
theorem link (b : Y.Away t) (L : Coeff b.U.H n) (V : Panel 2 H m)
    (f : Pass U b.U.H) (g : Hom H D) (a : Y.A →+* e.A)
    (onOpen : f.ψ.comp b.loc.ψ = e.loc.comp a)
    (onFace : g.ψ.comp s = e.base.comp a)
    (d : e.A) (unit : IsUnit d) (one : e.base d = 1) (coord : e.t = a t * d)
    (universal : ∀ l : Pass M.star.U.H b.U.H,
      l.ψ.comp b.loc.ψ = M.star.loc.ψ.comp M.i.ψ →
      Nonempty (Link (M.edge ht h0) (L.pull l) g V)) :
    Nonempty (Link e (L.pull f) (Hom.id H) V) := by
  obtain ⟨p, q, hs, hf, ho, ha, _⟩ :=
    M.strict ht h0 b f g a onOpen onFace d unit one coord
  obtain ⟨l, hl, rfl⟩ := M.through ht h0 b f a onOpen p q ho ha
  obtain ⟨k⟩ := universal l hl
  exact ⟨(⟨q, hs, hf, ho⟩ : Strict e (M.edge ht h0) g p).link L V l k⟩

end Multiplier
end SectionConjecture.LogBound.CurveAnchor
