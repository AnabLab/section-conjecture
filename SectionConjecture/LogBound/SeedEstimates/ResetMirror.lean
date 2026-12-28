import SectionConjecture.LogBound.SeedEstimates.IssuedReading

/-!
# Central and observed input registers

Trmark 298–318 and trwindow 92–116. The page relabelling moves the
central register to the observed one. Use its inverse transpose on the
wire, leaving the two charts in the issued coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5.FrameReset

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Arena Grid Nonstandard Wire Wire.Register ValuedLattice
open scoped Grid Alphabet

attribute [local instance] Arena.Facts.holds

/-- Every change on the packed inputs is mirrored by a change of wire. -/
theorem input_mirror : ∀ᵂ M, ∀ {U : Wire} (e : Relabel U U),
    ∃ f : Hom U U, e.Mirrors f := by
  eventually M =>
  unfold Relabel.Mirrors
  transfer
  intro U e
  exact (U.trEquiv U).surjective e.symm.toAddMonoidHom

/-- Read every live observation from the corresponding central input. -/
theorem input_live : ∀ᵂ M, ∀ [Arith M] [RelabelKit M] [ExactWireKit M]
    {U : Wire} {a : ★ Arena} {ρ : ★ℝ} {t : Temp} (r : RegisterModel ρ a t)
    (e : Relabel U U) (f : Hom U U) (x y : U.Register a),
    e.Mirrors f → e.play x = y → Live ρ t y →
      Live ρ t x ∧ push f (r.obj x) = r.obj y := by
  eventually M =>
  intro _ _ _ U a ρ t r e f x y h he live
  let e' : Relabel U U := ☆(e.symm)
  obtain ⟨g, hg⟩ := ‡input_mirror e'
  have eq : e'.play y = x := by
    rw [← he]
    unfold Relabel.play e'
    transfer +merge
    rw [← run_seq]
    change run (e.toEquiv.trans e.toEquiv.symm) x = x
    rw [Equiv.self_trans_symm e.toEquiv, run_id]
  have lx := live.play hg
  rw [eq] at lx
  refine ⟨lx, ?_⟩
  rw [← he]
  exact ((r.rep_obj lx).play h).obj.symm

end SectionConjecture.LogBound.SeedEstimates.M5.FrameReset
