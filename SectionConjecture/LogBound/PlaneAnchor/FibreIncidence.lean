import SectionConjecture.LogBound.PlaneAnchor.CentralForms
import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareForms
import OAI.NumberTheory.Transcendence.Geo.Log.SecInto

/-!
# The signed cone in one complex fibre

A null class gives one primitive on the entire affine curve. Its pullback
by the signed map vanishes before taking cohomology. In particular the
constants at different branches cannot be chosen independently.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems Geo LogFam

namespace SignedForms

variable {L : Cell (SchFT ℂ)} {V : SchFT ℂ} (g : L ⟶ single V)

local notation "dR" => rd (Sp.adj V.π)

/-- A closed global form with zero boundary cochain, trivial in naive cohomology. -/
def Vanishes (ω : (dR).cdga.Piece 1) : Prop :=
  let a := (cohSingleIso (NΓ ℂ) V).inv.f 1 ((toNΓ V).f 1 ω)
  let z := (cohConeIso (NΓ ℂ) g).inv.f 1 (Cx.fiber.mk a 0)
  ((cone g).coh (NΓ ℂ)).Cycle z ∧
    ((cone g).cohNat (Ninto ℂ)).H 1 (((cone g).coh (NΓ ℂ)).cl z) = 0

/-- The signed restriction of a function, in degree zero. -/
def ZeroRows (u : Γ(V.X, ⊤)) : Prop :=
  (pull (NΓ ℂ) g).f 0
    ((cohSingleIso (NΓ ℂ) V).inv.f 0 ((toNΓ V).f 0 ((dR).base u))) = 0

/-- Use qiso_cohNat_Ninto and cl_eq_zero on the affine cone. Apply
cohConeIso to a degree-zero preimage. Its second component lies in
degree minus one on L and vanishes by the degree hypothesis and
nonnegativity of ordinary forms. The two components of its differential
are then du and the signed pullback of u. As in affine_primitive_iff,
use toNΓ_bijective and the degree-zero equivalence of the ring complex. -/
theorem exact_on_cone [IsAffine V.X] (zero : ∀ i, L.deg i = 0)
    (aff : ∀ i, IsAffine (L.X i).X) (ω : (dR).cdga.Piece 1) (h : Vanishes g ω) :
    ∃ u, ZeroRows g u ∧ (dR).dx₁ u = ω := by
  sorry

/-- Apply the universal ordinary derivation to the ring one-form. -/
theorem kaehler {R B : Type} [CommRing R] [CommRing B] (f : R →+* B) (u p q x y : B)
    (h : (rd f).dx₁ u = p • (rd f).dx₁ x + q • (rd f).dx₁ y) :
    letI := f.toAlgebra
    KaehlerDifferential.D R B u =
      p • KaehlerDifferential.D R B x + q • KaehlerDifferential.D R B y := by
  let := f.toAlgebra
  let δ := KaehlerDifferential.D R B
  have hδ : (rd f).IsOrd (RingHom.id B) δ := {
    add := map_add δ
    mul := δ.leibniz
    const := by rintro _ ⟨a, rfl⟩; exact δ.map_algebraMap a
    chain := False.elim }
  let M := hδ.triv.lift.comp (rd f).gen.symm.toLinearMap
  have hM (z : B) : M ((rd f).dx₁ z) = δ z := by
    unfold M
    rw [← Diff.gen_dx, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, hδ.triv.lift_dx]
  simpa only [map_add, map_smul, hM] using congrArg M h

end SignedForms

namespace IncidenceSpread

variable {J : Hall} {I : IncidenceSpread J} {o a B : Type}
  [Fintype o] [Fintype a] [Fintype B] {Y : I.Face o a B}
  (U : AffinePart Y) (s : J.Mark)

/-- All signed rows before specialization, including the last two points. -/
abbrev labels (I : IncidenceSpread J) :=
  ((single I.O).plus (single I.A)).plus (single (SFT.base (Sp J.A)))

/-- Take the signed map to the fibre, keeping the actual base-changed curve. -/
def AffinePart.fibreRows : (labels I).bch (Sp.map (J.eval s)) ⟶
    single (U.V.baseChange (Sp.map (J.eval s))) :=
  (Along.isCart_singleCart (U.V.cart (Sp.map (J.eval s)))).vertLift
    (((labels I).bc (Sp.map (J.eval s))).rcomp U.g)

/-- A smooth projective family over a Hall with a discrete distinguished
fibre has finite fibres everywhere. The complex fibre at zero is compact
and discrete, so it has only finitely many closed points. Every nonempty
relative dimension locus meets it by properness and smoothness over a
connected base. Deduce relative dimension zero and use proper quasi-finite
over the affine point. The empty family is allowed. -/
theorem labels_affine (I : IncidenceSpread J) (s : J.Mark) :
    ∀ i, IsAffine (((labels I).bch (Sp.map (J.eval s))).X i).X := by
  sorry

end IncidenceSpread
end SectionConjecture.LogBound.PlaneAnchor.Relative
