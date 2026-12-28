import SectionConjecture.LogBound.SeedEstimates.CapArms
import SectionConjecture.LogBound.SeedEstimates.FormulaPass

/-!
# The affine arms of the one issued rational formula

Trmark 155–174 and 187–220. Both maps are read on the same ordered
chart. The coefficient on the rooted edge specializes to the regular
correction along every ray, including the value at the cusp.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Formula

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial RootedSweep

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {K F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {ι : Type} [Fintype ι] {I : Type} {c v : I → F} (Q : Formula c v)
    {J : Hall} {C : Cage J} (b : I → J.A) (B : BoundaryPair K ι)
    (hK : K ≤ J.E) (hF : F ≤ J.E) (d : ℕ+)
    (p : J.A →+* E.A) (m : C.W.A →+* W)
    (passive : ∀ z, m (algebraMap J.A C.B z) = E.loc (p z))
    (root : m C.w = E.loc (E.t ^ d.val))

/-- The arm has the prescribed open map. Its values are the actual
correction at every point above the chosen coefficient embedding. -/
def Issued (e : Option ι → I) (f : Pass C.W B.U) : Prop :=
  ∃ A : Arm E B d, A.sq.openMap = m.comp f.ψ ∧
    (∀ i, A.base (B.face.X i) = p (b (e (some i)))) ∧
    (∀ z, A.base (algebraMap K B.face.A z) = p (Plain.fieldHom J hK z)) ∧
    ∀ y : E.A →+* ℂ, y.comp (p.comp (Plain.fieldHom J hF)) = algebraMap F ℂ →
      ∀ i, y (A.H i) = Q.correction (y ∘ p ∘ b) (y E.t ^ d.val) (e i)

private theorem map_inverse {A D : Type} [CommRing A] [CommRing D] {a : A} {b : D}
    (ha : IsUnit a) (hb : IsUnit b) (f : A →+* W) (g : D →+* W) (e : f a = g b) :
    f ↑(ha.unit⁻¹) = g ↑(hb.unit⁻¹) := by
  apply (ha.map f).mul_right_inj.mp
  rw [← map_mul, IsUnit.mul_val_inv, map_one, e, ← map_mul, IsUnit.mul_val_inv, map_one]

include passive root in
theorem issued (e : Option ι → I) (f : Pass C.W B.U)
    (points : ∀ s : C.W.Pt,
      B.open.coord (f.pt s) = Q.atPoint (horizontal C b s) (s C.w) ∘ e)
    (hD : ∀ s : C.W.Pt, aeval (s C.w) Q.D ≠ 0)
    (start : ∀ s : J.Pt, splice (fun i => s (b (e (some i)))) 0 ∈ B.good)
    (b₀ : b (e none) = 0) (v₀ : v (e none) = 1)
    (vh : ∀ i, v (e (some i)) = 0) :
    Q.Issued b B hK hF d p m e f := by
  let k := Plain.fieldHom C.W hF
  let r := p.comp (Plain.fieldHom J hF)
  have scalars (s : C.W.Pt) : s.toRingHom.comp k = algebraMap F ℂ :=
    RingHom.ext fun _ => s.commutes _
  obtain ⟨hd, jet⟩ := Q.cusp_jet k scalars b B e f points hD b₀ v₀ vh
  obtain ⟨l, leg⟩ := faceMap B (fun i => b (e (some i))) start hK
  have coeff : m.comp k = E.loc.comp r :=
    RingHom.ext fun z => passive (Plain.fieldHom J hF z)
  have pol (P : F[X]) : m (P.eval₂ k C.w) = E.loc (P.eval₂ r (E.t ^ d.val)) := by
    rw [hom_eval₂, hom_eval₂, coeff, root]
  have inv := unit_of_polynomial (E := E) d r Q.D Q.at_zero
    ((pol Q.D) ▸ hd.map m)
  let H (i) := ((Q.A (e i)).eval₂ r (E.t ^ d.val) +
    Q.B.eval₂ r (E.t ^ d.val) * p (b (e i))) * ↑(inv.unit⁻¹)
  have corr (j) : m (Q.ringCorrection k b hd (e j)) = E.loc (H j) := by
    let z : C.W.A := algebraMap J.A C.B (b (e j))
    change m (((Q.A (e j)).eval₂ k C.w + Q.B.eval₂ k C.w *
      z) * ↑(hd.unit⁻¹)) = _
    simp only [H, z, map_mul, map_add, pol, passive, map_inverse hd inv m E.loc (pol Q.D)]
  have scalar (z : K) : E.loc ((p.comp l.ψ) (algebraMap K B.face.A z)) =
      (m.comp f.ψ) (algebraMap K B.open.A z) := by
    simp only [RingHom.comp_apply, l.comm, f.toHom.comm]
    exact (passive (Plain.fieldHom J hK z)).symm
  have coord (i) : (m.comp f.ψ) (B.open.X i) =
      E.loc (splice ((p.comp l.ψ) ∘ B.face.X) (E.t ^ d.val) i + (E.t ^ d.val)^2 * H i) := by
    rw [RingHom.comp_apply, jet]
    dsimp only
    cases i <;> simp only [splice, map_add, map_mul, map_pow, corr, root, passive,
      Function.comp_apply, RingHom.comp_apply, leg]
  obtain ⟨sq, power, face, op, X⟩ :=
    bridge B d (p.comp l.ψ) (m.comp f.ψ) H scalar coord
  refine ⟨⟨p.comp l.ψ, H, sq, power, face, X⟩, op, ?_, ?_, ?_⟩
  · intro i
    exact congrArg p (leg i)
  · intro z
    exact congrArg p (l.comm z)
  · intro y hy i
    have ey (P : F[X]) : y (P.eval₂ r (E.t ^ d.val)) = aeval (y E.t ^ d.val) P := by
      rw [hom_eval₂, map_pow, show y.comp r = _ from hy]
      rfl
    change y (H i) = _
    simp only [H, map_mul, map_add, map_units_inv, IsUnit.unit_spec,
      ey, correction, div_eq_mul_inv, Function.comp_apply]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Formula
