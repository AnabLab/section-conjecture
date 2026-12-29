import SectionConjecture.LogBound.AbelianPanel.SpreadEquality
import SectionConjecture.LogBound.SeedEstimates.RegularSpread
import SectionConjecture.LogBound.GeneratingLine.OrderModel

/-!
# The reference family at the specified point of the finite cover

Trmark 163–220. The finite list of desk marks is tied to the selected
point of the fibre. Every other point gives the same section value
under the same embedding. No choice of logarithm at a second point
enters this comparison.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Vertical PeriodBounds MarkedSystems TorusCharts AbelianPanel Filter

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {W : Vertical.Universal G n}
    (U : ScalarOpen W.family) {O : OriginChart G} {S : W.family.Normalized O}
    {H : Hall} {Y : AGp (Sp H.E)} {E : Y.VecExt} {u : Sp k ⟶ Sp H.E}
    {F : IntermediateField ℚ ℂ} {D : Desk F}
    {K : Type} [Field K] [Algebra k K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    {N : ℕ} {L : IntermediateField K ℂ} (B : Centre U N K L)

variable {K' : Type} [Field K'] [Algebra k K'] [Algebra K' ℂ]
    [Algebra K K'] [IsScalarTower K K' ℂ] [IsScalarTower k K' ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K']
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K']
    [IsScalarTower (MvPolynomial (Fin n) U.C.R) K K']

set_option maxHeartbeats 400000 in
/-- The generic point compares the section of the restricted open
with the desk section over the actual ring, before specialization. -/
theorem section_on_centre
    (b : AGp.Cart u W.E.total E.total)
    (e : u.pt (Vertical.base k ℂ) = AbelianPanel.base H)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (s : H.Mark)
    (hz : atMark E.total Z s = b.pt e (W.E.total.map (algebraMap K' ℂ)
      (by simp [Vertical.base, IsScalarTower.algebraMap_eq k K' ℂ]) (U.generic K')))
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K'))
    (f : H.A →+* B.ring) (hs : B.M.genericPoint.comp f = H.eval s) :
    let g := algebraMap (Localization.Away B.chart.h) B.ring
    ∃ h : (Sp.pt (algebraMap H.E H.A)).map f =
        u.pt ((Vertical.base k (Localization.Away B.chart.h)).map g),
      E.total.map f h Z = b.pt rfl (W.E.total.map g rfl (U.restrict B.M.b).openSection) := by
  let V := U.restrict B.M.b
  let _ : Algebra (MvPolynomial (Fin n) (U.restrict B.M.b).C.R) K' :=
    ‹Algebra (MvPolynomial (Fin n) U.C.R) K'›
  let _ : IsScalarTower k (MvPolynomial (Fin n) (U.restrict B.M.b).C.R) K' :=
    ‹IsScalarTower k (MvPolynomial (Fin n) U.C.R) K'›
  have hV : V.h ≠ 0 := fun eq => B.regular.regular (by rw [eq, map_zero])
  refine section_at_spread (E := K') V b e Z s hz hV hinj f
    (algebraMap (Localization.Away B.chart.h) B.ring) B.M.genericPoint B.M.generic_injective hs ?_
  apply IsLocalization.ringHom_ext (Submonoid.powers V.h)
  apply RingHom.ext
  intro a
  refine (RingHom.congr_fun B.M.generic_scalar a).trans (Eq.trans ?_
    (congrArg (algebraMap K' ℂ) (V.toField_algebraMap hV hinj a).symm))
  change algebraMap K ℂ (algebraMap (MvPolynomial (Fin n) U.C.R) K a) =
    algebraMap K' ℂ (algebraMap (MvPolynomial (Fin n) U.C.R) K' a)
  exact (IsScalarTower.algebraMap_apply K K' ℂ
    (algebraMap (MvPolynomial (Fin n) U.C.R) K a)).trans
    (congrArg (algebraMap K' ℂ)
      (IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) U.C.R) K K' a).symm)

variable [StronglyLocallyContractibleSpace D.Pt] [ConnectedSpace D.Pt]

set_option maxHeartbeats 400000 in
/-- Use the point determined by the chosen lift, also when the cover
has more than one component. The field map comes from that point. -/
theorem origins_on_centre
    (P : B.chart.Pullback S)
    (b : AGp.Cart u W.E.total E.total)
    (e : u.pt (Vertical.base k ℂ) = AbelianPanel.base H)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (s : H.Mark)
    (hz : atMark E.total Z s = b.pt e (W.E.total.map (algebraMap K' ℂ)
      (by simp [Vertical.base, IsScalarTower.algebraMap_eq k K' ℂ]) (U.generic K')))
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K'))
    (log : C(H.Mark, E.total.Lie (AbelianPanel.base H)))
    (hlog : ∀ o, E.total.exp (AbelianPanel.base H) (log o) = atMark E.total Z o)
    (r : Pass D H) (δ : D.A →+* B.ring)
    (hs : B.M.genericPoint.comp (δ.comp r.ψ) = H.eval s)
    (x : D.A) (reg : IsUnit (δ x)) (i₀ : B.Fibre)
    (ground : ∀ i : B.Fibre, OverGround D ((algebraMap k ℂ).comp (i.toRingHom.comp δ))) :
    ∃ (g : D.E →+* k), (∀ z, algebraMap k ℂ (g z) = z.val) ∧
    ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (o : J → D.Mark),
      (∀ j, D.eval (o j) x ≠ 0 ∧
        B.multiple • E.total.exp (AbelianPanel.base H) (log (r.lift (o j))) = 0) ∧
      ∀ ψ : k →+* ℂ, ψ.comp g = algebraMap D.E ℂ → ∃ j,
        D.eval (o j) = ψ.comp (i₀.toRingHom.comp δ) ∧
        (∀ i : B.Fibre, OverGround D (ψ.comp (i.toRingHom.comp δ))) ∧
        ∀ (i : B.Fibre) (y : D.Mark), D.eval y = ψ.comp (i.toRingHom.comp δ) →
          E.total.exp (AbelianPanel.base H) (log (r.lift (o j))) = atMark E.total Z (r.lift y) := by
  let g := (i₀.toRingHom.comp δ).comp (algebraMap D.E D.A)
  have hg : (algebraMap k ℂ).comp g = algebraMap D.E ℂ := RingHom.ext (ground i₀)
  have all (ψ : k →+* ℂ) (hψ : ψ.comp g = algebraMap D.E ℂ) (i : B.Fibre) :
      OverGround D (ψ.comp (i.toRingHom.comp δ)) := by
    intro z
    have eq : (i.toRingHom.comp δ) (algebraMap D.E D.A z) = g z :=
      (algebraMap k ℂ).injective ((ground i z).trans (ground i₀ z).symm)
    exact (congrArg ψ eq).trans (RingHom.congr_fun hψ z)
  obtain ⟨h, hz'⟩ := section_on_centre U B b e Z s hz hinj (δ.comp r.ψ) hs
  obtain ⟨J, fin, ne, o, regular, cover⟩ := regular_spread_origins
    (D := D) (U.restrict B.M.b) (a := B.regular) P b (δ.comp r.ψ)
    (algebraMap (Localization.Away B.chart.h) B.ring) h Z hz' log hlog r δ rfl
    x (fun i : B.Fibre => i.toRingHom) i₀ (reg.map i₀.toRingHom).ne_zero
    (fun i => RingHom.ext i.commutes) (fun ψ => ψ.comp g = algebraMap D.E ℂ)
    ⟨algebraMap k ℂ, hg⟩ all B.multiple B.torsion
  exact ⟨g, RingHom.congr_fun hg, J, fin, ne, o, fun j => ⟨(regular j).1, (regular j).2.1⟩, cover⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
end
