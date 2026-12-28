import SectionConjecture.LogBound.SeedEstimates.RetainedOrigins

/-!
# Reference logarithms on the simultaneous desk spread

The map into the generic marking field already identifies the two
readings on the overlap. Agreement of a complex place on the desk
constants then suffices to choose one logarithm for its entire fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Vertical PeriodBounds MarkedSystems TorusCharts AbelianPanel Filter

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]
    {G : AbVar k} {n : ℕ} {W : Vertical.Universal G n}
    (U : ScalarOpen W.family) {O : OriginChart G}
    {K₀ K₁ : Type} [Field K₀] [Field K₁]
    [Algebra (MvPolynomial (Fin n) U.C.R) K₀] [Algebra K₀ K₁] {M : ℕ}
    {K : IntermediateField ℚ ℂ} {D : Desk K}

set_option maxHeartbeats 400000 in
private theorem spread_overlap (B : Centre U M K₀ K₁)
    (τ : K₀ →+* ℂ) (σ : k →+* ℂ)
    (scalars : ∀ t : k, τ (algebraMap (MvPolynomial (Fin n) U.C.R) K₀
      (algebraMap k (MvPolynomial (Fin n) U.C.R) t)) = σ t)
    (j : K₁ →+* ℂ) (ι : D.A →+* B.ring)
    (above : ∀ r : K₀, j (algebraMap K₀ K₁ r) = τ r)
    (desk : ∀ y, j (B.M.e (ι y)) = (D.val y).val)
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K₀)) :
    ∃ g : Localization.Away B.chart.h →+* ℂ,
      g.comp (algebraMap k (Localization.Away B.chart.h)) = σ ∧
      g.comp (IsLocalization.Away.awayToAwayRight
        (P := Localization.Away (U.h * B.M.b)) U.h B.M.b) = τ.comp (U.toField hh hinj) ∧
      ∀ x y, g x = (D.val y).val →
        algebraMap (Localization.Away B.chart.h) B.ring x = ι y := by
  let g := (j.comp B.M.e).comp (algebraMap (Localization.Away B.chart.h) B.ring)
  have poly (a : MvPolynomial (Fin n) U.C.R) :
      g (algebraMap (MvPolynomial (Fin n) U.C.R) (Localization.Away (U.h * B.M.b)) a) =
        τ (algebraMap (MvPolynomial (Fin n) U.C.R) K₀ a) := by
    exact (congrArg j (B.M.base a)).trans (above _)
  refine ⟨g, ?_, ?_, ?_⟩
  · apply RingHom.ext
    intro t
    have he := IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) U.C.R)
      (Localization.Away (U.h * B.M.b)) t
    exact (congrArg g he).trans ((poly _).trans (scalars t))
  · apply IsLocalization.ringHom_ext (Submonoid.powers U.h)
    apply RingHom.ext
    intro t
    have he := IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away U.h)
      (P := Localization.Away (U.h * B.M.b)) U.h B.M.b t
    exact (congrArg g he).trans
      ((poly t).trans (congrArg τ (U.toField_algebraMap hh hinj t)).symm)
  · intro x y eq
    exact B.M.injective (j.injective (eq.trans (desk y).symm))

variable {H : Hall} {Y : AGp (Sp H.E)} {E : Y.VecExt} {u : Sp k ⟶ Sp H.E} [AGp.ExpTheory]

set_option maxHeartbeats 400000 in
/-- The equations `above` and `desk` come from `Setup.desk_spread`.
Take `ground` and `val` from the finite choice made before the spread.
The first conclusion supplies the witness in `lifted_frame_legs`. -/
theorem spread_reference_origins
    (S₀ : W.family.Normalized O) (B : Centre U M K₀ K₁) (hf : Nonempty B.Fibre)
    (τ : K₀ →+* ℂ) (σ : k →+* ℂ)
    (scalars : ∀ t : k, τ (algebraMap (MvPolynomial (Fin n) U.C.R) K₀
      (algebraMap k (MvPolynomial (Fin n) U.C.R) t)) = σ t)
    (j : K₁ →+* ℂ) (ι : D.A →+* B.ring)
    (above : ∀ r : K₀, j (algebraMap K₀ K₁ r) = τ r)
    (desk : ∀ y, j (B.M.e (ι y)) = (D.val y).val)
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K₀))
    (b : AGp.Cart u W.E.total E.total) (f : H.A →+* Localization.Away U.h)
    (h : (Sp.pt (algebraMap H.E H.A)).map f = u.pt (Vertical.base k (Localization.Away U.h)))
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hz : E.total.map f h Z = b.pt rfl U.openSection)
    (L : C(H.Mark, E.total.Lie (AbelianPanel.base H)))
    (hL : ∀ o, E.total.exp (AbelianPanel.base H) (L o) = atMark E.total Z o)
    (r : Pass D H) (read : ∀ z, τ (U.toField hh hinj (f z)) = (D.val (r.ψ z)).val)
    (ground : D.E →+* k) (val : ∀ a, σ (ground a) = a.val) :
    (∃ (x : B.Fibre) (ψ : k →+* ℂ), OverGround D (ψ.comp (x.toRingHom.comp ι))) ∧
    ∃ roots : Set (E.total.Lie (AbelianPanel.base H)), roots.Finite ∧ roots.Nonempty ∧
      (∀ L₀ ∈ roots, L₀ ∈ E.total.latticeQ (AbelianPanel.base H) ∧
        B.multiple • E.total.exp (AbelianPanel.base H) L₀ = 0) ∧
      ∀ ψ : k →+* ℂ, ψ.comp ground = algebraMap D.E ℂ →
        ∃ L₀ ∈ roots, (∀ x : B.Fibre, OverGround D (ψ.comp (x.toRingHom.comp ι))) ∧
        ∀ (x : B.Fibre) (o : D.Mark), D.eval o = ψ.comp (x.toRingHom.comp ι) →
          E.total.exp (AbelianPanel.base H) L₀ = atMark E.total Z (r.lift o) := by
  obtain ⟨x₀⟩ := hf
  obtain ⟨g, constants, restrict, overlap⟩ :=
    spread_overlap (D := D) U B τ σ scalars j ι above desk hh hinj
  have lift (ψ : k →+* ℂ) (agree : ψ.comp ground = algebraMap D.E ℂ) :=
    overGround_of_lift (D := D) ι B.chart.centre σ g constants overlap ground val ψ agree
  have agreed : σ.comp ground = algebraMap D.E ℂ := RingHom.ext val
  refine ⟨⟨x₀, σ, lift σ agreed x₀⟩, ?_⟩
  obtain ⟨roots, finite, torsion, select⟩ := centre_reference_origins U S₀ B x₀ b f h Z hz L hL
    r ι g (fun z => (RingHom.congr_fun restrict (f z)).trans (read z)) overlap
  have chooseRoot (ψ : k →+* ℂ) (agree : ψ.comp ground = algebraMap D.E ℂ) :
      ∃ L₀ ∈ roots, ∀ (x : B.Fibre) (o : D.Mark), D.eval o = ψ.comp (x.toRingHom.comp ι) →
        E.total.exp (AbelianPanel.base H) L₀ = atMark E.total Z (r.lift o) := by
    obtain ⟨L₀, hm, good⟩ := select (fun _ => ψ) (pure 0)
      (Eventually.of_forall fun _ => lift ψ agree x₀)
    obtain ⟨_, use⟩ := good.exists
    exact ⟨L₀, hm, use⟩
  obtain ⟨L₀, hm, _⟩ := chooseRoot σ agreed
  refine ⟨roots, finite, ⟨L₀, hm⟩, torsion, fun ψ agree => ?_⟩
  obtain ⟨z, hz', good⟩ := chooseRoot ψ agree
  exact ⟨z, hz', lift ψ agree, good⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
