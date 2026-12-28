import SectionConjecture.LogBound.SeedEstimates.FiniteOriginOffsets

/-!
# Evaluation at the projected origin of a marked arc

The map of the desk into the spread agrees with the original chart on
the entries of the panel. Restricting the paired solution to the original
chart therefore removes its dependence on the index of the lift. Only
finitely many constants are needed for agreement between places.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems AbelianPanel

variable {H : Hall} {k : Type} [Field k] {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A]

/-- Apply the overlap of charts to every entry of the common panel. -/
theorem projected_origin_eval {F : IntermediateField ℚ ℂ} {D : Desk F}
    (r : Pass D H) (f : H.A →+* R) (ι : D.A →+* A)
    (g : R →+* ℂ) (compat : ∀ a, g (f a) = (D.val (r.ψ a)).val)
    (overlap : ∀ x y, g x = (D.val y).val → algebraMap R A x = ι y)
    {χ : R →+* k} (u : Sol χ A) (ψ : k →+* ℂ) (o : D.Mark)
    (read : D.eval o = ψ.comp (u.toRingHom.comp ι)) :
    H.eval (r.lift o) = ψ.comp (χ.comp f) := by
  rw [r.eval_lift, read]
  apply RingHom.ext
  intro a
  change ψ (u (ι (r.ψ a))) = ψ (χ (f a))
  rw [← overlap _ _ (compat a), u.commutes]

/-- A finite list that can be retained before any places are chosen.
It involves the common panel algebra, independently of the later cover. -/
theorem origin_constants [CharZero k] (χ : H.A →+* k) :
    ∃ s : Finset k, ∀ ψ ψ₀ : k →+* ℂ, (∀ a ∈ s, ψ a = ψ₀ a) →
      ψ.comp χ = ψ₀.comp χ := by
  classical
  let : Algebra.FiniteType ℚ H.A :=
    Algebra.FiniteType.trans (S := H.E) inferInstance inferInstance
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := ℚ) (A := H.A)
  refine ⟨t.image χ, ?_⟩
  intro ψ ψ₀ agree
  have eq : (ψ.comp χ).toRatAlgHom = (ψ₀.comp χ).toRatAlgHom :=
    AlgHom.ext_of_adjoin_eq_top ht (fun a ha => agree _ (Finset.mem_image_of_mem χ ha))
  exact congrArg AlgHom.toRingHom eq

/-- Retain finitely many centre values in the final desk's constant field.
Agreement of the place on them follows from the marked evaluation itself,
even when its extension to the algebraic closure varies with the row. -/
theorem projected_origin_constants [CharZero k] [Algebra k R]
    (f : H.A →+* R) (χ : R →ₐ[k] k) (ψ₀ : k →+* ℂ) :
    ∃ s : Finset k, ∀ {F : IntermediateField ℚ ℂ} {D : Desk F}
      (r : Pass D H), (∀ a ∈ s, ψ₀ a ∈ D.E) →
      ∀ {A₀ : Type} [CommRing A₀] [Algebra R A₀] (ι : D.A →+* A₀)
        (g : R →+* ℂ), g.comp (algebraMap k R) = ψ₀ →
      (∀ a, g (f a) = (D.val (r.ψ a)).val) →
      (∀ x y, g x = (D.val y).val → algebraMap R A₀ x = ι y) →
      ∀ (u : Sol χ.toRingHom A₀) (ψ : k →+* ℂ) (o : D.Mark),
        D.eval o = ψ.comp (u.toRingHom.comp ι) →
        H.eval (r.lift o) = ψ₀.comp (χ.toRingHom.comp f) := by
  obtain ⟨s, choose⟩ := origin_constants (H := H) (χ.toRingHom.comp f)
  refine ⟨s, ?_⟩
  intro F D r keep A₀ _ _ ι g constants compat overlap u ψ o read
  refine (projected_origin_eval r f ι g compat overlap u ψ o read).trans (choose ψ ψ₀ ?_)
  intro a ha
  let b : D.E := ⟨ψ₀ a, keep a ha⟩
  let y := algebraMap D.E D.A b
  have eq : g (algebraMap k R a) = (D.val y).val := by
    rw [D.eq]
    exact (RingHom.congr_fun constants a).trans (D.a.commutes b).symm
  have hit : ψ (u (ι y)) = ψ₀ a :=
    (RingHom.congr_fun read y).symm.trans ((D.loc o).commutes b)
  rw [← overlap _ _ eq, u.commutes] at hit
  exact (congrArg ψ (χ.commutes a)).symm.trans hit

/-- The anchor need only have the specified evaluation, with no
identification of the corresponding marks on the universal cover. -/
theorem projected_origin_log [AGp.ExpTheory] {Y : AGp (Sp H.E)}
    (Z : Y.pt (Sp.pt (algebraMap H.E H.A))) (L₀ : Y.Lie (base H))
    {o₀ o : H.Mark} (h₀ : Y.exp (base H) L₀ = atMark Y Z o₀)
    {χ : H.A →+* k} {ψ ψ₀ : k →+* ℂ}
    (ref : H.eval o₀ = ψ₀.comp χ) (read : H.eval o = ψ.comp χ)
    (agree : ψ.comp χ = ψ₀.comp χ) :
    Y.exp (base H) L₀ = atMark Y Z o := by
  have eq : H.eval o₀ = H.eval o := ref.trans (agree.symm.trans read.symm)
  exact h₀.trans (DFunLike.congr_fun
    (AGp.map_congr (G := Y) (h := map_eval o₀) (h' := map_eval o) eq) Z)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
