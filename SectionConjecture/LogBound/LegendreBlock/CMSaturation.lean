module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.DeRhamBundles
import all OAI.NumberTheory.Transcendence.IteratedPeriods.DeRhamBundles

/-!
# Detecting the first de Rham line at an injective complex point

A Hodge subbundle has projective quotient. This lets us recover membership
in it after extending scalars at one injective evaluation. For a line of
a given rank-two frame, the other coordinate detects membership directly.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

open OAI.NumberTheory.Transcendence IteratedPeriods Module

section

variable {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module ℂ W] {σ : R →+* ℂ} {f : V →ₛₗ[σ] W}
    {P Q : Submodule R V}

private theorem le_of_spanMap_le (inj : Function.Injective σ) (bc : IsBC σ f)
    (hq : Projective R (V ⧸ Q)) (le : P.spanMap f ≤ Q.spanMap f) : P ≤ Q := by
  letI := hq
  intro v hv
  exact FiberRank.mem_of_mem_spanMap_of_flat_quotient inj bc Q
    (le (Submodule.mem_spanMap_of_mem f hv))

/-- Submodules with projective quotients agree if they agree in one
complex fiber taken at an injective ring map. -/
public theorem eq_of_spanMap_eq (inj : Function.Injective σ) (bc : IsBC σ f)
    (hp : Projective R (V ⧸ P)) (hq : Projective R (V ⧸ Q))
    (eq : P.spanMap f = Q.spanMap f) : P = Q :=
  le_antisymm (le_of_spanMap_le inj bc hq eq.le) (le_of_spanMap_le inj bc hp eq.ge)

/-- For the first basis line, the second coordinate extends to a complex
linear functional that vanishes on the given span. -/
public theorem first_of_spanMap (inj : Function.Injective σ) (bc : IsBC σ f)
    (hp : Projective R (V ⧸ P)) (e : Basis (Fin 2) R V)
    (he : P.spanMap f = ℂ ∙ f (e 0)) : P = R ∙ e 0 := by
  refine le_antisymm ?_ (le_of_spanMap_le inj bc hp ?_)
  · obtain ⟨l, hl⟩ := bc.exists_lift (σ.toSemilinearMap.comp (e.coord 1))
    have eval (v : V) : l (f v) = σ (e.repr v 1) := hl v
    intro v hv
    have h : f v ∈ ℂ ∙ f (e 0) := he.le (Submodule.mem_spanMap_of_mem f hv)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    have zero : e.repr v 1 = 0 := by
      apply inj
      rw [← eval, ← hc, map_smul, eval, e.repr_self_apply]
      simp
    refine Submodule.mem_span_singleton.mpr ⟨e.repr v 0, ?_⟩
    simpa only [Fin.sum_univ_two, zero, zero_smul, add_zero] using e.sum_repr v
  · rw [Submodule.spanMap_span, Set.image_singleton]
    exact he.ge

end

variable {ι : Type} {B : RationalPrincipalOpen ι} {X : CohomologyFamily B}

/-- The complex filtration at a single injective evaluation suffices
to identify a step of the relative Hodge filtration over the base. -/
public theorem Fdr_first (bundle : DeRhamBundle X) (e : X.Frame (Fin 2))
    {x : B.domain} (inj : Function.Injective (B.evaluate x)) (p : ℤ)
    (he : CohomologyFiber.F X.cell (B.toPoint x) X.d p = ℂ ∙ X.period x (e 0)) :
    X.Fdr p = B.R ∙ e 0 :=
  first_of_spanMap inj (bundle.per x) (bundle.subbundle p) e ((bundle.spans_F x p).trans he)

/-- If the period assertion is given at every complex point, choose an
injective evaluation of the rational principal open. -/
public theorem Fdr_first_all [Fintype ι] (bundle : DeRhamBundle X) (e : X.Frame (Fin 2))
    (p : ℤ) (he : ∀ x : B.domain,
      CohomologyFiber.F X.cell (B.toPoint x) X.d p = ℂ ∙ X.period x (e 0)) :
    X.Fdr p = B.R ∙ e 0 := by
  obtain ⟨x, inj⟩ := FiberRank.exists_injective_evaluation B
  exact Fdr_first bundle e inj p (he x)

end SectionConjecture.LogBound.LegendreBlock
