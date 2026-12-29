import SectionConjecture.LogBound.PlaneAnchor.StripLocation
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Expanding a one-form on the plane chart along fixed-time plots

Let `P` be a plane chart over an affine chart `S`, and let the base and the free coefficients
vary through a hall `B`, while the time stays fixed. The value of a one-form of the punctured
plane chart on such a plot is a finite sum of values of one-forms of `B` on the plot of `B`.
The coefficients are regular functions on the punctured chart. They and the one-forms of `B`
do not depend on the plots or on the time (`PlaneChart.tangent_expansion`).

The punctured chart is obtained from the polynomial ring over `S.A` by inverting first `F`,
then the time. The forms that have an expansion are a submodule, so it suffices to treat the
differentials of functions. The functions whose differential has an expansion are closed under
sums, products and inverses, so it suffices to treat the constants from `S.A` and the variables.

This is C2.12 of the plan on issue #2721 (issue #3642).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial
open Filter Topology
open scoped KaehlerDifferential

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F)

namespace TangentExpansion

/-- A property of the elements of a localization `A` of `R` away from `s` holds everywhere if it
holds on the image of `R` and is stable under products and inverses. -/
lemma away_induction {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (s : R)
    [IsLocalization.Away s A] {Q : A → Prop} (hr : ∀ r, Q (algebraMap R A r))
    (hm : ∀ x y, Q x → Q y → Q (x * y)) (hi : ∀ x y, x * y = 1 → Q y → Q x) (a : A) : Q a := by
  obtain ⟨n, r, h⟩ := IsLocalization.Away.surj s a
  obtain ⟨u, hu⟩ := ((IsLocalization.Away.algebraMap_isUnit (S := A) s).pow n).exists_left_inv
  have ha : a = algebraMap R A r * u := by rw [← h, mul_assoc, mul_comm _ u, hu, mul_one]
  rw [ha]
  exact hm _ _ (hr r) (hi _ _ hu (by rw [← map_pow]; exact hr _))

/-- The plot `p` of the punctured plane chart lies over the plot `g` of `B`, with the free
coefficients `G` and the fixed time `r`. -/
def Follows {B : Hall} (b : Hom B S.H) (G : τ → B.A) (g : Plot B) (r : ℂ)
    (p : Plot P.star.U.H) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℂ), P.coords (P.star.U.H.loc (p.pt t)) =
    eval₂Hom ((B.eval (g.pt t)).comp b.ψ) (splice (fun j => B.eval (g.pt t) (G j)) r)

/-- The one-form `ω` has a finite expansion along all fixed-time plots. -/
def Expands {B : Hall} (b : Hom B S.H) (G : τ → B.A) (ω : Ω[P.star.U.H.A⁄ℚ]) : Prop :=
  ∃ (m : ℕ) (a : Fin m → P.star.U.H.A) (η : Fin m → Ω[B.A⁄ℚ]),
    ∀ (g : Plot B) (r : ℂ) (p : Plot P.star.U.H), Follows P b G g r p →
      p.hit ω = ∑ i, P.star.U.H.eval (p.pt 0) (a i) * g.hit (η i)

variable {P} {B : Hall} {b : Hom B S.H} {G : τ → B.A}

/-- The zero form has the empty expansion. -/
lemma Expands.zero : Expands P b G 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun _ _ _ _ => by simp⟩

/-- Expansions of two forms combine to an expansion of the sum. -/
lemma Expands.add {ω ω' : Ω[P.star.U.H.A⁄ℚ]} (h : Expands P b G ω) (h' : Expands P b G ω') :
    Expands P b G (ω + ω') := by
  obtain ⟨m, a, η, h⟩ := h
  obtain ⟨m', a', η', h'⟩ := h'
  refine ⟨m + m', Fin.append a a', Fin.append η η', fun g r p hp => ?_⟩
  simp only [map_add, h g r p hp, h' g r p hp, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right]

/-- An expansion can be multiplied by a function on the punctured chart. -/
lemma Expands.smul {ω : Ω[P.star.U.H.A⁄ℚ]} (h : Expands P b G ω) (c : P.star.U.H.A) :
    Expands P b G (c • ω) := by
  obtain ⟨m, a, η, h⟩ := h
  refine ⟨m, fun i => c * a i, η, fun g r p hp => ?_⟩
  simp only [map_smulₛₗ, smul_eq_mul, h g r p hp, map_mul, mul_assoc, Finset.mul_sum]

/-- If a function on the punctured chart is read on the base along all fixed-time plots,
then its differential is the pullback of a differential of the base. -/
lemma expands_of_eval (x : P.star.U.H.A) (y : B.A)
    (h : ∀ (g : Plot B) (r : ℂ) (p : Plot P.star.U.H), Follows P b G g r p →
      ∀ᶠ t in 𝓝 (0 : ℂ), P.star.U.H.eval (p.pt t) x = B.eval (g.pt t) y) :
    Expands P b G (KaehlerDifferential.D ℚ _ x) := by
  refine ⟨1, fun _ => 1, fun _ => KaehlerDifferential.D ℚ _ y, fun g r p hp => ?_⟩
  rw [Fin.sum_univ_one, map_one, one_mul]
  exact (p.der x).unique ((g.der y).congr_of_eventuallyEq (h g r p hp))

/-- The differential of the time vanishes along all fixed-time plots. -/
lemma expands_time :
    Expands P b G (KaehlerDifferential.D ℚ _ (P.star.loc.ψ (P.p (X none)))) := by
  refine ⟨0, Fin.elim0, Fin.elim0, fun g r p hp => ?_⟩
  rw [Fin.sum_univ_zero]
  refine (p.der _).unique ((hasDerivAt_const (0 : ℂ) r).congr_of_eventuallyEq ?_)
  filter_upwards [hp] with t ht
  exact (RingHom.congr_fun ht (X none)).trans (eval₂_X ..)

/-- The differential of a product has an expansion if those of the factors have one. -/
lemma Expands.mul {x y : P.star.U.H.A} (hx : Expands P b G (KaehlerDifferential.D ℚ _ x))
    (hy : Expands P b G (KaehlerDifferential.D ℚ _ y)) :
    Expands P b G (KaehlerDifferential.D ℚ _ (x * y)) := by
  rw [Derivation.leibniz]
  exact (hy.smul x).add (hx.smul y)

/-- The differential of an inverse has an expansion. Its coefficients contain the inverse. -/
lemma Expands.inv {x y : P.star.U.H.A} (h : x * y = 1)
    (hy : Expands P b G (KaehlerDifferential.D ℚ _ y)) :
    Expands P b G (KaehlerDifferential.D ℚ _ x) := by
  rw [Derivation.leibniz_of_mul_eq_one _ h]
  exact hy.smul _

/-- The differentials of the polynomial functions have expansions. -/
lemma expands_poly (q : MvPolynomial (Option τ) S.A) :
    Expands P b G (KaehlerDifferential.D ℚ _ (P.star.loc.ψ (P.p q))) := by
  induction q using MvPolynomial.induction_on with
  | C u =>
    refine expands_of_eval _ (b.ψ u) fun g r p hp => ?_
    filter_upwards [hp] with t ht
    exact (RingHom.congr_fun ht (C u)).trans (eval₂_C ..)
  | add q q' hq hq' =>
    rw [map_add, map_add, map_add]
    exact hq.add hq'
  | mul_X q i hq =>
    rw [map_mul, map_mul]
    refine hq.mul ?_
    cases i with
    | none => exact expands_time
    | some j =>
      refine expands_of_eval _ (G j) fun g r p hp => ?_
      filter_upwards [hp] with t ht
      exact (RingHom.congr_fun ht (X (some j))).trans (eval₂_X ..)

/-- The differential of every function on the punctured chart has an expansion: go back through
the localization at the time and then through the localization at `F`. -/
lemma expands_D (x : P.star.U.H.A) : Expands P b G (KaehlerDifferential.D ℚ _ x) := by
  let := P.star.loc.ψ.toAlgebra
  have := P.star.inlet.away
  refine away_induction (P.p (X none))
    (Q := fun x : P.star.U.H.A => Expands P b G (KaehlerDifferential.D ℚ _ x))
    (fun y => ?_) (fun _ _ => Expands.mul) (fun _ _ => Expands.inv) x
  let := P.p.toRingHom.toAlgebra
  have := P.away
  refine away_induction F
    (Q := fun y : P.Y.A => Expands P b G (KaehlerDifferential.D ℚ _ (P.star.loc.ψ y)))
    expands_poly (fun x y hx hy => ?_) (fun x y h hy => ?_) y
  · rw [map_mul]
    exact hx.mul hy
  · exact hy.inv (by rw [← map_mul, h, map_one])

end TangentExpansion

/-- Restrict a one-form on the punctured plane chart to plots
with fixed time, varying the base and free coefficients through B.
The coefficients live on the punctured chart itself. -/
theorem PlaneChart.tangent_expansion {B : Hall} (b : Hom B S.H) (G : τ → B.A)
    (ω : Ω[P.star.U.H.A⁄ℚ]) :
    ∃ (m : ℕ) (a : Fin m → P.star.U.H.A) (η : Fin m → Ω[B.A⁄ℚ]),
      ∀ (g : Plot B) (r : ℂ) (p : Plot P.star.U.H),
        (∀ᶠ t in 𝓝 (0 : ℂ), P.coords (P.star.U.H.loc (p.pt t)) =
          eval₂Hom ((B.eval (g.pt t)).comp b.ψ)
            (splice (fun j => B.eval (g.pt t) (G j)) r)) →
        p.hit ω = ∑ i, P.star.U.H.eval (p.pt 0) (a i) * g.hit (η i) := by
  change TangentExpansion.Expands P b G ω
  have h : ω ∈ Submodule.span P.star.U.H.A
      (Set.range (KaehlerDifferential.D ℚ P.star.U.H.A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    exact TangentExpansion.expands_D x
  | zero => exact .zero
  | add _ _ _ _ h h' => exact h.add h'
  | smul c _ _ h => exact h.smul c

end SectionConjecture.LogBound.PlaneAnchor
