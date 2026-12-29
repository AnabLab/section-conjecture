import SectionConjecture.LogBound.PlaneAnchor.PairedTurns
import SectionConjecture.LogBound.PlaneAnchor.BlockEntries
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting

/-!
# Paired expansions from measured period blocks

For trperiod, Lemma `lem:gen`, integrate in the order of the two geometric
rows. Use the same logarithm on each piece, with one extra turn on the
second sheet. The matching condition concerns only the totals at time zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open scoped Topology unitInterval

local notation "φ" => algebraMap ℚ ℂ

variable {n : Type} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {w : X → ℂ} {a a₀ : X}

/-- Matrix of the actual ordered sums of integrals in the affine chart. -/
def PeriodBlock.integrals (D : n → PeriodBlock n a w a₀) (y : X) (v : ℂ) :
    Matrix n n ℂ :=
  Matrix.of fun i j => ∑ r, ∫ t in (0 : ℝ)..1, (D i).density j r y v t

namespace PlaneChart

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    [Fintype n] [DecidableEq n]

/-- A pair of expansions at the same base point. The two lists of
pieces can have different lengths. In both, one turn is taken on
the actual marked fibre, with the same action in the geometric rows. -/
structure PairedBlocks (P : PlaneChart S z f) (V : Panel 2 P.star.U.H n)
    (x : P.Y.Pt) (N : Matrix n n ℚ) (l : I → ℂ) (A : I → Matrix n n ℂ)
    (w : X → ℂ) (c : P.Y.Pt → X) (a₀ : X) (c₀ : I → X) where
  D : Matrix n n ℚ
  square : D * D = 0
  R : GL n ℚ
  C : GL n ℚ
  localRows : n → PeriodBlock n (c x) w a₀
  reference : n → PeriodBlock n a₀ w a₀
  matchFace : ∀ i j, (localRows i).total j a₀ = (reference i).total j a₀
  sheets : ∀ᶠ y in 𝓝 x, ∀ v, Puiseux.q v = w (c y) →
    ∃ t, P.star.loc.pt (P.star.U.H.loc t) = y ∧
      R.val.map φ * (V.P t).val = PeriodBlock.integrals localRows (c y) v ∧
      PeriodBlock.integrals localRows (c y) (v + 1) =
        (1 + D.map φ) * (R.val.map φ * (V.P t).val)
  turn : ∀ᶠ i in 𝓝[>] (0 : I),
    let T := PeriodBlock.integrals reference (c₀ i) (l i)
    let T' := PeriodBlock.integrals reference (c₀ i) (l i + 1)
    T' = (1 + D.map φ) * T ∧ C.val.map φ * T = A i ∧
      C.val.map φ * T' = (1 + N.map φ) * A i

/-- Shrink the two parameter domains before quantifying over logarithms. -/
theorem PairedBlocks.pair {V : Panel 2 P.star.U.H n} {x : P.Y.Pt}
    {N : Matrix n n ℚ} {l : I → ℂ} {A : I → Matrix n n ℂ}
    {c : P.Y.Pt → X} {c₀ : I → X}
    (b : P.PairedBlocks V x N l A w c a₀ c₀)
    (cont : Continuous c)
    (time : ∀ y, w (c y) = y (P.p (MvPolynomial.X none)))
    (lim : Tendsto c₀ (𝓝[>] 0) (𝓝 a₀))
    (log : ∀ᶠ i in 𝓝[>] (0 : I), Puiseux.q (l i) = w (c₀ i)) :
    Nonempty (P.PairedTurns V x N l A) := by
  obtain ⟨W, F, hw, h⟩ := PeriodBlock.entries b.localRows
  obtain ⟨W₀, F₀, hw₀, h₀⟩ := PeriodBlock.entries b.reference
  have same : W₀ a₀ = W (c x) := by
    ext i j
    rw [hw₀, hw, b.matchFace]
  refine ⟨⟨b.D, b.square, b.R, b.C, W ∘ c, W₀ ∘ c₀, ?_, ?_, ?_⟩⟩
  · rw [Function.comp_apply, ← same]
    exact h₀.self_of_nhds.1.tendsto.comp lim
  · filter_upwards [b.sheets, (cont.tendsto x).eventually h] with y hy he
    refine ⟨he.1.comp cont.continuousAt, fun v hv => ?_⟩
    rw [← time] at hv
    obtain ⟨t, ht, e, e'⟩ := hy v hv
    refine ⟨t, F (c y), ht, e.trans (he.2 v hv), ?_⟩
    exact (he.2 (v + 1) ((Puiseux.q_add_one v).trans hv)).symm.trans e'
  · filter_upwards [b.turn, lim.eventually h₀, log] with i hi he hq
    refine ⟨F₀ (c₀ i), ?_⟩
    have h1 : PeriodBlock.integrals b.reference (c₀ i) (l i) =
        W₀ (c₀ i) + l i • F₀ (c₀ i) := he.2 _ hq
    have h2 : PeriodBlock.integrals b.reference (c₀ i) (l i + 1) =
        W₀ (c₀ i) + (l i + 1) • F₀ (c₀ i) :=
      he.2 _ ((Puiseux.q_add_one _).trans hq)
    simpa only [Function.comp_apply, h1, h2] using hi

end PlaneChart

end SectionConjecture.LogBound.PlaneAnchor
