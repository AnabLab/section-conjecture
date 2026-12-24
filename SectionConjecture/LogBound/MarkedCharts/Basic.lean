import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Syntax
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Frame
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Stock
import SectionConjecture.LogBound.MarkedCharts.RootLaw

/-!
# Marked charts: the frame functions of §20.1

Interface for the frame functions of §20.1 (`trmark.tex`, §mark5,
"Uniform charts at the places", l.222–256) and their bounds (20.1),
`eq:series5`.

The geometry is that of openai/math (`PeriodBounds.MarkedSystems`):
a smooth `ℚ`-algebra `A` (an étale chart of `U′` times the `σ`-line), a
family of punctured lines over it with a vertex `c`, an optional movement
in the base, and finite étale torsors over the punctured line: a fixed
bottom level `F₀` and the level `F` being estimated, with kernel a
`2`-group.

A marking is a formal sheet of `F` over the algebraic centre `q`
(`IsVoice`): a ring map to Puiseux series in the movement variable and a
root `z^{1/e}` of the line increment. The frame functions are the
entries of the frames `F`, `F′` of the diagonal recipe (`Jet.Diagonal`),
with `FF′ = 1`.
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Arith VolumeComparison

/-- The data fixed before the level and the centre: the chart of `U′`,
the movement, the punctured lines with the vertex `c`, and the bottom
level `F₀`. -/
structure Bottom where
  /-- Coordinate ring of an étale chart of `U′` times the line of the independent
  parameter `σ` (`trmark.tex` l.226–231); `σ` is the coordinate moved by `m`. -/
  A : Type
  [ring : CommRing A]
  [alg : Algebra ℚ A]
  [smooth : Algebra.Smooth ℚ A]
  /-- The movement in the base (`none`: no movement). -/
  m : Option (Sheet A)
  /-- The punctured lines (§20.2 sections). -/
  C : PuncturedLineData A
  /-- The vertex; it is a cusp when `c ∈ C.holes`. -/
  c : A
  G₀ : Type
  [group : Group G₀]
  [finite : Finite G₀]
  /-- The fixed bottom level. -/
  F₀ : Torsor C.B G₀

attribute [instance] Bottom.ring Bottom.alg Bottom.smooth Bottom.group Bottom.finite

/-- A marked chart over the bottom data `S`: an algebraic centre, a level
over the bottom level with `2`-group kernel, a root order and the frames. -/
structure MarkedChart (S : Bottom) where
  /-- The algebraic centre. -/
  q : S.A →+* qbar
  clear : Clear S.C S.c q
  G : Type
  [group : Group G]
  [fintype : Fintype G]
  /-- The level being estimated (level `2^b` in §20.1). -/
  F : Torsor S.C.B G
  reduces : Reduces 2 F S.F₀
  /-- The root order at the vertex. -/
  e : ℕ+
  pitch : Pitch S.C S.c G e
  /-- The frames `F`, `F′`. -/
  frame : Jet.Diagonal F

attribute [instance] MarkedChart.group MarkedChart.fintype

namespace MarkedChart

variable {S : Bottom} (M : MarkedChart S)

/-- The markings: formal sheets of the level over the centre. -/
def Marking : Type :=
  {χ : M.F.A →+* Puiseux Bool qbar // IsVoice S.m S.C S.c M.q M.F M.e χ}

/-- The frame entries: `true` for `F`, `false` for `F′`. -/
def Entry : Type := M.frame.parts.I × M.G × Bool

instance : Fintype M.Entry := inferInstanceAs (Fintype (_ × _ × _))

/-- The frame functions. -/
def fn : M.Entry → M.F.A
  | (i, g, true) => M.frame.parts.F i g
  | (i, g, false) => M.frame.parts.F' i g

/-- The coefficients of a frame function in a marking. The index records
the exponent of the movement variable and of `z^{1/e}`. -/
def coeff (γ : M.Marking) (x : M.Entry) (i : Bool → ℤ) : qbar :=
  (γ.1 (M.fn x)).coeff i

/-- The actual local function: evaluation of the marked series at a
point `(s, z^{1/e})` of the punctured polydisk, under `σ : qbar →+* ℂ`. -/
def eval (γ : M.Marking) (σ : qbar →+* ℂ) (s z : ℂ) (x : M.Entry) : ℂ :=
  Puiseux.eval σ (pair s z) (γ.1 (M.fn x))

/-- **The bounds (20.1)** (`eq:series5`). The slope `N · rate + δ` is
common to all levels, centres, root orders, markings and frame entries:
`rate` charges `h(q)` through the values of the finite set `T`, the
distances from the vertex to the punctures, and `log |G|`. The offset `B`
is common to any finite set of markings and to all frame entries.

The proof is the height principle of openai/math, with its prerequisite
`Puiseux.RootLaw` proved in `MarkedCharts.RootLaw`. This is the two-slot
estimate (movement and `z^{1/e}`); the mixed estimate in the étale
coordinates is built on it. -/
theorem bounded (S : Bottom) :
    ∃ (N : ℕ) (T : Finset S.A), ∀ (M : MarkedChart S) (Γ : Finset M.Marking)
      (δ : Option Nat.Primes → ℝ), (∀ w, 0 < δ w) → Summable δ →
      ∃ B : Emb qbar → ℝ, (∀ v, 0 ≤ B v) ∧ Emb.light B ∧
        ∀ γ ∈ Γ, ∀ (x : M.Entry) (v : Emb qbar) (i : Bool → ℤ),
          v.abv (M.coeff γ x i) ≤
            Real.exp (B v + (N * rate S.m S.C S.c T M.q M.G v + δ v.base) * weight M.e i) := by
  obtain ⟨N, T, h⟩ :=
    (Principle.of_prerequisites rootLaw).height S.m S.c Nat.prime_two S.F₀
  refine ⟨N, T, fun M Γ δ hδ hs => ?_⟩
  have key (γ : M.Marking) (x : M.Entry) := h M.q M.clear M.F M.reduces M.e M.pitch γ.2
    (M.fn x) δ hδ hs
  choose B hB0 hBl hB using key
  choose g hg hgB using hBl
  refine ⟨fun v => ∑ p ∈ Γ ×ˢ Finset.univ, B p.1 p.2 v,
    fun v => Finset.sum_nonneg fun p _ => hB0 _ _ v,
    ⟨fun w => ∑ p ∈ Γ ×ˢ Finset.univ, g p.1 p.2 w,
      summable_sum fun p _ => hg _ _, fun v => ?_⟩, fun γ hγ x v i => ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hgB _ _ v)
  · refine (hB γ x v i).trans (Real.exp_le_exp.2 (add_le_add_left ?_ _))
    exact Finset.single_le_sum (f := fun p : M.Marking × M.Entry => B p.1 p.2 v)
      (fun p _ => hB0 _ _ v) (a := (γ, x)) (Finset.mem_product.2 ⟨hγ, Finset.mem_univ x⟩)

end MarkedChart

end

end SectionConjecture.LogBound.MarkedCharts
