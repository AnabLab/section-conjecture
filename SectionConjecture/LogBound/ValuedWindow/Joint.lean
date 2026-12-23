import SectionConjecture.LogBound.ValuedWindow.Limits
import SectionConjecture.LogBound.Signed.Mesh

/-!
# Two simultaneous pivot identities from actual samples

Equations (22.1)–(22.3) and §23.7. Fix one tuple of receiver units
before all the tests. A bound on the internal program at each place,
the sample matches and the original arithmetic list suffice. There
is no separate limit hypothesis, including for the H specialization.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedWindow

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Filter Topology
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Output.Family (weight)
open Volume
open scoped Classical

variable {α : Type} {u v : Term α} {n : ℕ} {p r s : ℝ}
  {l h d j : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Hubs.Lists l h d U ok} {w : ∀ i ν, UnitGrid.Torus l (L.dim i ν)}
  {ν : Request h d} {k : Test} {b : ℕ → Signed.Block n}

variable [HasFullValueGroup] [ValuedLatticeLaws] [Presentation.Sound]
  {β : Type} {x y : Term β} {m : ℝ}
  {a : Fin n → Reading u v p} {c : Fin n → WindowPrice.Reading x y m}

/-- Arithmetic comparisons for one threshold. At H the positive
supremum need only bound the price at the actual specialization.
The internal price is always matched to a row on the list. -/
structure Rows (L : Hubs.Lists l h d U ok) (j : ℕ)
    (w : ∀ i ν, UnitGrid.Torus l (L.dim i ν)) (ν : Request h d) (k : Test)
    (b : ℕ → Signed.Block n) (a : Fin n → Reading u v p)
    (c : Fin n → WindowPrice.Reading x y m) (t z : ℝ) where
  /-- Both receiver prices evaluated at the one tuple. -/
  actual : ℕ → Terms n
  /-- Match the actual receiver programs at the raw receiver strike. -/
  receiver : Samples U a t actual
  /-- Match the original complex programs at their own raw strike. -/
  source : WindowPrice.Samples U c z (fun i => (b i).source)
  /-- List membership for positive evaluations away from H. -/
  ordinary : k ≠ .H → ∀ f, Signed.Matched L j w ν
    (fun i => (b i).receiver.plus f) (fun i => (actual i).plus f)
  /-- One-sided comparison of the positive H price after specialization. -/
  upper : k = .H → ∀ᶠ i in U, ok i j → ∀ f, (actual i).plus f ≤ (b i).receiver.plus f
  /-- List membership for all internal rows, including H. -/
  negative : ∀ f, Signed.Matched L j w ν
    (fun i => (b i).receiver.minus f) (fun i => (actual i).minus f)
  /-- A bound on each receiver internal supremum, prior to unit selection. -/
  finite : ∀ f, Limited U (fun i => (b i).receiver.minus f)
  /-- A bound on each internal complex price. -/
  infinite : ∀ f, Limited U (fun i => (b i).source.minus f)

/-- The actual evaluations meet both conditions in a signed trial.
The two signal scales can differ. -/
theorem Rows.pivots (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (q : ℝ)
    (hp : 0 < p) (hm : 0 < m) (hw : weight u v p = weight x y m)
    (hu : L.Chosen j w) (R : Rows L j w ν k b a c (r * q) (s * q)) :
    ∃ E : Signed.Evaluation L j w ν k b,
      E.finite.Pivots (operands a hn hr) (weight u v p) q ∧
      E.infinite.Pivots (WindowPrice.operands c hn hs) (weight u v p) q := by
  obtain ⟨v₀, h₁, h₂⟩ := R.receiver.limits hp
    (fun i => (R.finite i).specialized hu (R.negative i))
  obtain ⟨h₃, h₄⟩ := R.source.limits hm (source_converges R.source R.infinite)
  let E : Signed.Evaluation L j w ν k b :=
    ⟨R.actual, R.ordinary, R.upper, R.negative, v₀, WindowPrice.prices c (s * q), h₁, h₂, h₃, h₄⟩
  refine ⟨E, Samples.receiver hn hr q E R.receiver, ?_⟩
  rw [hw]
  exact WindowPrice.Samples.source hn hs q E R.source

variable {I : Type*} {A : I → Decay} {σ : ℝ} {τ : Thresholds A σ}

/-- Simultaneous realization over the entire mesh, with one tuple
for all thresholds, one list of operands at each place and the
row multiplier from (22.2). -/
theorem realized (T : Signed.Trials n τ) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hm : 0 < m) (hw : weight u v p = weight x y m)
    (hw₀ : ∀ q, T.weight q = weight u v p) (hu : L.Chosen j w)
    (hR : ∀ q : τ.mesh.Q, Nonempty (Rows L j w ν k (T.block q) a c (r * q) (s * q))) :
    T.Realized L j w ν k (operands a hn hr) (WindowPrice.operands c hn hs) := by
  intro q
  rw [hw₀]
  obtain ⟨R⟩ := hR q
  exact R.pivots hn hr hs q hp hm hw hu

/-- At arithmetic success the scaled cost bound now gives all tests
used to compare the two directed distances. -/
theorem tests (T : Signed.Trials n τ) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hm : 0 < m) (hw : weight u v p = weight x y m)
    (hw₀ : ∀ q, T.weight q = weight u v p) (hu : L.Chosen j w)
    (hR : ∀ q : τ.mesh.Q, Nonempty (Rows L j w ν k (T.block q) a c (r * q) (s * q)))
    (hb : ∀ᶠ i in U, ok i j → ∀ q, T.cost k r s q i ≤ 1) :
    τ.Tests (operands a hn hr) (WindowPrice.operands c hn hs) k :=
  T.tests hu (realized T hn hr hs hp hm hw hw₀ hu hR) hb

end
end SectionConjecture.LogBound.ValuedWindow
