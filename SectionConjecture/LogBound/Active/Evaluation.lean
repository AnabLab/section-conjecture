import SectionConjecture.LogBound.Active.Vanishing

/-!
# Stage readings of fixed finite sums

Sections 15–16 and Theorem 19.1 (`thm:pair5`). Evaluate a
fixed finite family of weighted observations before taking the
outer limit. The weights themselves may vary with the ordinary
index. Only the number of terms needs to stay fixed.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid Transport Availability
open Filter Topology

namespace SectionConjecture.LogBound.Active

noncomputable section

namespace Stage

variable {u v : ℕ → ℕ} {c : ℕ} {U : Ultrafilter (Stage u v c)}
variable {f g : ℕ → ℝ} {x y : Stage u v c → ℝ}

/-- Exact agreement at the standard parts on a large set of stages.
This includes a finiteness test on the actual internal value. -/
def Evaluates (U : Ultrafilter (Stage u v c)) (f : ℕ → ℝ) (x : Stage u v c → ℝ) : Prop :=
  ∀ᶠ q in U.toFilter, q.bounded f ∧ q.read f = x q

namespace Evaluates

variable (hU : Tendsto Stage.world U.toFilter World.good)

include hU in
/-- Vanishing discrepancies disappear before choosing a rational box. -/
theorem replace (hf : Evaluates U f x) {L : Filter ℕ} (hz : PreservesZero U L)
    (ht : Tendsto (fun i => g i - f i) L (𝓝 0)) : Evaluates U g x := by
  filter_upwards [hz.read_eq hU ht (hf.mono fun _ h => h.1), hf] with q h hq
  exact ⟨h.1, h.2.trans hq.2⟩

private theorem sample_zero : ∀ᵂ M, ∀ i : ★ ℕ, sample (fun _ => 0) i = 0 := by
  eventually M =>
  intro i
  unfold sample
  transfer
  rfl

include hU in
/-- The zero observation. -/
theorem zero : Evaluates U (fun _ => 0) (fun _ => 0) := by
  filter_upwards [hU.eventually sample_zero] with q he
  let : World := q.world
  unfold bounded read
  rw [he q.i]
  exact ⟨Limited.zero, st_zero⟩

private theorem samples_add (f g : ℕ → ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ, sample (fun j => f j + g j) i = sample f i + sample g i := by
  eventually M =>
  intro i
  unfold sample
  transfer +merge
  rfl

include hU in
/-- Addition of readings at the same stage. -/
theorem add (hf : Evaluates U f x) (hg : Evaluates U g y) :
    Evaluates U (fun i => f i + g i) (fun q => x q + y q) := by
  filter_upwards [hU.eventually (samples_add f g), hf, hg] with q he a b
  let : World := q.world
  unfold bounded read
  rw [he q.i]
  exact ⟨Limited.add a.1 b.1, (Limited.st_add a.1 b.1).trans (congrArg₂ (· + ·) a.2 b.2)⟩

private theorem samples_mul (f g : ℕ → ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ, sample (fun j => f j * g j) i = sample f i * sample g i := by
  eventually M =>
  intro i
  unfold sample
  transfer +merge
  rfl

include hU in
/-- Products, including the observation times its varying weight. -/
theorem mul (hf : Evaluates U f x) (hg : Evaluates U g y) :
    Evaluates U (fun i => f i * g i) (fun q => x q * y q) := by
  filter_upwards [hU.eventually (samples_mul f g), hf, hg] with q he a b
  let : World := q.world
  unfold bounded read
  rw [he q.i]
  exact ⟨Limited.mul a.1 b.1, (Limited.st_mul a.1 b.1).trans (congrArg₂ (· * ·) a.2 b.2)⟩

private theorem samples_sqrt (f : ℕ → ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ, sample (fun j => Real.sqrt (f j)) i = sSqrt (sample f i) := by
  eventually M =>
  intro i
  unfold sample sSqrt
  transfer +merge
  rfl

include hU in
/-- The square root is taken after averaging the squares. -/
theorem sqrt (hf : Evaluates U f x) :
    Evaluates U (fun i => Real.sqrt (f i)) (fun q => Real.sqrt (x q)) := by
  filter_upwards [hU.eventually (samples_sqrt f), hf] with q he a
  let : World := q.world
  unfold bounded read
  rw [he q.i]
  exact ⟨Limited.sqrt a.1, (Limited.st_sqrt a.1).trans (congrArg Real.sqrt a.2)⟩

include hU in
/-- Sum over an external finite list. Each term can use a different
eventual set of stages. -/
theorem sum {D : Type*} (s : Finset D) {a : D → ℕ → ℝ} {z : D → Stage u v c → ℝ}
    (ha : ∀ j ∈ s, Evaluates U (a j) (z j)) :
    Evaluates U (fun i => ∑ j ∈ s, a j i) (fun q => ∑ j ∈ s, z j q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero hU
  | @insert j s hj ih =>
    rw [Finset.forall_mem_insert] at ha
    simp only [Finset.sum_insert hj]
    exact add hU ha.1 (ih ha.2)

private theorem sample_unit (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵂ M, ∀ i : ★ ℕ, 0 ≤ sample f i ∧ sample f i ≤ 1 := by
  eventually M =>
  intro i
  unfold sample
  transfer +merge
  exact hf i

include hU in
/-- A sequence of weights in the unit interval remains there, and
its internal readings are limited on a large set. -/
theorem unit (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    Evaluates U f (fun q => q.read f) ∧
      ∀ᶠ q in U.toFilter, q.read f ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Evaluates, ← eventually_and]
  filter_upwards [hU.eventually (sample_unit f hf)] with q hq
  let : World := q.world
  obtain ⟨h₀, h₁⟩ := hq q.i
  have h := Limited.between Limited.zero Limited.one h₀ h₁
  have hn := Limited.zero.st_mono h h₀
  have hu := h.st_mono Limited.one h₁
  rw [st_zero] at hn
  rw [st_one] at hu
  exact ⟨⟨h, rfl⟩, hn, hu⟩

private theorem sample_one : ∀ᵂ M, ∀ i : ★ ℕ, sample (fun _ => 1) i = 1 := by
  eventually M =>
  intro i
  unfold sample
  transfer
  rfl

include hU in
/-- The constant one, for normalization of the weights. -/
theorem one : Evaluates U (fun _ => 1) (fun _ => 1) := by
  filter_upwards [hU.eventually sample_one] with q he
  let : World := q.world
  unfold bounded read
  rw [he q.i]
  exact ⟨Limited.one, st_one⟩

private theorem sample_bounded (f : ℕ → ℝ) (n : ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {j | |f j| ≤ n} i → |sample f i| ≤ n := by
  eventually M =>
  intro i hx
  unfold sample
  unfold test at hx
  rw [‡(cast_nat n)]
  transfer +merge [hx]
  exact hx

include hU in
/-- A bound on the retained ordinary indices suffices for
finiteness. The bound may depend on the coordinate. -/
theorem of_bound {B : ℝ} (hf : ∀ᶠ i in indices hU, |f i| ≤ B) :
    Evaluates U f (fun q => q.read f) := by
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hs : {j | |f j| ≤ n} ∈ indices hU := hf.mono fun _ he => he.trans hn.le
  filter_upwards [hU.eventually (sample_bounded f n), (mem hU).mp hs] with q hq he
  let : World := q.world
  exact ⟨(Limited.natCast n).of_abs_le (hq q.i he), rfl⟩

/-- An eventual equality of readings suffices. -/
theorem congr (hx : Evaluates U f x) (hy : x =ᶠ[U.toFilter] y) :
    Evaluates U f y :=
  (hx.and hy).mono fun _ h => ⟨h.1.1, h.1.2.trans h.2⟩

end Evaluates
end Stage

end
end SectionConjecture.LogBound.Active
