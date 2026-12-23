import SectionConjecture.LogBound.Planning.Orders

/-!
# The original functions behind both ledgers

Equations (22.2), (23.1)–(23.3) and §§23.7–23.8.
Distinguish the list fixed when defining the failures from
the choice of its relevant entries on a retained schedule.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning

variable {l n b m i j : ℕ} {I : Type} {A : I → Decay} {σ Rp Rc : ℝ}
  {t : Thresholds A σ} {a : Test} {w : Setup l} {s : ℕ → ℕ}
  {r : (w.T.retain s).experiment.Outcome}

/-- One of the original functions of the arithmetic sample.
The registration is valid for any increase in the allowance,
so the fixed mesh can also serve at lower precision. -/
structure Probe (w : Setup l) (m b n : ℕ) where
  a : Test
  q : ℝ
  Rp : ℝ
  Rc : ℝ
  weight : ℝ
  allowance : ℝ
  read : w.B.Point b → Signed.Block n
  charges : ∀ x, x ∉ w.B.bad b m → ∀ e, allowance ≤ e →
    Entries (read x) Rp Rc a
      (Charged (fun i => ((w.tests m b).price i).cost x) weight e)

/-- A finite list for each replica and cloud index. A list can
include several enumerations of the same lifts. Its length
does not enter the union bound, which uses the actual prices. -/
structure Catalogue (w : Setup l) where
  entries : ∀ m b : ℕ, Set (Σ n, Probe w m b n)
  finite : ∀ m b, (entries m b).Finite

/-- Point on the original sample used by the retained comparison. -/
def sample (w : Setup l) (s : ℕ → ℕ) (r : (w.T.retain s).experiment.Outcome)
    (i j : ℕ) : w.B.Point (s (r.index i)) :=
  ((w.T.retain s).pair r i, (w.T.retain s).action.angle r.phase +
    j • (w.T.retain s).action.v)

/-- Each block is the actual reading of a function on the list
at this same point. Neither the hub tuple nor the geometric
realization can change the arithmetic block. -/
def Uses (c : Catalogue w) (s : ℕ → ℕ) (r : (w.T.retain s).experiment.Outcome)
    (m j : ℕ) (a : Test) (Rp Rc : ℝ) (T : Signed.Trials n t) : Prop :=
  ∀ᶠ i in r.cloud, r.ok m i j → ∀ q, ∃ z : Probe w m (s (r.index i)) n,
    ⟨n, z⟩ ∈ c.entries m (s (r.index i)) ∧ z.a = a ∧ z.q = q.val ∧
    z.Rp = Rp ∧ z.Rc = Rc ∧ z.weight = T.weight q ∧ z.allowance ≤ t.allowance ∧
    z.read (sample w s r i j) = T.block q i

/-- Recover registration by evaluating the original test on the
original sample. No almost everywhere statement is applied to
a selected outcome. -/
theorem Uses.registered {c : Catalogue w} {T : Signed.Trials n t}
    (h : Uses c s r m j a Rp Rc T) : Registered w s r m j a Rp Rc T := by
  filter_upwards [h] with i hi ho q
  obtain ⟨z, -, ha, -, hp, hc, hw, he, hz⟩ := hi ho q
  rw [← hz, ← hp, ← hc, ← ha, ← hw]
  exact z.charges _ (w.T.original r ho) _ he

/-- Two directions at fixed scale and orbit position, before
choosing the units. -/
structure Pair (c : Catalogue w) (s : ℕ → ℕ) (r : (w.T.retain s).experiment.Outcome)
    (m j : ℕ) (a : Test) (n : ℕ) (σ : ℝ) where
  I : Type
  tails : I → Decay
  t : Thresholds tails σ
  Rp : ℝ
  Rc : ℝ
  forward : Signed.Trials n t
  reverse : Signed.Trials n t
  first : Uses c s r m j a Rp Rc forward
  second : Uses c s r m j a Rp Rc reverse

/-- The two ledgers use the same price list. -/
def Pair.orders {c : Catalogue w} (z : Pair c s r m j a n σ) :
    Planning.Orders w s r m j a n σ :=
  ⟨z.I, z.tails, z.t, z.Rp, z.Rc, z.forward, z.reverse, z.first.registered, z.second.registered⟩

end
end SectionConjecture.LogBound.JointPlan
