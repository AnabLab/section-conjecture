import SectionConjecture.LogBound.Flags.Patch

/-!
# From the two template rules to a common law for all five tests

The metric space is allowed to depend on the finite calculation.
The moving and scalar registers need no metric product decomposition
at the receiving point.
-/

namespace SectionConjecture.LogBound.Flags

noncomputable section

variable {A X : Type} [AddCommGroup A] [PseudoMetricSpace X] {n cap : ℕ}

/-- The two template rules of §15 for the given time. The bounded
profile describes changes in units of t. A common product chart is
Euclidean and depends only on the restrictions defining the reading.
These are local hypotheses on a realization, not axioms. -/
structure Atlas (A : Type) [AddCommGroup A] (X : Type) [PseudoMetricSpace X] (cap : ℕ) where
  cold : X
  ray : Chain A → X
  midpoint : Midpoints X
  flat : ∀ n, 2 * n ≤ cap + 2 → ∀ c : Chart A n, ∃ p : Patch X n cap,
    p.point Profile.zero = cold ∧
      ∀ D q, c.Reads D q → q.Fits n cap → p.point q = ray D

/-- Lemma 15.1 (`lem:convolution`) for a single subgroup and an
arbitrary flag. We only use profiles up to twice the reading time. -/
theorem Atlas.convolution [Finite A] (a : Atlas A X cap) (Y : AddSubgroup A)
    {D : Chain A} (h : Flag D n) (hb : 2 * n ≤ cap + 2) (h₂ : 2 ≤ cap) :
    Convolution a.cold (a.ray (single Y)) (a.ray D) (a.ray (push Y D)) := by
  obtain ⟨c,hr,hf,hm⟩ := simultaneous Y h
  obtain ⟨p,hc,he⟩ := a.flat _ hb c
  have h₁ : Profile.row.Fits n cap := by intro i _; simp only [Profile.row]; omega
  have h₂' : Profile.col.Fits n cap := by intro i hi; simp only [Profile.col, id]; omega
  have h₃ : Profile.merged.Fits n cap := by intro i hi; simp only [Profile.merged, id]; omega
  rw [← hc, ← he _ _ hr h₁, ← he _ _ hf h₂', ← he _ _ hm h₃]
  exact p.convolution a.midpoint hb h₂

/-- Theorem 16.2 (`thm:metric`), the template on the raw register
A × B. There are s+1 intervals and at most s+4 positive positions.
The last convolution has a final zero term. -/
theorem Registers.template (r : Registers) [Finite r.AB]
    (a : Atlas r.AB X (2 * (r.s+4))) :
    Template a.cold (fun j => a.ray (r.reference j)) := by
  have h₂ : 2 ≤ 2 * (r.s + 4) := by omega
  have h₁ := a.convolution r.H r.flag_F (by omega) h₂
  have he := a.convolution r.E (r.flag_F.push r.H) (by omega) h₂
  have hg := a.convolution r.graph ((r.flag_F.push r.H).push r.E) (by omega) h₂
  rw [r.slot] at hg
  exact ⟨_, _, h₁, he, hg⟩

/-- All the receiving coordinates at one request. The same weights
and receiving points must work at all five references. -/
structure Law (p : Test → Reading) where
  r : Registers
  [finite : Finite r.AB]
  n : ℕ
  w : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ w i
  mass : (∑ i, w i) = 1
  X : Type
  [metric : PseudoMetricSpace X]
  atlas : Fin n → Atlas r.AB X (2 * (r.s+4))
  z : Fin n → X
  anchor : ∀ j, (p j).anchorSq = ∑ i, w i *
    dist (atlas i).cold ((atlas i).ray (r.reference j)) ^ 2
  rms : ∀ j, (p j).rms ^ 2 = ∑ i, w i * dist (z i) ((atlas i).ray (r.reference j)) ^ 2

theorem Law.realized {p : Test → Reading} (l : Law p) : Realized p := by
  let := l.finite
  let := l.metric
  exact ⟨l.n, l.w, l.X, l.metric, fun i => (l.atlas i).cold, l.z,
    fun i j => (l.atlas i).ray (l.r.reference j), l.nonneg, l.mass,
    fun i => l.r.template (l.atlas i), l.anchor, l.rms⟩

end
end SectionConjecture.LogBound.Flags
