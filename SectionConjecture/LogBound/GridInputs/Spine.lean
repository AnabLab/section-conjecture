import SectionConjecture.LogBound.GridInputs.Space

/-!
# A realized path through the clamped pair

[A, §G.6]. For a large stop parameter the slow nodes form a
complete metric space `𝒫`, on which the heat operation fixes the
clamped activation pair `S`. Extending `S` in both directions gives
a path, realized by kept representatives with every edge of low cost.

Lemma G.7 (`lem:heat-paths`) and the ladder are `Setting.paths`, in
the form `Cabin.Paths` of openai/math. The extension by Banach's
fixed point theorem is `extension`: the successor of a vertex is the
fixed point of `y ↦ ℛ₂(x, y)`, the predecessor that of `x ↦ ℛ₁(x, y)`.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric SweepEstimates
open scoped ENNReal NNReal

private local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
private local instance : Arena.Facts := Arena.Facts.holds
private local instance : Digit := ⟨2, Nat.prime_two⟩
private local instance : StateLaws := StateLaws.holds
private local instance : Aura := Aura.holds
private local instance : Vec.Meter := Vec.Meter.holds
private local instance (Z : ThermalSequence ℕ) (i : ℕ) : (Z.B.arena i).Spry :=
  inferInstanceAs (Z.fuel i).A.Spry

/-! ## Realizable graphs -/

section Graphs

variable {α : Type} {B : Batch α} [B.VanishingBatch] {o : Oven B} {p : Cabin o}
  {g : PairGauge} {a : Activation B}

/-- Realizability passes to a graph mapped into a realizable one. -/
theorem realizable_comap {V W : Type} {r : V → V → Prop} {r' : W → W → Prop} {v : V → p.P}
    (f : W → V) (hf : ∀ j k, r' j k → r (f j) (f k)) (h : p.Realizable g r v) :
    p.Realizable g r' (v ∘ f) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x ∘ f, fun j => hx.kept (f j), fun j => hx.send (f j), fun {j k} e => hx.cost (hf j k e)⟩

/-- Every directed edge of a realizable graph is a realizable edge. -/
theorem edge_of {V : Type} {r : V → V → Prop} {v : V → p.P} (h : p.Realizable g r v)
    {j k : V} (e : r j k) : p.Edge g (v j) (v k) := by
  have h' := realizable_comap (r' := fun j k => j = false ∧ k = true)
    (fun b => cond b k j) (fun b c hbc => by obtain ⟨rfl, rfl⟩ := hbc; exact e) h
  have hv : (fun b : Bool => cond b (v k) (v j)) = v ∘ fun b => cond b k j := by
    funext b
    cases b <;> rfl
  unfold Cabin.Edge
  rw [hv]
  exact h'

/-- Realizability of a path in `𝒫` on a set of positions. -/
abbrev Win (p : Cabin o) (g : PairGauge) (z : ℤ → p.P) (s : Set ℤ) : Prop :=
  p.Realizable g stride (fun i : s => z i)

theorem win_mono {z : ℤ → p.P} {s t : Set ℤ} (hst : s ⊆ t) (h : Win p g z t) : Win p g z s :=
  realizable_comap (r := stride) (fun i : s => (⟨i, hst i.2⟩ : t)) (fun _ _ e => e) h

end Graphs

/-! ## Extension of paths -/

section Extension

variable {α : Type} {B : Batch α} [B.VanishingBatch] {o : Oven B} {p : Cabin o}
  {g : PairGauge} {a : Activation B} (hP : p.Paths g a)
include hP

namespace Ladder

theorem lipschitz_snd (u : p.P) : LipschitzWith (1 / 2) fun y => (p.step (u, y)).2 :=
  LipschitzWith.of_dist_le_mul fun y y' => by
    have h := hP.lipschitz₂ (u, y) (u, y')
    simp only [dist_self, zero_add] at h
    simpa [div_eq_inv_mul] using h

theorem lipschitz_fst (u : p.P) : LipschitzWith (1 / 2) fun y => (p.step (y, u)).1 :=
  LipschitzWith.of_dist_le_mul fun y y' => by
    have h := hP.lipschitz₁ (y, u) (y', u)
    simp only [dist_self, add_zero] at h
    simpa [div_eq_inv_mul] using h

theorem lipschitz_snd' (u : p.P) : LipschitzWith (1 / 2) fun y => (p.step (u, y)).1 :=
  LipschitzWith.of_dist_le_mul fun y y' => by
    have h := hP.lipschitz₁ (u, y) (u, y')
    simp only [dist_self, zero_add] at h
    simpa [div_eq_inv_mul] using h

theorem lipschitz_fst' (u : p.P) : LipschitzWith (1 / 2) fun y => (p.step (y, u)).2 :=
  LipschitzWith.of_dist_le_mul fun y y' => by
    have h := hP.lipschitz₂ (y, u) (y', u)
    simp only [dist_self, add_zero] at h
    simpa [div_eq_inv_mul] using h

theorem contracting_snd (u : p.P) : ContractingWith (1 / 2) fun y => (p.step (u, y)).2 :=
  ⟨by norm_num, lipschitz_snd hP u⟩

theorem contracting_fst (u : p.P) : ContractingWith (1 / 2) fun y => (p.step (y, u)).1 :=
  ⟨by norm_num, lipschitz_fst hP u⟩

/-- Limits of realizable tuples on a finite graph are realizable. -/
theorem limit {V : Type} [Finite V] {r : V → V → Prop} {u : ℕ → V → p.P} {w : V → p.P}
    (hu : ∀ n, p.Realizable g r (u n)) (hw : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 (w j))) :
    p.Realizable g r w :=
  (hP.closed r).mem_of_tendsto (tendsto_pi_nhds.mpr hw) (Eventually.of_forall hu)

/-- The ladder over a realizable graph and the successors of its
vertices, obtained from the iterates of the ladder starting at the
graph itself. -/
theorem ladder_succ {V : Type} [Finite V] {r : V → V → Prop} {x : V → p.P}
    (hx : p.Realizable g r x) {s : p.P → p.P} (hs : ∀ u, (p.step (u, s u)).2 = s u) :
    p.Realizable g (rung r) (p.join x (s ∘ x)) := by
  have := hP.complete
  let F : (V → p.P) → V → p.P := fun w j => (p.step (x j, w j)).2
  have it : ∀ n, p.Realizable g r (F^[n] x) ∧ p.Realizable g (rung r) (p.join x (F^[n] x)) := by
    intro n
    induction n with
    | zero => exact ⟨hx, hP.ladder hx hx⟩
    | succ n ih =>
      have h : p.Realizable g r (F^[n + 1] x) := by
        rw [Function.iterate_succ_apply']
        exact realizable_comap (fun j => (j, true)) (fun j k e => Or.inl ⟨e, rfl⟩) ih.2
      exact ⟨h, hP.ladder hx h⟩
  have coord : ∀ n j, F^[n] x j = (fun y => (p.step (x j, y)).2)^[n] (x j) := by
    intro n j
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have lim : ∀ j, Tendsto (fun n => F^[n] x j) atTop (𝓝 (s (x j))) := by
    intro j
    have : Nonempty p.P := ⟨x j⟩
    have t := (contracting_snd hP (x j)).tendsto_iterate_fixedPoint (x j)
    rw [← (contracting_snd hP (x j)).fixedPoint_unique (hs (x j))] at t
    simpa only [coord] using t
  refine limit hP (fun n => (it n).2) fun q => ?_
  cases q with
  | mk j b =>
    cases b
    · exact ((lipschitz_snd' hP (x j)).continuous.tendsto _).comp (lim j)
    · exact ((lipschitz_snd hP (x j)).continuous.tendsto _).comp (lim j)

/-- The ladder over the predecessors of the vertices of a realizable
graph and the graph itself. -/
theorem ladder_pred {V : Type} [Finite V] {r : V → V → Prop} {x : V → p.P}
    (hx : p.Realizable g r x) {s : p.P → p.P} (hs : ∀ u, (p.step (s u, u)).1 = s u) :
    p.Realizable g (rung r) (p.join (s ∘ x) x) := by
  have := hP.complete
  let F : (V → p.P) → V → p.P := fun w j => (p.step (w j, x j)).1
  have it : ∀ n, p.Realizable g r (F^[n] x) ∧ p.Realizable g (rung r) (p.join (F^[n] x) x) := by
    intro n
    induction n with
    | zero => exact ⟨hx, hP.ladder hx hx⟩
    | succ n ih =>
      have h : p.Realizable g r (F^[n + 1] x) := by
        rw [Function.iterate_succ_apply']
        exact realizable_comap (fun j => (j, false)) (fun j k e => Or.inl ⟨e, rfl⟩) ih.2
      exact ⟨h, hP.ladder h hx⟩
  have coord : ∀ n j, F^[n] x j = (fun y => (p.step (y, x j)).1)^[n] (x j) := by
    intro n j
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have lim : ∀ j, Tendsto (fun n => F^[n] x j) atTop (𝓝 (s (x j))) := by
    intro j
    have : Nonempty p.P := ⟨x j⟩
    have t := (contracting_fst hP (x j)).tendsto_iterate_fixedPoint (x j)
    rw [← (contracting_fst hP (x j)).fixedPoint_unique (hs (x j))] at t
    simpa only [coord] using t
  refine limit hP (fun n => (it n).2) fun q => ?_
  cases q with
  | mk j b =>
    cases b
    · exact ((lipschitz_fst hP (x j)).continuous.tendsto _).comp (lim j)
    · exact ((lipschitz_fst' hP (x j)).continuous.tendsto _).comp (lim j)

/-- Two realizable paths on an interval agreeing at one position agree
everywhere on it, since realizable edges form an isometric partial
bijection. -/
theorem agree {z w : ℤ → p.P} {m n : ℤ} (hz : Win p g z (Set.Icc m n))
    (hw : Win p g w (Set.Icc m n)) {i : ℤ} (hi : i ∈ Set.Icc m n) (h : w i = z i) :
    ∀ j ∈ Set.Icc m n, w j = z j := by
  have step : ∀ j, m ≤ j → j + 1 ≤ n → dist (w j) (z j) = dist (w (j + 1)) (z (j + 1)) := by
    intro j hj hj'
    have e : stride (⟨j, hj, by omega⟩ : Set.Icc m n) ⟨j + 1, by omega, hj'⟩ := rfl
    exact hP.isometry (edge_of hw e) (edge_of hz e)
  have hi₁ := hi.1
  have hi₂ := hi.2
  have up : ∀ j, i ≤ j → j ≤ n → dist (w j) (z j) = 0 := by
    intro j hj
    induction j, hj using Int.leInduction with
    | base => intro _; rw [h, dist_self]
    | succ j hj ih => intro hn; rw [← step j (by omega) hn, ih (by omega)]
  have down : ∀ j ≤ i, m ≤ j → dist (w j) (z j) = 0 := by
    intro j hj
    induction j, hj using Int.leInductionDown with
    | base => intro _; rw [h, dist_self]
    | pred j hj ih =>
      intro hm
      rw [step (j - 1) hm (by omega), sub_add_cancel, ih (by omega)]
  intro j hj
  rcases le_total i j with hij | hij
  · exact dist_eq_zero.mp (up j hij hj.2)
  · exact dist_eq_zero.mp (down j hij hj.1)

/-- Forward extension of a realizable path on an interval. -/
theorem forward {s : p.P → p.P} (hs : ∀ u, (p.step (u, s u)).2 = s u) {z : ℤ → p.P}
    {m n : ℤ} (hmn : m ≤ n) (hz : Win p g z (Set.Icc m n)) {i : ℤ} (hi : i ∈ Set.Icc m n)
    (h : (p.step (z i, s (z i))).1 = z i) (hn : z (n + 1) = s (z n)) :
    Win p g z (Set.Icc m (n + 1)) := by
  have L := ladder_succ hP hz hs
  have hw : Win p g (fun j => (p.step (z j, s (z j))).1) (Set.Icc m n) :=
    realizable_comap (fun j => (j, false)) (fun j k e => Or.inl ⟨e, rfl⟩) L
  have A := agree hP hz hw hi h
  let f : Set.Icc m (n + 1) → Set.Icc m n × Bool := fun j =>
    if hj : (j : ℤ) ≤ n then (⟨j, j.2.1, hj⟩, false) else (⟨n, hmn, le_rfl⟩, true)
  have hf : ∀ j k, stride j k → rung stride (f j) (f k) := by
    rintro ⟨j, hj₁, hj₂⟩ ⟨k, hk₁, hk₂⟩ (e : k = j + 1)
    by_cases hkn : k ≤ n
    · have hjn : j ≤ n := by omega
      simp only [f, hjn, hkn, ↓reduceDIte]
      exact Or.inl ⟨e, rfl⟩
    · have hjn : j ≤ n := by omega
      simp only [f, hjn, hkn, ↓reduceDIte]
      exact Or.inr ⟨Subtype.ext (by simp only; omega), rfl, rfl⟩
  have R := realizable_comap f hf L
  convert R using 1
  funext ⟨j, hj₁, hj₂⟩
  by_cases hjn : j ≤ n
  · simp only [Function.comp_apply, f, hjn, ↓reduceDIte, Cabin.join, Bool.cond_false]
    exact (A j ⟨hj₁, hjn⟩).symm
  · simp only [Function.comp_apply, f, hjn, ↓reduceDIte, Cabin.join, Bool.cond_true]
    rw [hs, ← hn]
    congr 1
    omega

/-- Backward extension of a realizable path on an interval. -/
theorem backward {s : p.P → p.P} (hs : ∀ u, (p.step (s u, u)).1 = s u) {z : ℤ → p.P}
    {m n : ℤ} (hmn : m ≤ n) (hz : Win p g z (Set.Icc m n)) {i : ℤ} (hi : i ∈ Set.Icc m n)
    (h : (p.step (s (z i), z i)).2 = z i) (hm : z (m - 1) = s (z m)) :
    Win p g z (Set.Icc (m - 1) n) := by
  have L := ladder_pred hP hz hs
  have hw : Win p g (fun j => (p.step (s (z j), z j)).2) (Set.Icc m n) :=
    realizable_comap (fun j => (j, true)) (fun j k e => Or.inl ⟨e, rfl⟩) L
  have A := agree hP hz hw hi h
  let f : Set.Icc (m - 1) n → Set.Icc m n × Bool := fun j =>
    if hj : m ≤ (j : ℤ) then (⟨j, hj, j.2.2⟩, true) else (⟨m, le_rfl, hmn⟩, false)
  have hf : ∀ j k, stride j k → rung stride (f j) (f k) := by
    rintro ⟨j, hj₁, hj₂⟩ ⟨k, hk₁, hk₂⟩ (e : k = j + 1)
    by_cases hjm : m ≤ j
    · have hkm : m ≤ k := by omega
      simp only [f, hjm, hkm, ↓reduceDIte]
      exact Or.inl ⟨e, rfl⟩
    · have hkm : m ≤ k := by omega
      simp only [f, hjm, hkm, ↓reduceDIte]
      exact Or.inr ⟨Subtype.ext (by simp only; omega), rfl, rfl⟩
  have R := realizable_comap f hf L
  convert R using 1
  funext ⟨j, hj₁, hj₂⟩
  by_cases hjm : m ≤ j
  · simp only [Function.comp_apply, f, hjm, ↓reduceDIte, Cabin.join, Bool.cond_true]
    exact (A j ⟨hjm, hj₂⟩).symm
  · simp only [Function.comp_apply, f, hjm, ↓reduceDIte, Cabin.join, Bool.cond_false]
    rw [hs, ← hm]
    congr 1
    omega

/-- [A, §G.6, lines 13007–13030]. A path in `𝒫` indexed by `ℤ`, with
`S` at positions 0 and 1, realizable on every interval. -/
theorem extension : ∃ z : ℤ → p.P, (z 0, z 1) = p.seed a ∧
    ∀ n : ℕ, Win p g z (Set.Icc (-(n : ℤ)) (n + 1)) := by
  have := hP.complete
  set S := p.seed a
  have : Nonempty p.P := ⟨S.1⟩
  let s : p.P → p.P := fun u => ContractingWith.fixedPoint _ (contracting_snd hP u)
  let t : p.P → p.P := fun u => ContractingWith.fixedPoint _ (contracting_fst hP u)
  have hs : ∀ u, (p.step (u, s u)).2 = s u := fun u =>
    ContractingWith.fixedPoint_isFixedPt (contracting_snd hP u)
  have ht : ∀ u, (p.step (t u, u)).1 = t u := fun u =>
    ContractingWith.fixedPoint_isFixedPt (contracting_fst hP u)
  have fix : p.step S = S := hP.fixes
  have s₁ : s S.1 = S.2 := ((contracting_snd hP S.1).fixedPoint_unique
    (show (p.step (S.1, S.2)).2 = S.2 by rw [fix])).symm
  have t₂ : t S.2 = S.1 := ((contracting_fst hP S.2).fixedPoint_unique
    (show (p.step (S.1, S.2)).1 = S.1 by rw [fix])).symm
  let z : ℤ → p.P := fun j => if 0 ≤ j then s^[j.toNat] S.1 else t^[(-j).toNat] S.1
  have z0 : z 0 = S.1 := rfl
  have z1 : z 1 = S.2 := by simp [z, s₁]
  have zs : ∀ j : ℤ, 0 ≤ j → z (j + 1) = s (z j) := by
    intro j hj
    simp only [z, hj, show (0 : ℤ) ≤ j + 1 by omega, ↓reduceIte]
    rw [Int.toNat_add hj zero_le_one, Int.toNat_one, Function.iterate_succ_apply']
  have zt : ∀ j : ℤ, j ≤ 0 → z (j - 1) = t (z j) := by
    intro j hj
    rcases hj.lt_or_eq with hj | rfl
    · simp only [z, show ¬ (0 : ℤ) ≤ j - 1 by omega, show ¬ (0 : ℤ) ≤ j by omega, ↓reduceIte]
      rw [show -(j - 1) = -j + 1 by ring, Int.toNat_add (by omega) zero_le_one, Int.toNat_one,
        Function.iterate_succ_apply']
    · simp [z]
  refine ⟨z, by rw [z0, z1], fun n => ?_⟩
  have base : Win p g z (Set.Icc 0 1) := by
    have e := hP.horizontal S
    rw [fix] at e
    have e' := realizable_comap (r' := stride) (fun j : Set.Icc (0 : ℤ) 1 => decide ((j : ℤ) = 1))
      (by
        rintro ⟨j, hj⟩ ⟨k, hk⟩ (e : k = j + 1)
        have : j = 0 := by simp only [Set.mem_Icc] at hj hk; omega
        subst this
        simp only [zero_add] at e
        subst e
        exact ⟨rfl, rfl⟩) e
    convert e' using 1
    funext ⟨j, hj⟩
    simp only [Set.mem_Icc] at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp only [Function.comp_apply, show decide ((0 : ℤ) = 1) = false from by decide,
        Bool.cond_false, z0]
    · simp only [Function.comp_apply, decide_true, Bool.cond_true, z1]
  induction n with
  | zero => simpa using base
  | succ n ih =>
    have f := forward hP hs (by omega) ih (i := 0) (by constructor <;> omega)
      (by rw [z0, s₁, fix]) (zs _ (by omega))
    have b := backward hP ht (by omega) f (i := 1) (by constructor <;> omega)
      (by rw [z1, t₂, fix]) (zt _ (by omega))
    convert b using 3 <;> push_cast <;> ring

end Ladder

end Extension

/-! ## Lemma G.7 and the ladder -/

namespace Setting

variable {C : ℝ} {Z : ThermalSequence ℕ} {a : Activation Z.B} (h : Setting C Z a)

/-- **Large, needs further decomposition.** [A, proof of Lemma G.7
(`lem:heat-paths`), lines 12957–12973]. `𝒫` is complete: for a Cauchy
sequence choose representatives and diagonalize, letting the index
tend to infinity slowly with `k`. -/
theorem complete (p : Cabin h.o) (hp : p.Exact) : CompleteSpace p.P := by
  sorry

/-- **Large, needs further decomposition.** [A, proof of Lemma G.7
(`lem:heat-paths`), lines 12957–12973]. For each finite graph the
realizable vertex tuples form a closed subset: for a convergent
sequence of realizable tuples choose simultaneous representatives and
diagonalize, exhausting the tests against earlier representatives at
all positive rational shifts. -/
theorem closed (p : Cabin h.o) (hp : p.Exact) {V : Type} [Finite V] (r : V → V → Prop) :
    IsClosed {x | p.Realizable Vec.gauge r x} := by
  sorry

/-- **Large, needs further decomposition.** [A, proof of Lemma G.7
(`lem:heat-paths`), lines 12975–12977], with (G3) (`eq:G3`). The
realizable single edges define an isometric partial bijection of `𝒫`:
the `ρ` distance of the sources of two realizable edges equals that of
their targets, since all representatives are slow. -/
theorem isometry (p : Cabin h.o) (hp : p.Exact) {x y x' y' : p.P}
    (e : p.Edge Vec.gauge x y) (e' : p.Edge Vec.gauge x' y') : dist x x' = dist y y' := by
  sorry

/-- **Large, needs further decomposition.** [A, §G.6, lines 12957–12973
and 13025–13030]. Choosing one representative at every vertex at once:
a path in `𝒫` indexed by `ℤ` that is realizable on every finite interval
is realizable on all of `ℤ`. This is the diagonalization in the proof
of Lemma G.7, with countably many vertices. -/
theorem windows (p : Cabin h.o) (hp : p.Exact) (z : ℤ → p.P)
    (hz : ∀ n : ℕ, Win p Vec.gauge z (Set.Icc (-(n : ℤ)) n)) :
    Win p Vec.gauge z Set.univ := by
  sorry

/-- [A, Lemma G.7 (`lem:heat-paths`) and lines 12991–13005]. -/
theorem paths (p : Cabin h.o) (hp : p.Exact) : p.Paths Vec.gauge a := by
  sorry

end Setting

/-- **Large, needs further decomposition.** [A, §G.6, lines 12923–13030]:
the metric `ρ` on slow nodes and the space `𝒫` (lines 12933–12947),
Lemma G.7 (`lem:heat-paths`, lines 12956–12989), the ladder
(lines 12991–13005) and the extension by Banach's fixed point
(lines 13007–13030).

For every large stop parameter `C`, the kept nodes of the oven
`(K, C)` have the exact metric quotient `𝒫` (`Cabin.Exact`), and a
path in `𝒫` indexed by all of `ℤ`, at the clamped pair `S` in
positions 0 and 1, is realized by kept representatives with every
consecutive pair of low cost. [A] obtains paths as long as desired
in both directions. Choosing one representative at every vertex at
once is the diagonalization in the proof of Lemma G.7; openai/math
states this step as `Cabin.Spine`. -/
theorem spine : ∀ᶠ C in atTop, ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
    a.TracedActivation Z.K CuspComparison.bound →
    (∃ R : LevelThreeModel, a.Theta Z.K R.p) →
    ∃ p : Cabin (Oven.mk Z.K C), p.Exact ∧
      ∃ (v : runway.s → p.P) (y : runway.s → Stick Z.B),
        p.Realizes Vec.gauge stride y v ∧ p.Anchored a runway v := by
  filter_upwards [setting] with C hC
  intro Z a hZ ht hR
  have h := hC Z a hZ ht hR
  refine ⟨cabin h.o h.laws, cabin_exact _ _, ?_⟩
  obtain ⟨z, hz, hw⟩ := Ladder.extension (h.paths _ (cabin_exact _ _))
  obtain ⟨y, hy⟩ := h.windows _ (cabin_exact _ _) z fun n =>
    win_mono (fun j (hj : j ∈ Set.Icc _ _) => (⟨hj.1, by have := hj.2; omega⟩ :
      j ∈ Set.Icc _ _)) (hw n)
  exact ⟨fun j => z j, y, hy, hz⟩

end

end SectionConjecture.LogBound.GridInputs
