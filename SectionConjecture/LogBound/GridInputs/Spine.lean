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
private local instance : FullBandLaws := FullBandLaws.holds
private local instance : Compass := Compass.holds
private local instance : Kinetic := Kinetic.holds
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

/-- Distances in an exact `𝒫` are the `ρ` distances of representatives. -/
theorem dist_send {p : Cabin h.o} (hp : p.Exact) {x y : Stick Z.B} (hx : h.o.Kept x)
    (hy : h.o.Kept y) : dist (p.send x) (p.send y) = (h.o.gapDist x y).toReal := by
  rw [dist_edist, hp.dist hx hy]

/-- **Large, needs further decomposition.** [A, proof of Lemma G.7
(`lem:heat-paths`), lines 12975–12977], with (G3) (`eq:G3`). The
realizable single edges define an isometric partial bijection of `𝒫`:
the `ρ` distance of the sources of two realizable edges equals that of
their targets, since all representatives are slow. -/
theorem isometry (p : Cabin h.o) (hp : p.Exact) {x y x' y' : p.P}
    (e : p.Edge Vec.gauge x y) (e' : p.Edge Vec.gauge x' y') : dist x x' = dist y y' := by
  obtain ⟨u, hu⟩ := e
  obtain ⟨v, hv⟩ := e'
  have sw {u : Bool → Stick Z.B} {w : Bool → p.P}
      (hu : p.Realizes Vec.gauge (fun j k => j = false ∧ k = true) u w) :
      SweepEstimates.Sweepable Vec.gauge Z.B.U Z.K.height (u false) (u true) := by
    obtain ⟨b, hb⟩ := clamp_close C
    have cl (j : Bool) (i : ℕ) := (hu.kept j).toSlow.clamped i
    have nest (j : Bool) : ∃ b, ∀ᶠ i in Z.B.U, (u j i).Maxwell ∧ (u j i).Close b (Z.K.height i) :=
      ⟨b, .of_forall fun i => ⟨(cl j i).maxwell, by
        obtain ⟨z, -, hz⟩ := cl j i
        exact hz ▸ hb (h.pilot.high i) z⟩⟩
    exact ⟨nest false, nest true,
      .of_forall fun i => ((cl false i).edge (cl true i) (h.pilot.high i)).2.2,
      hu.cost ⟨rfl, rfl⟩⟩
  have su := sw hu
  have sv := sw hv
  have hk := Soil.of_trace h.traced.trace
  have hP : Vec.Matches Vec.gauge := Vec.Meter.canonical
  have congr {x₁ y₁ x₂ y₂ : Stick Z.B} (k₁ : h.o.Kept x₁) (l₁ : h.o.Kept y₁)
      (k₂ : h.o.Kept x₂) (l₂ : h.o.Kept y₂)
      (e : ∀ s, 0 ≤ s → x₁.obj.Dshift s y₁.obj = x₂.obj.Dshift s y₂.obj) :
      h.o.gap x₁ y₁ = h.o.gap x₂ y₂ := by
    simp only [gap_eq]
    refine iSup_congr fun s => iSup_congr fun hs => ?_
    have fin : shiftLim h.o s x₁ y₁ ≠ ⊤ :=
      ne_top_of_le_ne_top (h.near k₁ l₁).ne
        ((shiftLim_le_gap h.o hs _ _).trans le_self_add)
    rw [← ENNReal.ofReal_toReal fin] at ⊢
    have e₁ := (h.shiftLim_iff k₁.toSlow l₁.toSlow hs.le ENNReal.toReal_nonneg).mp
      (ENNReal.ofReal_toReal fin).symm
    exact ((h.shiftLim_iff k₂.toSlow l₂.toSlow hs.le ENNReal.toReal_nonneg).mpr
      ((e s hs.le).symm.trans e₁)).symm
  have g₁ := congr (hu.kept false) (hv.kept false) (hu.kept true) (hv.kept true)
    fun s hs => su.Dshift hP hk sv hs
  have g₂ := congr (hv.kept false) (hu.kept false) (hv.kept true) (hu.kept true)
    fun s hs => sv.Dshift hP hk su hs
  have a₁ : p.send (u false) = x := hu.send false
  have a₂ : p.send (u true) = y := hu.send true
  have b₁ : p.send (v false) = x' := hv.send false
  have b₂ : p.send (v true) = y' := hv.send true
  rw [← a₁, ← a₂, ← b₁, ← b₂,
    h.dist_send hp (hu.kept false) (hv.kept false), h.dist_send hp (hu.kept true) (hv.kept true),
    Oven.gapDist, Oven.gapDist, g₁, g₂]

/-- **Large, needs further decomposition.** [A, §G.6, lines 12957–12973
and 13025–13030]. Choosing one representative at every vertex at once:
a path in `𝒫` indexed by `ℤ` that is realizable on every finite interval
is realizable on all of `ℤ`. This is the diagonalization in the proof
of Lemma G.7, with countably many vertices. -/
theorem windows (p : Cabin h.o) (hp : p.Exact) (z : ℤ → p.P)
    (hz : ∀ n : ℕ, Win p Vec.gauge z (Set.Icc (-(n : ℤ)) n)) :
    Win p Vec.gauge z Set.univ := by
  sorry

/-- [A, lines 12991–13005], with Lemma G.6 (`lem:parallel-energy`).
The column estimate: `ℛ` applied across two rows keeps both column
edges of low cost. -/
theorem column {x y x' y' : Stick Z.B} (hx : h.o.Slow x) (hy : h.o.Slow y)
    (hx' : h.o.Slow x') (hy' : h.o.Slow y') (ex : Vec.gauge.LowCost Z.K x x')
    (ey : Vec.gauge.LowCost Z.K y y') :
    Vec.gauge.LowCost Z.K (h.o.R (x, y)).1 (h.o.R (x', y')).1 ∧
      Vec.gauge.LowCost Z.K (h.o.R (x, y)).2 (h.o.R (x', y')).2 := by
  have c (i : ℕ) := h.pilot.compares (X := (x, y)) (Y := (x', y')) hx hy hx' hy' i
  have hP : Vec.Matches Vec.gauge := Vec.Meter.canonical
  have f (i : ℕ) : 0 ≤ h.o.k i / h.o.r i :=
    div_nonneg (zero_le_one.trans (h.pilot.high i)) (h.pilot.rp i).le
  have n₁ (i : ℕ) := (Vec.Meter.atA hP).nonneg (c i).orbit1
  have n₂ (i : ℕ) := (Vec.Meter.atA hP).nonneg (c i).orbit2
  have g := (ex.add ey).add (h.pilot.error_limit (E := error))
  simp only [add_zero] at g
  have b (i : ℕ) := mul_le_mul_of_nonneg_left (c i).cost (f i)
  constructor
  · refine squeeze_zero (fun i => mul_nonneg (f i) (n₁ i)) (fun i => ?_) g
    have := b i
    have := mul_nonneg (f i) (n₂ i)
    simp only [mul_add] at *
    linarith
  · refine squeeze_zero (fun i => mul_nonneg (f i) (n₂ i)) (fun i => ?_) g
    have := b i
    have := mul_nonneg (f i) (n₁ i)
    simp only [mul_add] at *
    linarith

/-- [A, Lemma G.7]. The map induced by `ℛ` fixes `S`, which `ℛ` fixes
in macroscopic order (§G.5). -/
theorem fixes {p : Cabin h.o} (hp : p.Exact) : p.step (p.seed a) = p.seed a := by
  obtain ⟨s₁, s₂⟩ := h.seed_kept
  obtain ⟨k₁, k₂, e⟩ := hp.map s₁ s₂
  have ss := h.pilot.preserves s₁.toSlow s₂.toSlow
  rw [Cabin.seed, e]
  refine Prod.ext ?_ ?_
  · rw [← edist_eq_zero, hp.dist k₁ s₁]
    exact h.gap_together ss.1 s₁.toSlow h.pilot.stable.1
  · rw [← edist_eq_zero, hp.dist k₂ s₂]
    exact h.gap_together ss.2 s₂.toSlow h.pilot.stable.2

/-- [A, Lemma G.7]. The outputs of the map induced by `ℛ` form a
realizable edge, by the final estimate of §G.5. -/
theorem horizontal {p : Cabin h.o} (hp : p.Exact) (x : p.P × p.P) :
    p.Edge Vec.gauge (p.step x).1 (p.step x).2 := by
  obtain ⟨u, v⟩ := x
  obtain ⟨x, hx, rfl⟩ := hp.onto u
  obtain ⟨y, hy, rfl⟩ := hp.onto v
  obtain ⟨k₁, k₂, e⟩ := hp.map hx hy
  rw [e]
  refine ⟨fun b => cond b (h.o.R (x, y)).2 (h.o.R (x, y)).1, fun b => ?_, fun b => ?_, ?_⟩
  · cases b
    exacts [k₁, k₂]
  · cases b <;> rfl
  · rintro j k ⟨rfl, rfl⟩
    exact h.pilot.step_low hx.toSlow hy.toSlow

/-- [A, Lemma G.7]. Each component of the map induced by `ℛ` is
`1/2`-Lipschitz for the sum metric: `ℛ` contracts the sum of the two
distances, and the two output distances agree by the isometry. -/
theorem lipschitz {p : Cabin h.o} (hp : p.Exact) (x y : p.P × p.P) :
    dist (p.step x).1 (p.step y).1 ≤ (dist x.1 y.1 + dist x.2 y.2) / 2 ∧
      dist (p.step x).2 (p.step y).2 ≤ (dist x.1 y.1 + dist x.2 y.2) / 2 := by
  have iso := h.isometry p hp (h.horizontal hp x) (h.horizontal hp y)
  obtain ⟨u, v⟩ := x
  obtain ⟨u', v'⟩ := y
  obtain ⟨x, hx, rfl⟩ := hp.onto u
  obtain ⟨y, hy, rfl⟩ := hp.onto v
  obtain ⟨x', hx', rfl⟩ := hp.onto u'
  obtain ⟨y', hy', rfl⟩ := hp.onto v'
  obtain ⟨k₁, k₂, e⟩ := hp.map hx hy
  obtain ⟨k₁', k₂', e'⟩ := hp.map hx' hy'
  simp only [e, e'] at iso ⊢
  rw [h.dist_send hp k₁ k₁', h.dist_send hp k₂ k₂'] at iso ⊢
  rw [h.dist_send hp hx hx', h.dist_send hp hy hy']
  have c := h.contraction hx.toSlow hy.toSlow hx'.toSlow hy'.toSlow
  have c' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(h.near hx hx').ne,
    (h.near hy hy').ne⟩) c
  rw [ENNReal.toReal_add (h.near k₁ k₁').ne (h.near k₂ k₂').ne,
    ENNReal.toReal_add (h.near hx hx').ne (h.near hy hy').ne] at c'
  constructor <;> linarith

/-- [A, lines 12991–13005]. The ladder over two realized graphs, with
the outputs of `ℛ` as representatives. -/
theorem lift {p : Cabin h.o} (hp : p.Exact) {V : Type} {r : V → V → Prop}
    {x y : V → Stick Z.B} {u v : V → p.P} (hu : p.Realizes Vec.gauge r x u)
    (hv : p.Realizes Vec.gauge r y v) :
    p.Realizes Vec.gauge (rung r)
      (fun i => let z := h.o.R (x i.1, y i.1); cond i.2 z.2 z.1) (p.join u v) := by
  have m (j : V) := hp.map (hu.kept j) (hv.kept j)
  refine ⟨fun ⟨j, b⟩ => ?_, fun ⟨j, b⟩ => ?_, ?_⟩
  · cases b
    exacts [(m j).1, (m j).2.1]
  · simp only [Cabin.join, ← hu.send j, ← hv.send j, (m j).2.2]
    cases b <;> rfl
  · rintro ⟨j, b⟩ ⟨k, b'⟩ (⟨e, hb⟩ | ⟨hjk, hb, hb'⟩)
    · simp only at hb e
      subst hb
      have c := h.column (hu.kept j).toSlow (hv.kept j).toSlow (hu.kept k).toSlow
        (hv.kept k).toSlow (hu.cost e) (hv.cost e)
      cases b
      exacts [c.1, c.2]
    · simp only at hjk hb hb'
      subst hjk hb hb'
      exact h.pilot.step_low (hu.kept j).toSlow (hv.kept j).toSlow

/-- [A, Lemma G.7 (`lem:heat-paths`) and lines 12991–13005]. -/
theorem paths (p : Cabin h.o) (hp : p.Exact) : p.Paths Vec.gauge a where
  complete := h.complete p hp
  closed r := h.closed p hp r
  isometry e e' := h.isometry p hp e e'
  fixes := h.fixes hp
  horizontal := h.horizontal hp
  lipschitz₁ x y := (h.lipschitz hp x y).1
  lipschitz₂ x y := (h.lipschitz hp x y).2
  lift hu hv := h.lift hp hu hv
  ladder := by
    rintro V r u v ⟨x, hu⟩ ⟨y, hv⟩
    exact ⟨_, h.lift hp hu hv⟩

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
