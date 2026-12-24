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

/-! ## Diagonal choices -/

/-- An ultrafilter on `ℕ` along which a real sequence tends to infinity
contains every final segment. -/
theorem eventually_ge {U : Ultrafilter ℕ} {f : ℕ → ℝ} (hf : Tendsto f U atTop) (M : ℕ) :
    ∀ᶠ i in U, M ≤ i := by
  filter_upwards [hf.eventually_gt_atTop (∑ j ∈ Finset.range M, |f j|)] with i hi
  by_contra hlt
  have := Finset.single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg _)
    (Finset.mem_range.mpr (not_le.mp hlt))
  linarith [le_abs_self (f i)]

/-- Diagonal choice of stages: if each stage condition holds along `U`,
some stage function tends to infinity along `U` and meets its own stage
condition along `U`. -/
theorem diag {U : Ultrafilter ℕ} {f : ℕ → ℝ} (hf : Tendsto f U atTop) {P : ℕ → ℕ → Prop}
    (hP : ∀ m, ∀ᶠ i in U, P m i) :
    ∃ k : ℕ → ℕ, Tendsto k U atTop ∧ ∀ᶠ i in U, P (k i) i := by
  classical
  have hQ (m : ℕ) : ∀ᶠ i in U, ∀ m' ∈ Set.Iic m, P m' i :=
    (Filter.eventually_all_finite (Set.finite_Iic m)).mpr fun m' _ => hP m'
  refine ⟨fun i => Nat.findGreatest (fun m => ∀ m' ∈ Set.Iic m, P m' i) i, ?_, ?_⟩
  · refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [hQ M, eventually_ge hf M] with i hi hM
    exact Nat.le_findGreatest hM hi
  · filter_upwards [hQ 0] with i hi
    exact Nat.findGreatest_spec (P := fun m => ∀ m' ∈ Set.Iic m, P m' i) (Nat.zero_le i) hi _
      (Set.mem_Iic.mpr le_rfl)

/-- The shifted defect at shift `1/(n+1)`, in macroscopic units. -/
abbrev test (n : ℕ) (x y : Stick Z.B) (i : ℕ) : ℝ≥0∞ :=
  (x i).Ds (1 / (n + 1)) (y i) / ENNReal.ofReal (h.o.r i)

/-- A bound on a one-sided gap bounds the shifted defects along `U`. -/
theorem test_lt {x y : Stick Z.B} {c : ℝ≥0∞} (hc : h.o.gap x y < c) (n : ℕ) :
    ∀ᶠ i in Z.B.U, h.test n x y i < c :=
  (tendsto_limUnder _).eventually_lt_const
    ((shiftLim_le_gap h.o Nat.one_div_pos_of_nat x y).trans_lt hc)

/-- Bounds on the shifted defects along `U` bound the one-sided gap. -/
theorem gap_le_of_test {x y : Stick Z.B} {c : ℝ≥0∞}
    (H : ∀ n : ℕ, ∀ᶠ i in Z.B.U, h.test n x y i ≤ c) : h.o.gap x y ≤ c := by
  rw [gap_eq]
  refine iSup₂_le fun s hs => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs
  exact (shiftLim_anti h.o Nat.one_div_pos_of_nat.le hn.le x y).trans
    (le_of_tendsto (tendsto_limUnder _) (H n))

/-- Arbitrarily small shifted defects along `U` give a vanishing gap. -/
theorem gap_zero_of_test {x y : Stick Z.B}
    (H : ∀ n : ℕ, ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ i in Z.B.U, h.test n x y i ≤ δ) :
    h.o.gap x y = 0 :=
  le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => by
    rw [zero_add]
    exact h.gap_le_of_test fun n => H n δ (by exact_mod_cast hδ)) bot_le

/-- A diagonal choice among slow nodes is slow once its distance to the
wick is small at the chosen stage. -/
theorem slow_diag {c : ℕ → Stick Z.B} (hc : ∀ m, h.o.Slow (c m)) {k : ℕ → ℕ}
    (hk : Tendsto k Z.B.U atTop)
    (hl : ∀ᶠ i in Z.B.U,
      dist (c (k i) i) (wick Z.B i) / h.o.r i ^ (3 / 4 : ℝ) < 1 / (k i + 1)) :
    h.o.Slow fun i => c (k i) i where
  clamped i := (hc (k i)).clamped i
  little := by
    refine squeeze_zero' (.of_forall fun i => ?_) (hl.mono fun i hi => hi.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk)
    exact div_nonneg dist_nonneg (Real.rpow_nonneg (h.pilot.rp i).le _)

/-- A diagonal choice of edges has low cost once its cost is small at
the chosen stage. -/
theorem cost_diag {c d : ℕ → Stick Z.B} {k : ℕ → ℕ} (hk : Tendsto k Z.B.U atTop)
    (hl : ∀ᶠ i in Z.B.U, |h.o.K.height i / Real.log (h.o.K.height i) *
      Vec.gauge.H (c (k i) i) (d (k i) i)| < 1 / (k i + 1)) :
    Vec.gauge.LowCost h.o.K (fun i => c (k i) i) (fun i => d (k i) i) :=
  squeeze_zero_norm' (hl.mono fun i hi => by rw [Real.norm_eq_abs]; exact hi.le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk)

/-- [A, proof of Lemma G.7 (`lem:heat-paths`), lines 12957–12973].
Diagonalization. Let candidates `c m j` at stages `m` approach kept
nodes `y j`, where the vertices of stage `m` form a finite set `D m`
that eventually contains each vertex, with low cost along the edges
inside each stage. Taking at index `i` the candidates of a slowly
growing stage realizes the graph at the points of the `y j`. -/
theorem realizes_diag {V : Type} (r : V → V → Prop) (c : ℕ → V → Stick Z.B)
    (y : V → Stick Z.B) (D : ℕ → Set V) (ε : ℕ → ℝ≥0∞)
    (hc : ∀ m j, h.o.Slow (c m j)) (hy : ∀ j, h.o.Kept (y j)) (hD : ∀ m, (D m).Finite)
    (hD' : ∀ j, ∀ᶠ m in atTop, j ∈ D m) (hε : Tendsto ε atTop (𝓝 0))
    (h₁ : ∀ m, ∀ j ∈ D m, h.o.gap (c m j) (y j) < ε m)
    (h₂ : ∀ m, ∀ j ∈ D m, h.o.gap (y j) (c m j) < ε m)
    (h₃ : ∀ m, ∀ j ∈ D m, ∀ l ∈ D m, r j l → Vec.gauge.LowCost h.o.K (c m j) (c m l))
    (p : Cabin h.o) (hp : p.Exact) :
    p.Realizable Vec.gauge r fun j => p.send (y j) := by
  let P : ℕ → ℕ → Prop := fun m i =>
    (∀ j ∈ D m, dist (c m j i) (wick Z.B i) / h.o.r i ^ (3 / 4 : ℝ) < 1 / (m + 1)) ∧
    (∀ j ∈ D m, ∀ n ∈ Set.Iic m,
      h.test n (c m j) (y j) i < ε m ∧ h.test n (y j) (c m j) i < ε m) ∧
    (∀ j ∈ D m, ∀ l ∈ D m, r j l → |h.o.K.height i / Real.log (h.o.K.height i) *
      Vec.gauge.H (c m j i) (c m l i)| < 1 / (m + 1))
  have hP (m : ℕ) : ∀ᶠ i in Z.B.U, P m i := by
    refine (((Filter.eventually_all_finite (hD m)).mpr fun j _ => ?_).and
      (((Filter.eventually_all_finite (hD m)).mpr fun j hj =>
        (Filter.eventually_all_finite (Set.finite_Iic m)).mpr fun n _ => ?_).and
      ((Filter.eventually_all_finite (hD m)).mpr fun j hj =>
        (Filter.eventually_all_finite (hD m)).mpr fun l hl => ?_)))
    · exact (hc m j).little.eventually (gt_mem_nhds Nat.one_div_pos_of_nat)
    · exact (h.test_lt (h₁ m j hj) n).and (h.test_lt (h₂ m j hj) n)
    · by_cases hr : r j l
      · exact ((Metric.tendsto_nhds.mp (h₃ m j hj l hl hr)) _ Nat.one_div_pos_of_nat).mono
          fun i hi _ => by rwa [Real.dist_0_eq_abs] at hi
      · exact .of_forall fun i hr' => absurd hr' hr
  obtain ⟨k, hk, hkP⟩ := diag h.o.tends hP
  have mem (j : V) : ∀ᶠ i in Z.B.U, j ∈ D (k i) := hk.eventually (hD' j)
  have zero (j : V) (n : ℕ) (δ : ℝ≥0∞) (hδ : 0 < δ) :
      ∀ᶠ i in Z.B.U, h.test n (fun i => c (k i) j i) (y j) i ≤ δ ∧
        h.test n (y j) (fun i => c (k i) j i) i ≤ δ := by
    filter_upwards [hkP, mem j, hk.eventually (eventually_ge_atTop n),
      (hε.comp hk).eventually (gt_mem_nhds hδ)] with i hi hj hn hδ'
    have t := hi.2.1 j hj n hn
    exact ⟨(t.1.trans hδ').le, (t.2.trans hδ').le⟩
  have slow (j : V) : h.o.Slow fun i => c (k i) j i :=
    h.slow_diag (c := fun m => c m j) (fun m => hc m j) hk
      (by filter_upwards [hkP, mem j] with i hi hj using hi.1 j hj)
  have dist0 (j : V) : h.o.gapDist (fun i => c (k i) j i) (y j) = 0 := by
    rw [Oven.gapDist, h.gap_zero_of_test fun n δ hδ => (zero j n δ hδ).mono fun _ hi => hi.1,
      h.gap_zero_of_test fun n δ hδ => (zero j n δ hδ).mono fun _ hi => hi.2, add_zero]
  have kept (j : V) : h.o.Kept fun i => c (k i) j i :=
    ⟨slow j, ((h.dist_triangle _ (y j) _).trans_lt (by
      rw [dist0, zero_add]
      exact (hy j).near))⟩
  refine ⟨fun j i => c (k i) j i, kept, fun j => ?_, fun {j l} e => ?_⟩
  · exact edist_eq_zero.mp ((hp.dist (kept j) (hy j)).trans (dist0 j))
  · exact h.cost_diag (c := fun m => c m j) (d := fun m => c m l) hk
      (by filter_upwards [hkP, mem j, mem l] with i hi hj hl using hi.2.2 j hj l hl e)

/-- [A, proof of Lemma G.7 (`lem:heat-paths`), lines 12957–12973].
`𝒫` is complete: for a Cauchy sequence choose representatives and
diagonalize, letting the index tend to infinity slowly with `k`. -/
theorem complete (p : Cabin h.o) (hp : p.Exact) : CompleteSpace p.P := by
  let b : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (1 / (N + 1))
  have hb : Tendsto b atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  refine EMetric.complete_of_convergent_controlled_sequences b
    (fun N => ENNReal.ofReal_pos.mpr Nat.one_div_pos_of_nat) fun u hu => ?_
  choose x hx hx' using fun n => hp.onto (u n)
  have d {j m : ℕ} (hjm : j ≤ m) : h.o.gapDist (x j) (x m) < b j := by
    rw [← hp.dist (hx j) (hx m), hx' j, hx' m]
    exact hu j j m le_rfl hjm
  let P : ℕ → ℕ → Prop := fun m i =>
    dist (x m i) (wick Z.B i) / h.o.r i ^ (3 / 4 : ℝ) < 1 / (m + 1) ∧
    ∀ j ∈ Set.Iic m, ∀ n ∈ Set.Iic m,
      h.test n (x j) (x m) i < b j ∧ h.test n (x m) (x j) i < b j
  have hP (m : ℕ) : ∀ᶠ i in Z.B.U, P m i := by
    refine ((hx m).little.eventually (gt_mem_nhds Nat.one_div_pos_of_nat)).and
      ((Filter.eventually_all_finite (Set.finite_Iic m)).mpr fun j hj =>
        (Filter.eventually_all_finite (Set.finite_Iic m)).mpr fun n _ =>
          (h.test_lt ((le_self_add.trans_lt (d hj))) n).and
            (h.test_lt ((le_add_self.trans_lt (d hj))) n))
  obtain ⟨k, hk, hkP⟩ := diag h.o.tends hP
  let X : Stick Z.B := fun i => x (k i) i
  have far (j n : ℕ) : ∀ᶠ i in Z.B.U, P (k i) i ∧ j ≤ k i ∧ n ≤ k i := by
    filter_upwards [hkP, hk.eventually (eventually_ge_atTop (max j n))] with i hi hm
    exact ⟨hi, le_of_max_le_left hm, le_of_max_le_right hm⟩
  have bound (j : ℕ) : h.o.gapDist (x j) X ≤ b j + b j :=
    add_le_add (h.gap_le_of_test fun n => (far j n).mono fun i hi =>
        (hi.1.2 j hi.2.1 n hi.2.2).1.le)
      (h.gap_le_of_test fun n => (far j n).mono fun i hi =>
        (hi.1.2 j hi.2.1 n hi.2.2).2.le)
  have slow : h.o.Slow X :=
    h.slow_diag (c := x) (fun m => (hx m).toSlow) hk (hkP.mono fun i hi => hi.1)
  have kept : h.o.Kept X := by
    refine ⟨slow, (h.dist_triangle _ (x 0) _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨?_, (hx 0).near⟩)⟩
    rw [Oven.gapDist, add_comm]
    exact (bound 0).trans_lt (by simp [b])
  refine ⟨p.send X, tendsto_iff_edist_tendsto_0.mpr ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hb.add hb) (fun _ => bot_le) fun n => ?_
  rw [← hx' n, hp.dist (hx n) kept]
  exact bound n

/-- [A, proof of Lemma G.7 (`lem:heat-paths`), lines 12957–12973]. For
each finite graph the realizable vertex tuples form a closed subset:
for a convergent sequence of realizable tuples choose simultaneous
representatives and diagonalize. -/
theorem closed (p : Cabin h.o) (hp : p.Exact) {V : Type} [Finite V] (r : V → V → Prop) :
    IsClosed {x | p.Realizable Vec.gauge r x} := by
  have := Fintype.ofFinite V
  refine IsSeqClosed.isClosed fun v w hv hvw => ?_
  choose x hx using hv
  choose y hy hy' using fun j => hp.onto (w j)
  have e : (fun j => p.send (y j)) = w := funext hy'
  show p.Realizable Vec.gauge r w
  rw [← e]
  have small (m : ℕ) (j : V) : h.o.gapDist (x m j) (y j) <
      edist (v m) w + ENNReal.ofReal (1 / (m + 1)) := by
    rw [← hp.dist ((hx m).kept j) (hy j), (hx m).send j, hy' j]
    exact (edist_le_pi_edist _ _ j).trans_lt
      (ENNReal.lt_add_right (edist_ne_top _ _) (ENNReal.ofReal_pos.mpr
        Nat.one_div_pos_of_nat).ne')
  refine h.realizes_diag r x y (fun _ => Set.univ)
    (fun m => edist (v m) w + ENNReal.ofReal (1 / (m + 1)))
    (fun m j => ((hx m).kept j).toSlow) hy (fun _ => Set.finite_univ)
    (fun _ => .of_forall fun _ => trivial) ?_ (fun m j _ => le_self_add.trans_lt (small m j))
    (fun m j _ => le_add_self.trans_lt (small m j)) (fun m j _ l _ e => (hx m).cost e) p hp
  have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  rw [ENNReal.ofReal_zero] at this
  simpa using (tendsto_iff_edist_tendsto_0.mp hvw).add this

/-- Distances in an exact `𝒫` are the `ρ` distances of representatives. -/
theorem dist_send {p : Cabin h.o} (hp : p.Exact) {x y : Stick Z.B} (hx : h.o.Kept x)
    (hy : h.o.Kept y) : dist (p.send x) (p.send y) = (h.o.gapDist x y).toReal := by
  rw [dist_edist, hp.dist hx hy]

/-- [A, proof of Lemma G.7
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

/-- [A, §G.6, lines 12957–12973 and 13025–13030]. Choosing one
representative at every vertex at once: a path in `𝒫` indexed by `ℤ`
that is realizable on every finite interval is realizable on all of
`ℤ`. This is the diagonalization in the proof of Lemma G.7, with
countably many vertices. -/
theorem windows (p : Cabin h.o) (hp : p.Exact) (z : ℤ → p.P)
    (hz : ∀ n : ℕ, Win p Vec.gauge z (Set.Icc (-(n : ℤ)) n)) :
    Win p Vec.gauge z Set.univ := by
  classical
  choose x hx using hz
  choose y hy hy' using fun j => hp.onto (z j)
  let D : ℕ → Set ↥(Set.univ : Set ℤ) := fun m => Subtype.val ⁻¹' Set.Icc (-(m : ℤ)) m
  let c : ℕ → ↥(Set.univ : Set ℤ) → Stick Z.B := fun m j =>
    if hj : (j : ℤ) ∈ Set.Icc (-(m : ℤ)) m then x m ⟨j, hj⟩ else y j
  have hcD {m : ℕ} {j : (Set.univ : Set ℤ)} (hj : j ∈ D m) : c m j = x m ⟨j, hj⟩ := by
    simp only [c]
    split_ifs with h'
    · rfl
    · exact absurd hj h'
  have e : (fun j : ↥(Set.univ : Set ℤ) => p.send (y j)) = fun j : ↥(Set.univ : Set ℤ) => z j :=
    funext fun j => hy' j
  show p.Realizable Vec.gauge stride _
  rw [← e]
  have zero (m : ℕ) (j : (Set.univ : Set ℤ)) (hj : j ∈ D m) :
      h.o.gapDist (c m j) (y j) = 0 := by
    rw [hcD hj, ← hp.dist ((hx m).kept _) (hy j), (hx m).send, hy', edist_self]
  have pos (m : ℕ) : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (m + 1)) :=
    ENNReal.ofReal_pos.mpr Nat.one_div_pos_of_nat
  refine h.realizes_diag stride c (fun j => y j) D (fun m => ENNReal.ofReal (1 / (m + 1)))
    (fun m j => ?_) (fun j => hy j) (fun m => (Set.finite_Icc _ _).preimage
      Subtype.val_injective.injOn) (fun j => ?_) ?_
    (fun m j hj => (le_self_add.trans (zero m j hj).le).trans_lt (pos m))
    (fun m j hj => (le_add_self.trans (zero m j hj).le).trans_lt (pos m))
    (fun m j hj l hl e => ?_) p hp
  · by_cases hj : (j : ℤ) ∈ Set.Icc (-(m : ℤ)) m
    · rw [hcD hj]
      exact ((hx m).kept _).toSlow
    · simp only [c, hj, ↓reduceDIte]
      exact (hy j).toSlow
  · filter_upwards [eventually_ge_atTop (j : ℤ).natAbs] with m hm
    have : |(j : ℤ)| ≤ m := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hm
    exact abs_le.mp this
  · have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  · rw [hcD hj, hcD hl]
    exact (hx m).cost (j := ⟨j, hj⟩) (k := ⟨l, hl⟩) e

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

/-- [A, §G.6, lines 12923–13030]:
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
