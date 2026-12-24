import SectionConjecture.LogBound.GridOrientations.Signs
import SectionConjecture.LogBound.GridInputs.Patch

/-!
# Extending the weight-one path to the index square

[A, §§G.7–8, Theorem G.9] and [S, §9.5]. Run the normalized comparator
recursion of [A, §G.8] from the path on the antidiagonal of weight one.
The cells, pasting and conjugation are those of `Grid.PuiseuxBounds`.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open Grid Grid.PuiseuxBounds

local instance extendOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance extendArenaFacts : Arena.Facts := Arena.Facts.holds
local instance extendMeter : Vec.Meter := Vec.Meter.holds
local instance extendFullBandLaws : FullBandLaws := FullBandLaws.holds
local instance extendSpeed : Vec.Speed := Vec.Speed.holds
local instance extendMoreSpeed : Vec.MoreSpeed := Vec.MoreSpeed.holds
local instance extendDigit : Digit := ⟨2, Nat.prime_two⟩

/-- The nodes whose recursion reads only the path entries in `[-A, A + 1]`. -/
def box (A : ℤ) : Sheet where
  z := 1
  s i := -A ≤ i.1 ∧ i.1 ≤ A + 1 ∧ -A ≤ i.2 ∧ i.2 ≤ A + 1
  fork := by
    intro i hi h hs
    cases hi <;> simp [Beyond, left, right, total] at h hs ⊢ <;> omega

variable {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U} {t : Therm}
  {P : PairGauge} {r : Grid.GridRateBounds} {W : Square B t}
  {x : ℤ → ComplexBandFamily B t Unit}

/-- At one index, the pair cost across an antidiagonal at depth `n` is at
most `2 ^ n` once every path step it reads costs at most one. -/
theorem cost_le (re : Grid.Recurs true 1 x W) (a : Grid.Across P B t r) {k : α} {e : ℕ → ℝ}
    (hk : 1 ≤ K.height k)
    (ready : ∀ n, ReadyGroup (K.height k) (e n) fun i : whole.Turn n => W.raw i.val k)
    {A : ℤ} (hx : ∀ j, -A ≤ j → j ≤ A → P.H (x j k) (x (j + 1) k) ≤ 1) :
    ∀ i, (box A).s i → (box A).s (i + d) →
      P.H (W.raw i k) (W.raw (i + d) k) ≤ 2 ^ depth 1 i := by
  apply induction 1
  · intro i e hs hs'
    rw [re.line i e, re.line (i + d) ((total_d i).trans e), depth_zero e, pow_zero]
    exact hx i.1 hs.1 (by have := hs'.2.1; simp [d] at this; omega)
  · intro i hi g l r hs hs'
    obtain ⟨la, ra⟩ := (box A).fork g hs
    obtain ⟨la', ra'⟩ := (box A).fork g.d' hs'
    rw [left_d] at la'
    rw [right_d] at ra'
    obtain ⟨dl, dr⟩ := g.lt
    have rd {p : ℤ × ℤ} (hp : depth 1 p ≤ depth 1 i) : Grid.Ready (W.raw p k) :=
      (ready (depth 1 i)).1 ⟨p, trivial, hp⟩
    have lip {p q : ℤ × ℤ} (hp : depth 1 p ≤ depth 1 i) (hq : depth 1 q ≤ depth 1 i) :
        Grid.PairLip (W.raw p k) (W.raw q k) :=
      (a k).pairLip hk (ready (depth 1 i)) ⟨p, trivial, hp⟩ ⟨q, trivial, hq⟩
    have dd (p : ℤ × ℤ) : depth 1 (p + d) = depth 1 p := by simp [depth, total_d]
    have h := Grid.PuiseuxBounds.parallel a k (rd dl.le) (rd dr.le) (rd ((dd _).trans_le dl.le))
      (rd ((dd _).trans_le dr.le)) (lip dl.le ((dd _).trans_le dl.le))
      (lip dr.le ((dd _).trans_le dr.le)) hi
    rw [g.raw re, g.d'.raw re, left_d, right_d]
    refine h.trans ((add_le_add (l la la') (r ra ra')).trans ?_)
    have hl : (2 : ℝ) ^ depth 1 (left hi i) ≤ 2 ^ (depth 1 i - 1) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have hr : (2 : ℝ) ^ depth 1 (right hi i) ≤ 2 ^ (depth 1 i - 1) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have h2 : (2 : ℝ) ^ (depth 1 i - 1) + 2 ^ (depth 1 i - 1) = 2 ^ depth 1 i := by
      rw [← two_mul, ← pow_succ']
      congr 1
      omega
    linarith

/-- **Theorem G.9** ([A, §§G.7–8] and [S, §9.5]). The normalized comparator
recursion from the path. The rates come from `Grid.PuiseuxBounds.Tempered`
at depth `2N + 2`. The low-row bound is `HodgeGridConstruction.row` with
the pair cost from `cost_le`. -/
theorem extend : Extension := by
  intro r N hN b c hc
  let M := 2 * N + 2
  refine ⟨⟨speedCap r c M, tension 1 b M, r.fee * (2 ^ M + 1)⟩, ?_⟩
  intro Z a _ t hw hl hu across hcons center x hx
  have tr := Z.trace
  have hwidth : t.width ≤ 1 := by unfold Therm.width; linarith
  obtain ⟨W, re⟩ := exists_recurs true 1 x
  have one (k) : 1 ≤ Z.K.height k := (tr.one_lt k).le
  have axis (k) : Axis whole Z.K b c x k :=
    ⟨Set.range fun j => x j k,
      ⟨⟨(Real.exp_pos _).le, by rintro _ ⟨j, rfl⟩; exact hx.maxwell j k,
        by rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩; exact hx.shear j j' k⟩,
        by rintro _ ⟨j, rfl⟩; exact hx.close j k⟩,
      fun i _ _ => ⟨i.1, rfl⟩⟩
  have temp (k) : Tempered whole 1 Z.K b c W k := (axis k).tempered re hwidth (one k)
  have gc : GridComparators whole Vec.gauge r Z.K W := kilned across (.of_forall temp)
  have cheap : CheapSteps whole Vec.gauge Z.K W :=
    gc.cost re (Grid.PuiseuxBounds.parallel across) fun i _ _ _ => hx.cost i.1
  have cells := gc.cells tr (GridOrientations.signs Z t) cheap re hx
  have mj := paste W.node (fun i => (cells i).meet) (fun i => (cells i).join)
  have right (p : ℤ × ℤ) : Grid.Step true (W.node p) (W.node (p + (1, 0))) := by
    have h := (cells (p + (0, 1))).lowRight
    rwa [show floor (p + (0, 1)) = p by simp [floor],
      show p + (0, 1) + d = p + (1, 0) by ext <;> simp [d]] at h
  have up (p : ℤ × ℤ) : Grid.Step false (W.node p) (W.node (p + (0, 1))) := by
    have h := (cells (p + (0, 1))).lowLeft
    rwa [show floor (p + (0, 1)) = p by simp [floor]] at h
  have n10 : W.node (1, 0) = a.P t := by
    rw [Square.node, re.line (1, 0) (by simp [total])]
    exact hx.one
  have n01 : W.node (0, 1) = a.N t := by
    rw [Square.node, re.line (0, 1) (by simp [total])]
    exact hx.zero
  have n00 : W.node (0, 0) = Z.B.MC t := by
    rw [gc.mix re (hi := false) (by simp [Beyond, total, whole]) trivial]
    simp only [PuiseuxBounds.mix, Bool.cond_false, PuiseuxBounds.left, PuiseuxBounds.right]
    rw [show ((0, 0) : ℤ × ℤ) + (0, 1) = (0, 1) by ext <;> simp,
      show ((0, 0) : ℤ × ℤ) + (1, 0) = (1, 0) by ext <;> simp, n01, n10, inf_comm, center.meet]
  have n11 : W.node (1, 1) = a.RC t := by
    rw [gc.mix re (hi := true) (by simp [Beyond, total, whole]) trivial]
    simp only [PuiseuxBounds.mix, Bool.cond_true, PuiseuxBounds.left, PuiseuxBounds.right]
    rw [show ((1, 1) : ℤ × ℤ) - (1, 0) = (0, 1) by ext <;> simp,
      show ((1, 1) : ℤ × ℤ) - (0, 1) = (1, 0) by ext <;> simp, n01, n10, sup_comm, center.join]
  have pure (p : ℤ × ℤ) : (W.node p).Pure := by
    have row (i j : ℤ) : (W.node (i, j)).Pure ↔ (W.node (i + 1, j)).Pure := by
      simpa using (right (i, j)).saturated.pure_iff
    have col (i j : ℤ) : (W.node (i, j)).Pure ↔ (W.node (i, j + 1)).Pure := by
      simpa using (up (i, j)).saturated.pure_iff
    have h0 (i : ℤ) : (W.node (i, 0)).Pure := by
      induction i using Int.induction_on with
      | zero => exact n00 ▸ center.pure
      | succ n ih => exact (row n 0).mp ih
      | pred n ih => exact (row (-n - 1) 0).mpr (by simpa using ih)
    obtain ⟨i, j⟩ := p
    induction j using Int.induction_on with
    | zero => exact h0 i
    | succ n ih => exact (col i n).mp ih
    | pred n ih => exact (col i (-n - 1)).mpr (by simpa using ih)
  have hin {p : ℤ × ℤ} (hp : Grid.In N p) : depth 1 p ≤ M := by
    simp only [Grid.In] at hp
    simp only [depth, total, M]
    omega
  have core : Grid.Core Vec.gauge Z.K N (speedCap r c M) W :=
    { width := hw
      size := hN
      good := fun _ _ => gc.good trivial
      uniform := ⟨tension 1 b M, fun p hp =>
        .of_forall fun k => (temp k).close M ⟨p, trivial, hin hp⟩⟩
      rate := fun f hf => .of_forall fun k =>
        Tempered.rate across (one k) (temp k) f M fun j => ⟨trivial, hin (hf j)⟩
      energy := fun i j h => by
        obtain ⟨-, -, rfl⟩ := h
        exact cheap i trivial trivial
      meet := fun i j _ _ => (mj i j).1
      join := fun i j _ _ => (mj i j).2
      right := fun i j _ _ e => e ▸ right i
      up := fun i j _ _ e => e ▸ up i
      pure := fun i _ => pure i
      conj := fun i _ => gc.conjugate re hx.conj i }
  have all : Grid.All Z.K N (speedCap r c M) (tension 1 b M) W :=
    ⟨fun p k hp => (temp k).close M ⟨p, trivial, hin hp⟩,
      fun p k hp => (((temp k).ready M).1 ⟨p, trivial, hin hp⟩).maxwell,
      fun f k hf => Tempered.rate across (one k) (temp k) f M fun j => ⟨trivial, hin (hf j)⟩⟩
  have hfee := r.fee_one
  have hpow : (0 : ℝ) ≤ 2 ^ M := by positivity
  have hself (k) : Vec.gauge.X (W.raw (0, 1) k) (W.raw (0, 1) k) ≤ r.fee * (2 ^ M + 1) :=
    ((across k).X_self (((temp k).ready 1).1
      ⟨(0, 1), trivial, by simp [depth, total, whole]⟩)).trans
      (by nlinarith)
  have hsmall : ∀ᶠ k in Z.B.U, ∀ j ∈ Finset.Icc (-(N : ℤ)) N,
      Vec.gauge.H (x j k) (x (j + 1) k) ≤ 1 :=
    (eventually_all_finset _).mpr fun j _ =>
      (cools tr (hx.cost j)).eventually (eventually_le_nhds one_pos)
  have hrow : ∀ᶠ k in Z.B.U, ∀ j : ℤ, -(N : ℤ) < j → j ≤ N →
      Vec.gauge.X (W.raw (j - 1, -(N : ℤ)) k) (W.raw (j, -(N : ℤ)) k) ≤
        r.fee * (2 ^ M + 1) := by
    filter_upwards [hsmall] with k hk j hj hj'
    have hd : (j - 1, -(N : ℤ)) + ((0 : ℤ), (1 : ℤ)) + d = (j, -(N : ℤ)) := by
      ext <;> simp [d]
    rw [re.down (j - 1, -(N : ℤ)) (by simp [total]; omega)]
    simp only [Vec.down, ite_true]
    rw [show (j - 1, -(N : ℤ)) + ((1 : ℤ), (0 : ℤ)) = (j, -(N : ℤ)) by ext <;> simp]
    have hp : depth 1 ((j - 1, -(N : ℤ)) + ((0 : ℤ), (1 : ℤ))) ≤ M := by
      simp only [depth, total, M, Prod.fst_add, Prod.snd_add]
      omega
    have hq : depth 1 ((j, -(N : ℤ)) : ℤ × ℤ) ≤ M := by
      simp only [depth, total, M]
      omega
    have rp := ((temp k).ready M).1 ⟨_, trivial, hp⟩
    have rq := ((temp k).ready M).1 ⟨_, trivial, hq⟩
    have lip := (across k).pairLip (one k) ((temp k).ready M) ⟨_, trivial, hp⟩
      ⟨_, trivial, hq⟩
    have hc := cost_le re across (one k) (temp k).ready (A := N)
      (fun j hj hj' => hk j (Finset.mem_Icc.mpr ⟨hj, hj'⟩))
      ((j - 1, -(N : ℤ)) + ((0 : ℤ), (1 : ℤ)))
      (by simp only [box, Prod.fst_add, Prod.snd_add]; omega)
      (by rw [hd]; simp only [box]; omega)
    rw [hd] at hc
    have h2 : (2 : ℝ) ^ depth 1 ((j - 1, -(N : ℤ)) + ((0 : ℤ), (1 : ℤ))) ≤ 2 ^ M :=
      pow_le_pow_right₀ one_le_two hp
    refine ((across k).row rp rq lip).trans ?_
    gcongr
    linarith
  obtain ⟨W', mark, core', all', clear⟩ := exists_clear core all
    (m := Z.B.MC t) (z := a.RC t) (x := a.P t) (y := a.N t) ⟨n00, n11, n10, n01⟩ hself hrow
  exact ⟨W', mark, core', all', clear⟩

end
end SectionConjecture.LogBound.GridInputs
