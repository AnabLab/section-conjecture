import SectionConjecture.LogBound.FlagLimits.Measured
import SectionConjecture.LogBound.JointPlan.Centres.FrameEnergy
import SectionConjecture.LogBound.MeasuredFlags.Probes

/-!
# The two squared readings of one measured representative

`Proof-ProbeGrids` §6 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, with the readings
of `trwindow.tex` 118–133: for a representative `x` of a measured point and a chain of charts with a
common cap, the anchor coordinate of its profile at the time `t` is the standard part of the
normalized squared speed of the chain, and the distance coordinate is the normalized squared
distance from `x` to the ray of the chain at the time `t`.

The speed of a chain of charts is determined by its steps: given a register model at the scale,
the normalized speed is `∑ (2 l + 1) mass (Y_l)` (`zoom_speed`), whatever the chart. Hence the
anchor is the transfer of an ordinary sequence computed from the orders of the steps.

* `square_anchor`, `realEmbed_square_distance`: the two coordinates;
* `rd_cast`, `ray_cast`: transport along an equality of arenas;
* `speed_eq`, `zoom_speed`: the speed of a chain of charts from the masses of its steps;
* `anchor_of_charts`: every chart of given steps has the transferred anchor;
* `sameOrders_atRequest`, `diagram_card_V`: the orders of `V ν` do not depend on `ν`;
* `cost_steps`: the recorded ray cost (`RaySizes.cost`) from the orders of the steps;
* `dist_anchor_sq_le`: points between two caps are near the cold anchor.
-/

namespace SectionConjecture.LogBound.JointPlan.ProbeReadings

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open FlagLimits FlagMetric Active Ranks Wire.Register

variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Alphabet (A k)]
  {u : ℕ → ℕ} {Y : ℕ → Restrictions A} {n : ℕ}

section Point

variable [M : World] [Arith M] [DistanceKit M] [Rules M] [Discard M] {i : ★ ℕ}
  {S : Register.State u A i}

/-- `Proof-ProbeGrids` §6: the anchor coordinate of a measured profile is the standard part of the
normalized squared speed of the chain, times `t ^ 2`. -/
theorem square_anchor (P : Point S) (F : FlagLimits.Frame Y n i) {C : ℝ}
    (hC : F.chain.Cap (sLog (value u i)) C) (t : ℕ) :
    square n t (P.sample F) .anchor =
      (t : ℝ) ^ 2 * st (zoom (sLog (value u i)) F.chain.speed) := by
  have h := hC.slope P.rep
  rw [F.count] at h
  change (t : ℝ) ^ 2 * FlagLimits.speed n (F.chain.profile P.X P.x) = _
  rw [← h, st_map_real]

/-- `Proof-ProbeGrids` §6: the distance coordinate of a measured profile is the normalized squared
distance from the representative to the ray of the chain at the time `t`. -/
theorem realEmbed_square_distance (P : Point S) (F : FlagLimits.Frame Y n i) {C : ℝ}
    (hC : F.chain.Cap (sLog (value u i)) C) (t : ℕ) :
    realEmbed (square n t (P.sample F) .distance) =
      zoom (area P.t (sLog (value u i))) (rd P.x (F.chain.ray P.a P.t (tick P.t t)) ^ 2) := by
  have h := hC.slope P.rep
  rw [F.count] at h
  have hs := (hC.coordinates P.rep (.signal t)).1
  change realEmbed ((t : ℝ) ^ 2 * FlagLimits.speed n (F.chain.profile P.X P.x) -
    F.chain.profile P.X P.x (.signal t)) = _
  change _ = value (sLog (value u i)) P.t P.x (F.chain.ray P.a P.t (tick P.t t)) at hs
  rw [map_sub, map_mul, h, hs, F.chain.signal_eq P.b.good, map_pow, map_natCast]
  ring

end Point

section Cast

variable [M : World] {B : Wire} {a a' : ★ Arena}

/-- Distances are unchanged by transport along an equality of arenas. -/
theorem rd_cast (e : a = a') (x y : B.Register a) :
    rd (cast (congrArg (fun b => B.Register b) e) x)
      (cast (congrArg (fun b => B.Register b) e) y) = rd x y := by
  subst e
  rfl

/-- Rays commute with transport along an equality of arenas. -/
theorem ray_cast (e : a = a') (f : Chain B) (t : Temp) (s : ★ ℝ) :
    f.ray a' t s = cast (congrArg (fun b => B.Register b) e) (f.ray a t s) := by
  subst e
  rfl

end Cast

section Speed

variable [M : World] [Arith M]

/-- The log order of the subgroup at depth `l` of a chain (zero below the chain). -/
def depth : {B : Wire} → Chain B → ℕ → ★ ℝ
  | _, .stop _, _ => 0
  | _, .step (A := A) _ _ _ _ _ _, 0 => A.cost
  | _, .step _ _ _ _ _ f, l + 1 => depth f l

/-- The weight is the sum of the log orders of the successive subgroups. -/
theorem weight_eq {B : Wire} (f : Chain B) :
    f.weight = ∑ l ∈ Finset.range f.count, depth f l := by
  induction f with
  | stop => simp [Chain.weight, Chain.count]
  | step i p h e he f ih =>
    rw [Chain.weight, Chain.count, Finset.sum_range_succ', ih]
    simp only [depth]

/-- `Proof-ProbeGrids` §6 (the speed recursion of `FlagMetric.Chain`): the squared speed is
`∑ (2l+1) log #F_l` over the successive subgroups. -/
theorem speed_eq {B : Wire} (f : Chain B) :
    f.speed = ∑ l ∈ Finset.range f.count, (2 * (l : ★ ℝ) + 1) * depth f l := by
  induction f with
  | stop => simp [Chain.speed, Chain.count]
  | step i p h e he f ih =>
    rw [Chain.speed, Chain.count, Finset.sum_range_succ', ih, weight_eq, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    simp only [depth, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · ring

variable [Rules M] [DistanceKit M] {a : ★ Arena} {t : Temp} {ρ : ★ ℝ}

omit [Rules M] in
/-- The term of the whole object at depth `l` is the mass of the subgroup at depth `l`. -/
theorem term_top {B : Wire} (b : RegisterModel ρ a t) (f : Chain B) {l : ℕ}
    (hl : l < f.count) : f.term (⊤ : b.Obj B) l = zoom ρ (depth f l) := by
  induction f generalizing l with
  | stop => exact absurd hl (Nat.not_lt_zero l)
  | step i p h e he f ih =>
    cases l with
    | zero =>
      simp only [Chain.term, pull_top, size_top, depth]
      rfl
    | succ l =>
      simp only [Chain.term, pull_top, depth]
      exact ih (Nat.lt_of_succ_lt_succ hl)

omit [Rules M] in
/-- `Proof-ProbeGrids` §6 (around l. 124–130): in every chart reading the successive restrictions
`Y`, the normalized squared speed is `∑ (2l+1)` times the masses of the restrictions. It does not
depend on the chart. -/
theorem zoom_speed {i : ★ ℕ} (b : RegisterModel ρ a t) (F : FlagLimits.Frame Y n i) :
    zoom ρ F.chain.speed =
      ∑ l ∈ Finset.range n, (2 * l + 1 : ℕ) • (Register.sub (Y l) i).mass ρ := by
  rw [speed_eq, map_sum, F.count]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  have h := F.reads (b := b) ⊤ l hl'
  rw [term_top b F.chain (by rw [F.count]; exact hl'), Register.amount, pull_top, size_top] at h
  rw [← h, show (2 * (l : ★ ℝ) + 1) = ((2 * l + 1 : ℕ) : ★ ℝ) by push_cast; ring,
    ← nsmul_eq_mul, map_nsmul]

end Speed

section Transfer

open Active.Stage

/-- The mass of a transferred restriction is the transferred normalized log order. -/
theorem sub_mass (X : Restrictions A) (u : ℕ → ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, (Register.sub X i).mass (sLog (Active.value u i)) =
      trim (sample (fun j => Real.log (Nat.card (X j) : ℝ) / Real.log (u j)) i) := by
  eventually M =>
  intro i
  rw [Wire.mass, zoom_apply]
  congr 1
  unfold Active.value sample Wire.cost Register.sub
  transfer +merge
  rfl

/-- Transfer commutes with sums of two sequences. -/
theorem sample_add (f g : ℕ → ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ, sample (fun j => f j + g j) i = sample f i + sample g i := by
  eventually M =>
  intro i
  unfold sample
  transfer +merge
  rfl

/-- Transfer commutes with multiplication by a natural number. -/
theorem sample_natMul (k : ℕ) (f : ℕ → ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ, sample (fun j => (k : ℝ) * f j) i = (k : ★ ℝ) * sample f i := by
  eventually M =>
  intro i
  rw [‡(Stage.cast_nat k)]
  unfold sample
  transfer +merge
  rfl

/-- Transfer commutes with finite sums of standard length. -/
theorem sample_sum (g : ℕ → ℕ → ℝ) (n : ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, sample (fun j => ∑ l ∈ Finset.range n, g l j) i =
      ∑ l ∈ Finset.range n, sample (g l) i := by
  induction n with
  | zero =>
    eventually M =>
    intro i
    simp only [Finset.range_zero, Finset.sum_empty]
    unfold sample
    transfer +merge
    rfl
  | succ n ih =>
    filter_upwards [ih, sample_add (fun j => ∑ l ∈ Finset.range n, g l j) (g n)] with M h₁ h₂
    intro _ i
    simp only [Finset.sum_range_succ]
    rw [h₂ i, h₁ i]

/-- Transferred sequences agree at an index that tests their agreement. -/
theorem sample_congr (f g : ℕ → ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ, Stage.test {j | f j = g j} i → sample f i = sample g i := by
  eventually M =>
  intro i h
  unfold Stage.test at h
  unfold sample
  transfer +merge [h]
  exact h

end Transfer

section Anchor

open Active.Stage Filter

/-- `Proof-ProbeGrids` §6 (around l. 124–130), for any chart: if the ordinary anchors are
`t ^ 2 ∑ (2l+1) log #Y_l / log u` at almost every index and these log orders are bounded, then
every chart reading the restrictions `Y` at almost every stage has the anchor
`t ^ 2 st (speed / log u)`, whatever chart is chosen. -/
theorem anchor_of_charts {v : ℕ → ℕ} {c : ℕ} {U : Ultrafilter (Stage u v c)}
    (hU : Tendsto Stage.world U.toFilter World.good) (Y : ℕ → Restrictions A) (n t : ℕ)
    (anc : ℕ → ℝ) {B : ℝ}
    (hanc : ∀ᶠ j in indices hU, anc j = (t : ℝ) ^ 2 * ∑ l ∈ Finset.range n,
      ((2 * l + 1 : ℕ) : ℝ) * (Real.log (Nat.card (Y l j) : ℝ) / Real.log (u j)))
    (hb : ∀ᶠ j in indices hU, ∀ l < n,
      |Real.log (Nat.card (Y l j) : ℝ) / Real.log (u j)| ≤ B) :
    ∀ᶠ q in U.toFilter, let : World := q.world
      ∀ {a : ★ Arena} {tt : Temp} (_ : RegisterModel (sLog (Active.value u q.i)) a tt)
        (F : FlagLimits.Charts Y n q),
        (t : ℝ) ^ 2 * st (zoom (sLog (Active.value u q.i)) F.chain.speed) = q.read anc := by
  set f : ℕ → ℕ → ℝ := fun l j => Real.log (Nat.card (Y l j) : ℝ) / Real.log (u j) with hf
  have hlim : ∀ l < n, ∀ᶠ q in U.toFilter, q.bounded (f l) := by
    intro l hl
    have h : ∀ᶠ j in indices hU, |f l j| ≤ B := hb.mono fun j hj => hj l hl
    exact (Stage.Evaluates.of_bound hU h).mono fun q hq => hq.1
  have hlim' : ∀ᶠ q in U.toFilter, ∀ l ∈ Finset.range n, q.bounded (f l) :=
    (Filter.eventually_all_finset _).2 fun l hl => hlim l (Finset.mem_range.mp hl)
  have hmass : ∀ᶠ q in U.toFilter, ∀ l ∈ Finset.range n, let : World := q.world
      (Register.sub (Y l) q.i).mass (sLog (Active.value u q.i)) = trim (sample (f l) q.i) :=
    (Filter.eventually_all_finset _).2 fun l _ => (hU.eventually (sub_mass (Y l) u)).mono
      fun q hq => hq q.i
  have hs : {j | anc j = (fun j => ((t ^ 2 : ℕ) : ℝ) * ∑ l ∈ Finset.range n,
      ((2 * l + 1 : ℕ) : ℝ) * f l j) j} ∈ indices hU := by
    filter_upwards [hanc] with j hj
    rw [hj]
    push_cast
    rfl
  filter_upwards [hlim', hmass, (mem hU).mp hs, hU.eventually (sample_congr _ _),
    hU.eventually (sample_natMul (t ^ 2) _),
    hU.eventually (sample_sum (fun l j => ((2 * l + 1 : ℕ) : ℝ) * f l j) n),
    (Filter.eventually_all_finset (Finset.range n)).2 fun l _ =>
      hU.eventually (sample_natMul (2 * l + 1) (f l))] with q hb' hm he hc hmul hsum hmul'
  intro _ a tt b F
  let : World := q.world
  have hl : ∀ l ∈ Finset.range n, Limited (sample (M := q.world) (f l) q.i) := hb'
  rw [zoom_speed b F, Finset.sum_congr rfl fun l hl' => by rw [hm l hl']]
  unfold Stage.read
  rw [hc q.i he, hmul q.i, hsum q.i, Finset.sum_congr rfl fun l hl' => hmul' l hl' q.i]
  have hn (k : ℕ) : Limited ((k : ℕ) : ★ ℝ) := by simp
  have k₁ : ∀ l ∈ Finset.range n, Limited ((2 * l + 1) • trim (sample (f l) q.i)) :=
    fun l hl' => by rw [nsmul_eq_mul]; exact (hn _).mul (by simpa using hl l hl')
  have k₂ : ∀ l ∈ Finset.range n, Limited (((2 * l + 1 : ℕ) : ★ ℝ) * sample (f l) q.i) :=
    fun l hl' => (hn _).mul (hl l hl')
  rw [Limited.st_mul (hn _) (Limited.sum k₂), st_natCast, Limited.st_sum k₁, Limited.st_sum k₂]
  have e : ∀ l ∈ Finset.range n, st ((2 * l + 1) • trim (sample (f l) q.i)) =
      st (((2 * l + 1 : ℕ) : ★ ℝ) * sample (f l) q.i) := fun l hl' => by
    rw [nsmul_eq_mul, Limited.st_mul (hn _) (by simpa using hl l hl'),
      Limited.st_mul (hn _) (hl l hl'), trim_of_limited (hl l hl'), st_map_real]
  rw [Finset.sum_congr rfl e]
  push_cast
  ring

end Anchor

section Orders

open Flags DigitBlocks

variable {h d : ℕ}

/-- The row of a request takes the value `c` on the origin column with entry `c`. -/
theorem row_single (ν : Request h d) (b : ℕ) (c : ZMod (2 ^ b)) :
    row ν b (Pi.single (origin h d) c) = c := by
  classical
  simp [row, Matrix.mulVec, dotProduct, Pi.single_apply, evaluation, origin]

/-- Multiples of `2 ^ l` are preserved by additive maps. -/
theorem map_deep {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (φ : G →+ G') {l : ℕ}
    {x : G} (hx : x ∈ deep G l) : φ x ∈ deep G' l := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨φ y, (map_nsmul φ _ y).symm⟩

/-- The shear `x ↦ x + (row_ν x - row_μ x) e_0` of the blocks, which turns the row of `μ` into the
row of `ν` (`row_shear`). -/
def shear (ν μ : Request h d) (b : ℕ) : Block h d b →+ Block h d b :=
  AddMonoidHom.id _ + (AddMonoidHom.single _ (origin h d)).comp (row ν b - row μ b)

/-- The row of `μ` after the shear is the row of `ν`. -/
theorem row_shear (ν μ : Request h d) (b : ℕ) (x : Block h d b) :
    row μ b (shear ν μ b x) = row ν b x := by
  simp only [shear, AddMonoidHom.add_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.sub_apply, map_add, AddMonoidHom.single_apply]
  rw [show row μ b (Pi.single (origin h d) (row ν b x - row μ b x)) = row ν b x - row μ b x from
    ?_]
  · ring
  · rw [show (Pi.single (origin h d) (row ν b x - row μ b x) : Block h d b) =
      Pi.single (origin h d) (row ν b x - row μ b x) from rfl, row_single]

/-- The shear is injective: its kernel lies on the origin line, where both rows agree. -/
theorem shear_injective (ν μ : Request h d) (b : ℕ) : Function.Injective (shear ν μ b) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' : x = -Pi.single (origin h d) (row ν b x - row μ b x) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa only [shear, AddMonoidHom.add_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.sub_apply, AddMonoidHom.single_apply] using hx
  have hν : row ν b x = -(row ν b x - row μ b x) := by
    conv_lhs => rw [hx']
    rw [map_neg, row_single]
  have hμ : row μ b x = -(row ν b x - row μ b x) := by
    conv_lhs => rw [hx']
    rw [map_neg, row_single]
  have hc : row ν b x - row μ b x = 0 := by
    have e : row ν b x = row μ b x := hν.trans hμ.symm
    rw [e, sub_self]
  rw [hx', hc, Pi.single_zero, neg_zero]

/-- The digit subgroups at two requests have the same order (`Proof-ProbeGrids` §6, the requested
`V_ν`: the shear preserves every deep subgroup). -/
theorem card_digit (ν μ : Request h d) (b l m : ℕ) :
    Nat.card (deep (Block h d b) l ⊓ (deep _ m).comap (row ν b) : AddSubgroup _) ≤
      Nat.card (deep (Block h d b) l ⊓ (deep _ m).comap (row μ b) : AddSubgroup _) := by
  refine Nat.card_le_card_of_injective
    (fun x => ⟨shear ν μ b x, map_deep _ x.2.1, ?_⟩) fun x y e => ?_
  · change row μ b (shear ν μ b x) ∈ deep _ m
    rw [row_shear]
    exact x.2.2
  · exact Subtype.ext (shear_injective ν μ b (congrArg Subtype.val e))

/-- Equal orders give equal indices in a finite group. -/
theorem index_eq_of_card_eq {G : Type} [AddCommGroup G] [Finite G] {K K' : AddSubgroup G}
    (h : Nat.card K = Nat.card K') : K.index = K'.index := by
  have h1 := K.card_mul_index
  have h2 := K'.card_mul_index
  rw [h] at h1
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)

/-- `Proof-ProbeGrids` §6 (the requested `V_ν`): moving the hyperplane from the origin to any
request keeps the orders of all subgroups used by the reference chains (FrameEnergy,
`DigitBlocks.Coefficients.sameOrders`, at a fixed request). -/
theorem sameOrders_atRequest {r : Registers} (p : Layout r h d)
    (hph : r.ph = ((row (origin h d) p.bits).comp p.poly).ker) (ν : Request h d) :
    Registers.SameOrders (p.atRequest ν) r := by
  have hker (μ : Request h d) : ((row μ p.bits).comp p.poly).ker =
      (row μ p.bits).ker.comap p.poly := (AddMonoidHom.comap_ker _ _).symm
  have hidx (μ : Request h d) : (row μ p.bits).ker.index = Nat.card (ZMod (2 ^ p.bits)) := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (onto μ p.bits),
      AddSubgroup.card_top]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun j => rfl, ?_, fun j => ?_⟩
  · change Nat.card ((row ν p.bits).comp p.poly).ker = Nat.card r.ph
    rw [hph, hker, hker]
    exact Coefficients.card_comap_eq p.onto p.onto rfl ((hidx ν).trans (hidx _).symm)
      AddSubgroup.index_ne_zero_of_finite
  · change Nat.card ((((row ν p.bits).comp p.poly).ker ⊓ r.level j) ⊔ r.level (j + 1) :
        AddSubgroup r.Q) = Nat.card ((r.ph ⊓ r.level j) ⊔ r.level (j + 1) : AddSubgroup r.Q)
    rw [hph, p.level, p.level, congruence p.onto ν (p.up (Nat.le_succ j)),
      congruence p.onto (origin h d) (p.up (Nat.le_succ j)), ← AddSubgroup.comap_comap,
      ← AddSubgroup.comap_comap, ← AddSubgroup.comap_inf, ← AddSubgroup.comap_inf]
    refine Coefficients.card_comap_eq p.onto p.onto rfl (index_eq_of_card_eq ?_)
      AddSubgroup.index_ne_zero_of_finite
    exact le_antisymm (card_digit _ _ _ _ _) (card_digit _ _ _ _ _)

/-- In the diagram of coefficients, the flag `V ν` of every request has the orders of the
recorded flag `V`. -/
theorem diagram_card_V (P : ℕ → Coefficients h d) (s k : ℕ) (ν : Request h d) (l : ℕ) :
    Nat.card (((Coefficients.diagram P s).r k).reference .V l) =
      Nat.card ((((Coefficients.diagram P s).layout k).atRequest ν).V l) :=
  ((sameOrders_atRequest ((P k).layout s (origin h d)) rfl ν).card_reference .V l).symm

/-- The flag `F` is trivial beyond its levels. -/
theorem F_bot (r : Registers) {l : ℕ} (hl : r.s + 2 ≤ l) : r.F (l + 1) = ⊥ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show r.s + 2 + m + 1 = r.s + m + 3 by omega]
  exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))

/-- The flag `V` is trivial beyond its levels. -/
theorem V_bot (r : Registers) {l : ℕ} (hl : r.s + 4 ≤ l) : r.V (l + 1) = ⊥ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show r.s + 4 + m + 1 = r.s + m + 5 by omega]
  exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))

/-- A single subgroup is followed by the trivial group. -/
theorem single_bot {G : Type} [AddCommGroup G] (Y : AddSubgroup G) {l : ℕ} (hl : 1 ≤ l) :
    single Y (l + 1) = ⊥ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show 1 + m + 1 = m + 2 by omega]
  rfl

/-- `Proof-ProbeGrids` §6 (around l. 124–130): the recorded anchor `t ^ 2 energy / log w` of a
chain is `t ^ 2 ∑ (2l+1) log #(Y_l × Y_l) / log w ^ 2` over subgroups `Y_l` with the orders of its
levels, once the levels beyond `n` are trivial. The order is squared inside the logarithm (the two
real copies), and so is `w`. -/
theorem cost_steps {G B : Type} [AddCommGroup G] [AddCommGroup B] [Finite B] (D : Chain G)
    {cap n : ℕ} (hn : n ≤ cap) (Yl : ℕ → AddSubgroup B)
    (hc : ∀ l < n, Nat.card (D (l + 1)) = Nat.card (Yl l))
    (hbot : ∀ l, n ≤ l → l < cap → Nat.card (D (l + 1)) = 1) (w t : ℕ) :
    RaySizes.cost D cap (w : ℝ) t = (t : ℝ) ^ 2 * ∑ l ∈ Finset.range n,
      ((2 * l + 1 : ℕ) : ℝ) * (Real.log (Nat.card ((Yl l).prod (Yl l)) : ℝ) /
        Real.log ((w ^ 2 : ℕ) : ℝ)) := by
  have he : RaySizes.energy D cap =
      ∑ l ∈ Finset.range n, (2 * (l : ℝ) + 1) * Real.log (Nat.card (Yl l) : ℝ) := by
    unfold RaySizes.energy
    rw [← Finset.sum_subset (Finset.range_mono hn) fun l hl hl' => by
      rw [hbot l (by simpa using hl') (by simpa using hl), Nat.cast_one, Real.log_one, mul_zero]]
    exact Finset.sum_congr rfl fun l hl => by rw [hc l (Finset.mem_range.mp hl)]
  rw [RaySizes.cost, he, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Registers.card_prod, Nat.cast_mul, Real.log_mul (by exact_mod_cast Nat.card_pos.ne')
    (by exact_mod_cast Nat.card_pos.ne'), Nat.cast_pow, Real.log_pow]
  push_cast
  rcases eq_or_ne (Real.log w) 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

end Orders

section Caps

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

/-- A point between the caps `l ≤ u` is within `(u - l) √(width X)` of the cold anchor at `l`
(openai/math `Entropy/ShearTest.lean`, `ok_Caps_dist_lower` and `ok_Caps_dist_upper`). -/
theorem dist_anchor_sq_le {A : Arena} {X : Type} [AddCommGroup X] [Alphabet X] {x : A.S X}
    {l u : ℝ} (h : Arena.Caps l u x) :
    dist x (A.anchor X l) ^ 2 ≤ (u - l) ^ 2 * width X := by
  have h₁ := h.dist_lower
  have h₂ := h.dist_upper
  nlinarith [sq_nonneg (dist x (A.anchor X u))]

end Caps

end

end SectionConjecture.LogBound.JointPlan.ProbeReadings
