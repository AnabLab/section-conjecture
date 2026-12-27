import SectionConjecture.LogBound.Hubs.Motion
import SectionConjecture.LogBound.ReceiverRows.Entries
import SectionConjecture.LogBound.ReceiverRows.Frost
import SectionConjecture.LogBound.SignedSamples.Pair

/-!
# A cloud-uniform bound on the internal receiver rows

Lemma 22.4 (`lem:fixed5`), trmean.tex 239–322, and the addendum, Prop. 42
(`prop:L224`) (b), at the finite place. This gives the field `finite` of
`ValuedWindow.Rows`: along the cloud, the internal receiver values read by the
signed samples stay bounded.

At a fixed cloud index each receiver row is bounded (`Hubs.Row.bounded`), but
that bound puts the hub at the origin, and there it grows with the cloud index.
The temperature is `weight * tick b` and the cloud heights are `O(tick b)`,
while the log dimensions grow like `tick b ^ (-2)` and the entries like
`exp (O(R) / temperature)` (resgrid.tex 220–231). Only the hub limit is
uniformly bounded. As in the proof of `lem:fixed5`, move the cloud legs to the
point at distance `R` from the wall, toward the hub. This costs at most
`(R + Y ^ 2 / (2 * R)) * log (card X)`. What remains is a matrix between two
points, whose log price is at most the distance times `log (card D)` plus the
temperature times the log of an entry bound. The lower bound uses a right
inverse in the same way. So only three quantities enter: the temperature times
the log entry bound, the excess `log (card X) - log (card D)`, and
`Y ^ 2 * log (card X)`. At a good evaluation, `TestBound` bounds all three in
signal units.

* `Hubs.Row.abs_bestLimit_le`: the bound for one row, with explicit constants.
* `PriceRows.FrostTest.entrywiseNormBound_row`: the entries of a receiver row at
  a good evaluation, (20.2) at the finite place.
* `PriceRows.FrostTest.abs_values_le`: a receiver value is at most the signal
  times a function of `N` and the weight.
* `SignedSamples.Match.abs_receiver_le`: the same for the values read by a
  successful sample.
* `SignedSamples.limited_receiver_minus`: the eventual bound along the cloud, in
  the form of the field `finite` of `ValuedWindow.Rows`.
-/

namespace SectionConjecture.LogBound

namespace Hubs.Row

open OAI.NumberTheory.Transcendence
open Schanuel.ThermalPrice PadicSchanuel.LocalWeights
open UnitGrid Schanuel.Presentation

variable {p b : ℕ} [Fact p.Prime]

/-- **The hub limit of one row, with explicit constants.** Lemma 22.4
(`lem:fixed5`), trmean.tex 283–311, and the addendum, Prop. 42 (`prop:L224`) (b),
Addendum-Sections-covers-and-abelian-logarithms.tex 1371–1381, at the finite
place. The cloud lies on the wall at heights at most `Y`, and the row and some
right inverse have entries at most `exp A` on the whole torus.

Upper bound, at `h = R`: write `T = T * 1` through the point `side.hub R`.
Moving the cloud there costs at most `(R + Y ^ 2 / (2 * R)) * log (card X)`, since
each leg moves at most `√(R ^ 2 + Y ^ 2)` (the motion law (V2), line 1354). At a
single point the crude bound gives at most `θ * A`. Subtract `R * log (card D)`;
the hub limit is at most the value at `R`.
Lower bound, for every `h`: compose with the right inverse and an identity to
the point `side.hub (-h')`, and bound the inverse in the same way through
`side.hub (-R)`. Neither the entry bound nor the dimensions need to be bounded
separately.

Proof: from `price_motion_le`, `price_motion_le_swap`, `price_atom_le`,
`price_pair_le` and `price_link`. -/
theorem abs_bestLimit_le (r : Row p b) {R Y A G H C : ℝ} (hR : 0 < R)
    (hY : ∀ q ∈ r.cloud.supp, ∃ y, q = wall y ∧ |y| ≤ Y)
    (hT : ∀ z, EntrywiseNormBound (r.T z) (Real.exp A))
    (hS : ∀ z, ∃ S : Matrix r.X r.D ℂ_[p], r.T z * S = 1 ∧
      EntrywiseNormBound S (Real.exp A))
    (hA : r.θ * A ≤ R * G)
    (hH : Real.log (Fintype.card r.X) ≤ Real.log (Fintype.card r.D) + H)
    (hC : Y ^ 2 * Real.log (Fintype.card r.X) ≤ R ^ 2 * C) :
    |r.bestLimit| ≤ R * (G + H + C / 2) := by
  classical
  have hd {h : ℝ} (hh : |h| = R) :
      ∀ q ∈ r.cloud.supp, dist (r.side.hub h) q ≤ R + Y ^ 2 / (2 * R) := by
    intro q hq
    obtain ⟨y, rfl, hy⟩ := hY q hq
    exact dist_hub_wall_le r.side hR hh hy
  set U := r.θ * A + (R + Y ^ 2 / (2 * R)) * Real.log (Fintype.card r.X) -
    R * Real.log (Fintype.card r.D) with hU_def
  have hU : U ≤ R * (G + H + C / 2) := by
    have h1 : Y ^ 2 / (2 * R) * Real.log (Fintype.card r.X) ≤ R * (C / 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have h2 := mul_le_mul_of_nonneg_left hH hR.le
    linarith
  have hθ : Real.exp A ^ r.θ = Real.exp (r.θ * A) := by rw [← Real.exp_mul, mul_comm]
  have : Nonempty (Torus p b) := ⟨fun _ => ⟨1, norm_one⟩⟩
  have hup (z : Torus p b) : r.value z R ≤ U := by
    have h := price_mul r.P (.atom (r.side.hub R) r.D) (.atom (r.side.hub R) r.X) r.cloud
      (r.T z) 1
    rw [Matrix.mul_one] at h
    have h' := h.trans (mul_le_mul (price_atom_le r.P _ (hT z))
      (price_motion_le r.P _ r.cloud (hd (abs_of_pos hR))) (r.P.nonneg ..) (by positivity))
    rw [price_eq_exp r.P r.side r.cloud (r.ne_zero z), hθ, ← Real.exp_add,
      Real.exp_le_exp] at h'
    rw [Row.value]
    linarith
  have hlow (z : Torus p b) (h : ℝ) : -U ≤ r.value z h := by
    obtain ⟨S, hTS, hSb⟩ := hS z
    have k1 := price_mul r.P (.atom (r.side.hub h) r.D) r.cloud
      (.atom (r.side.hub (-(R + |h|))) r.D) (r.T z) S
    have k2 := price_mul r.P r.cloud (.atom (r.side.hub (-R)) r.X)
      (.atom (r.side.hub (-(R + |h|))) r.D) 1 S
    rw [Matrix.one_mul] at k2
    have k3 := price_motion_le_swap r.P (r.side.hub (-R)) r.cloud
      (hd (by rw [abs_neg, abs_of_pos hR]))
    have k4 := price_pair_le r.P (r.side.hub (-R)) (r.side.hub (-(R + |h|))) hSb
    rw [hTS, price_link, r.side.dist_hub, price_eq_exp r.P r.side r.cloud (r.ne_zero z)] at k1
    rw [r.side.dist_hub, hθ] at k4
    have k := k1.trans (mul_le_mul_of_nonneg_left
      (k2.trans (mul_le_mul k3 k4 (r.P.nonneg ..) (by positivity))) (by positivity))
    simp only [← Real.exp_add, Real.exp_le_exp] at k
    rw [abs_of_nonneg (by linarith [neg_abs_le h] : 0 ≤ h - -(R + |h|)),
      show -R - -(R + |h|) = |h| by ring, abs_abs] at k
    rw [Row.value]
    linarith
  have hb : r.bestLimit ≤ U := (ciInf_le r.best_lower R).trans (ciSup_le hup)
  have hb' : -U ≤ r.bestLimit :=
    le_ciInf fun h => (hlow (fun _ => ⟨1, norm_one⟩) h).trans (r.le_best _ h)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Hubs.Row

namespace PriceRows

open JointPlan RowLaws
open OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison VolumeComparison.PriceSelection PadicSchanuel.LocalWeights

attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited Parameters.finite

variable {k : ℝ} {hk : 2 ≤ k} {b j : ℕ} {a : Suite hk b j} {c : Parameters}
  {I : Type} {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {pool : Fountain p} {u : c.Λ}

omit [HasFullValueGroup] in
/-- The size of a block is at least one, by the bound on any of its tests. -/
theorem Suite.one_le_N (a : Suite hk b j) : 1 ≤ a.N := (a.bounded ⟨0, a.pos⟩).one

namespace FrostTest

variable (g : FrostTest c a pool u) {z : Frost c b I p}

/-- **The entries of a receiver row at a good evaluation.** (20.2)
(`eq:biggate5`, trmark.tex 475–478) at the finite place: trchoice.tex 108–116,
and Addendum-Sections-covers-and-abelian-logarithms.tex 1215. Write
`θ = weight * tick b` and `R` for the signal. An entry is a column scalar times
a block entry evaluated at the radii. By the scores,
`θ * log ‖w c‖ ≤ R * N + weight * R / k`. At a good evaluation the offset has
`θ * b < R / 4`, and the slopes stay below the rounded radii with a margin. So
the series of a block entry is bounded by its pole term, and its log norm times
`θ` is at most `R / 4 + (1 + 1 / (2 * k)) * tick b * pit ≤ R / 4 + 5 / 4 * R * N`.

Proof: from `ReceiverRows.norm_matrix_le`, `ReceiverRows.norm_eval_le`,
`ReceiverRows.norm_le_of_scored` and `RowMean.valid`. -/
theorem entrywiseNormBound_row
    (hz : RowMean.safe a.s (units hk b j) a.S (c.weight u) (JointSampling.prime p)
      (z.1.1.2.comp a.ι))
    (v : Fin a.n) [Nonempty (a.Q v)] {N : ℕ} (slot : a.J → Fin N)
    (t : UnitGrid.Torus p N) :
    EntrywiseNormBound ((g.row v slot z).T t)
      (Real.exp ((units hk b j).R * (3 * a.N + c.weight u) / c.charge b u)) := by
  have hr := a.bounded v
  have hA : (1 : ℝ) ≤ c.weight u := g.one
  have hk2 : (2 : ℝ) ≤ k := hk
  have hR := (units hk b j).R_pos
  have hθ : 0 < c.charge b u := c.charge_pos b u
  have hθd : c.charge b u = c.weight u * (units hk b j).lam := rfl
  obtain ⟨-, hbv, hhv⟩ := RowMean.valid hr.depth (by linarith) hz
  set σ := z.1.1.2.comp a.ι
  have hrad (l : a.J) :
      ‖g.x l * ReceiverRows.restrict slot t l ^ (g.wind l : ℕ)‖ = Puiseux.rad a.e g.W l := by
    rw [norm_mul, norm_pow, ReceiverRows.restrict_mem slot t l, one_pow, mul_one, g.exactRad l]
  have hslope (l : a.J) : a.s.h (JointSampling.prime p) σ l < g.W l := by
    have h := hhv l
    simp only [JointSampling.prime, reduceCtorEq, ↓reduceIte, add_zero] at h
    exact ReceiverRows.lt_of_rounded (hr.depth l) (by linarith) hk (g.rounded l) h
  have hdep := ReceiverRows.depth_le_of_rounded (e := a.e) (by linarith) hk
    (fun l => (hr.depth l).le) a.s.m_nonneg g.rounded
  have hpit : (units hk b j).lam * Puiseux.depth a.e a.S a.s.m ≤ (units hk b j).R * a.N :=
    hr.pit
  have e1 : c.charge b u * a.s.b (JointSampling.prime p) σ < (units hk b j).R / 4 := by
    rw [div_lt_iff₀ hR] at hbv
    rw [hθd]
    linarith
  have e2 : c.charge b u * Puiseux.depth a.e g.W a.s.m ≤ 5 / 4 * ((units hk b j).R * a.N) := by
    calc c.charge b u * Puiseux.depth a.e g.W a.s.m
        ≤ c.charge b u * (5 / 4 / c.weight u * Puiseux.depth a.e a.S a.s.m) :=
          mul_le_mul_of_nonneg_left hdep hθ.le
      _ = 5 / 4 * ((units hk b j).lam * Puiseux.depth a.e a.S a.s.m) := by
          rw [hθd]
          field_simp
      _ ≤ 5 / 4 * ((units hk b j).R * a.N) := by linarith
  have e3 : c.weight u * ((units hk b j).R / k) ≤ c.weight u * ((units hk b j).R / 2) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hR.le (by norm_num) hk2)
      (by linarith)
  have e4 : (units hk b j).R ≤ (units hk b j).R * a.N := le_mul_of_one_le_right hR.le hr.one
  have e5 : 0 ≤ (units hk b j).R * c.weight u := by positivity
  refine ⟨(Real.exp_pos _).le, fun i k' => ?_⟩
  refine ReceiverRows.norm_matrix_le (a.T v) ⟨(a.T v).nonempty.choose,
    (a.T v).nonempty.choose_spec⟩ σ (g.w v) g.x (fun l => (g.wind l : ℕ)) slot t
    (Real.exp_pos _).le (fun q c' r r' => ?_) i k'
  refine (mul_le_mul (ReceiverRows.norm_le_of_scored (a.T v) pool.deluge hθ (g.scored v)
    hr.scores c') (ReceiverRows.norm_eval_le (hr.full q c') (v := JointSampling.prime p)
    (by simp [JointSampling.prime]) σ hrad hslope r r') (norm_nonneg _)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, le_div_iff₀ hθ, add_mul, div_mul_cancel₀ _ hθ.ne']
  nlinarith

/-- **Receiver values in signal units.** Lemma 22.4 (`lem:fixed5`), trmean.tex
239–253: the bound is uniform at large cloud index for fixed `k`. The quantities
in resgrid.tex 220–231 grow with the cloud index, but `TestBound` bounds the
combinations used by `Hubs.Row.abs_bestLimit_le`. Write `R` for the signal,
`N = a.N` and `w` for the weight, and take the cloud heights `Y = tick b * k * N`.
Then `Y ^ 2 * log (card X) ≤ R ^ 2 * N ^ 3 * (4 * log N + 1)` by `rad`, `flag_rad`,
`dim` and `tick b ≤ 2 * R / k`. Next `log (card X) - log (card D) ≤ N * log N` by
`cols` and `flags`. The temperature times the log entry bound is at most
`R * (3 * N + w)`, for the row by `entrywiseNormBound_row` and for the pivot
inverse by the scores. The value is the best limit of the row (`values_eq`), or
zero if the window has no rows.

Proof: from `Hubs.Row.abs_bestLimit_le`, `entrywiseNormBound_row`, `values_eq`,
`ReceiverRows.norm_inv_le_of_scored`, `ReceiverRows.log_card_bands_le` and
`ReceiverRows.sq_mul_log_card_bands_le`. -/
theorem abs_values_le
    (hz : RowMean.safe a.s (units hk b j) a.S (c.weight u) (JointSampling.prime p)
      (z.1.1.2.comp a.ι)) (v : Fin a.n) :
    |g.values z v| ≤ (units hk b j).R * (c.weight u + 4 * a.N ^ 3 * (Real.log a.N + 1)) := by
  have hr := a.bounded v
  have hR := (units hk b j).R_pos
  have hA : (1 : ℝ) ≤ c.weight u := g.one
  have hk2 : (2 : ℝ) ≤ k := hk
  have hN : (1 : ℝ) ≤ a.N := hr.one
  have hlN : 0 ≤ Real.log a.N := Real.log_nonneg hN
  have hθ : 0 < c.charge b u := c.charge_pos b u
  cases isEmpty_or_nonempty (a.Q v) with
  | inl hQ =>
    have h0 : g.values z v = 0 := ScoreVariables.vol_zero _ _
    rw [h0, abs_zero]
    positivity
  | inr hQ =>
    let slot := Fintype.equivFin a.J
    rw [g.values_eq v slot slot.injective z]
    have hE : ((units hk b j).R * a.N + c.weight u * ((units hk b j).R / k)) / c.charge b u ≤
        (units hk b j).R * (3 * a.N + c.weight u) / c.charge b u := by
      apply div_le_div_of_nonneg_right _ hθ.le
      have : c.weight u * ((units hk b j).R / k) ≤ c.weight u * (units hk b j).R :=
        mul_le_mul_of_nonneg_left (div_le_self hR.le (by linarith)) (by linarith)
      nlinarith
    have hS (t : UnitGrid.Torus p (Fintype.card a.J)) :
        ∃ S : Matrix (g.row v slot z).X (g.row v slot z).D ℂ_[p],
          (g.row v slot z).T t * S = 1 ∧ EntrywiseNormBound S
          (Real.exp ((units hk b j).R * (3 * a.N + c.weight u) / c.charge b u)) :=
      ⟨ReceiverRows.inverse (a.T v) (g.w v), ReceiverRows.mul_inverse _ _ _ _ _ _ _
        (g.scalar_ne_zero v) t, ReceiverRows.entrywiseNormBound_inverse _ _ (Real.exp_pos _).le
        fun c' => (ReceiverRows.norm_inv_le_of_scored (a.T v) pool.deluge hθ (g.scored v)
          hr.scores c').trans (Real.exp_le_exp.mpr hE)⟩
    have hY : ∀ q ∈ (g.row v slot z).cloud.supp,
        ∃ y, q = Schanuel.Presentation.wall y ∧
          |y| ≤ (units hk b j).lam * (units hk b j).k * a.N := by
      intro q hq
      obtain ⟨y, rfl, hy⟩ :=
        ReceiverRows.exists_wall_of_mem_bank_supp (bands (a.M v) (a.Y v) (a.C v)) hq
      exact ⟨y, rfl, hy.trans (bands_rad_le _ _ _ hr.rad hr.flag_rad)⟩
    have hAθ : (g.row v slot z).θ * ((units hk b j).R * (3 * a.N + c.weight u) /
        c.charge b u) ≤ (units hk b j).R * (3 * a.N + c.weight u) :=
      (mul_div_cancel₀ _ hθ.ne').le
    have hH : Real.log (Fintype.card (g.row v slot z).X) ≤
        Real.log (Fintype.card (g.row v slot z).D) + a.N * Real.log a.N := by
      change Real.log (Fintype.card (bands (a.M v) (a.Y v) (a.C v)).port) ≤
        Real.log (Fintype.card (a.Q v × (a.M v).port)) + _
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have := ReceiverRows.log_card_bands_le hr
      have : 0 ≤ Real.log (Fintype.card (a.Q v)) :=
        Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
      linarith
    have hC := ReceiverRows.sq_mul_log_card_bands_le (M := a.M v) (Y := a.Y v) (C := a.C v) hr
    refine (Hubs.Row.abs_bestLimit_le (g.row v slot z) hR hY
      (fun t => g.entrywiseNormBound_row hz v slot t) hS hAθ hH hC).trans ?_
    have h1 : a.N ≤ a.N ^ 3 := le_self_pow₀ hN (by norm_num)
    have h2 : a.N * Real.log a.N ≤ a.N ^ 3 * Real.log a.N := mul_le_mul_of_nonneg_right h1 hlN
    have h3 : 0 ≤ a.N ^ 3 * Real.log a.N := by positivity
    apply mul_le_mul_of_nonneg_left _ hR.le
    nlinarith

end FrostTest

end PriceRows

namespace SignedSamples

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  {w : Box f.π.A (2 * f.π.a) U₀}
  {P : Packet r E D B W t i w.q}
  {d : ℕ} {v : RowLaws.Parameters} (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
variable {h : ℕ} (z : v.Point p P.Label (Request (2 * f.π.a) d) n)

/-- A list matched with another in other signal units inherits the other's bound
in signal units: if `Same R S x y` with `R ≠ 0`, `0 < S` and `|y i| ≤ S * B`
for all `i`, then `|x e| ≤ |R| * B`. -/
theorem Same.abs_le {q : ℕ} {Rx S B : ℝ} {x : Fin h → ℝ} {y : Fin q → ℝ}
    (hs : Same Rx S x y) (hR : Rx ≠ 0) (hS : 0 < S) (hy : ∀ i, |y i| ≤ S * B) (e : Fin h) :
    |x e| ≤ |Rx| * B := by
  obtain ⟨σ, hσ⟩ := hs
  have hx : x e = Rx * (y (σ e) / S) := by
    rw [← hσ e]
    field_simp
  rw [hx, abs_mul, abs_div, abs_of_pos hS]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hS).mpr (by linarith [hy (σ e)]))
    (abs_nonneg Rx)

variable [HasFullValueGroup] {pool : Fountain p}

namespace Match

variable (T : Match w P d v pool n j)

/-- **A successful sample reads bounded internal values.** Section 23.8 and
Corollary 23.5 (`cor:orduse`), resgrid.tex 213–245. A matched test reads the
receiver values with the factor `Rp / R`, where `R` is the signal (`Reads`). At a
successful sample the local row has cost less than one, so the receiver
evaluation is good (`Packet.local_cost`, `RowMean.passes`), and
`PriceRows.FrostTest.abs_values_le` applies. Its bound increases with `N` and
with the weight, as `1 ≤ N` by `TestBound`.

Proof: from `Packet.local_cost`, `RowMean.passes`,
`PriceRows.FrostTest.abs_values_le` and `Same.abs_le`. -/
theorem abs_receiver_le {Rp Rc V F₀ w₀ : ℝ} {x y : Fin h → ℝ}
    (hr : T.Reads R z Rp Rc x y V) (hc : (T.localRow R).cost z < 1) (hp : Rp ≠ 0)
    (hN : (T.forms z.1.1.2.1).N ≤ F₀) (hw : v.weight T.u ≤ w₀) (e : Fin h) :
    |x e| ≤ |Rp| * (w₀ + 4 * F₀ ^ 3 * (Real.log F₀ + 1)) := by
  obtain ⟨-, hx, -⟩ := hr
  have hcost : (T.receiver z.1.1.2.1).test R (P.atReceiver w d v z T.ν) < 1 :=
    lt_of_eq_of_lt (P.local_cost w d v R T.forms pool T.u T.ν T.receiver z).symm hc
  have hsafe := (RowMean.passes.mp hcost).1
  have h1 := (T.forms z.1.1.2.1).one_le_N
  have hR := (units (P.two w) n j).R_pos
  refine hx.abs_le hp hR (fun i => ((T.receiver _).abs_values_le hsafe i).trans ?_) e
  apply mul_le_mul_of_nonneg_left _ hR.le
  have hF : 0 ≤ F₀ := by linarith
  have h2 : (T.forms z.1.1.2.1).N ^ 3 ≤ F₀ ^ 3 := pow_le_pow_left₀ (by linarith) hN 3
  have h3 : Real.log (T.forms z.1.1.2.1).N ≤ Real.log F₀ := Real.log_le_log (by linarith) hN
  have h4 : 0 ≤ Real.log (T.forms z.1.1.2.1).N := Real.log_nonneg h1
  have h5 := mul_le_mul h2 (add_le_add_right h3 1) (by linarith) (by positivity)
  linarith

end Match

/-- **The field `finite` of `ValuedWindow.Rows`.** Lemma 22.4 (`lem:fixed5`),
trmean.tex 239–253: the internal receiver values stay bounded along the cloud.
Eventually along the cloud, each block reads its internal values from a matched
test at a successful sample, with one bound on the size `N` of the test and one
on the weight. In the realization both come from `Four.Fits` and `Five.Fits`:
`Common` bounds `N` by the envelope, and the weight is at most a power of the
scale. -/
theorem limited_receiver_minus {𝒰 : Ultrafilter ℕ} {S : ℕ → Signed.Block h}
    {Rp F₀ w₀ : ℝ} (hp : Rp ≠ 0)
    (hS : ∀ᶠ n in 𝒰, ∃ (T : Match w P d v pool n j)
      (z : v.Point p P.Label (Request (2 * f.π.a) d) n) (Rc V : ℝ) (y : Fin h → ℝ),
      T.Reads R z Rp Rc (S n).receiver.minus y V ∧ (T.localRow R).cost z < 1 ∧
        (T.forms z.1.1.2.1).N ≤ F₀ ∧ v.weight T.u ≤ w₀)
    (e : Fin h) : ValuedWindow.Limited 𝒰 (fun n => (S n).receiver.minus e) := by
  refine ⟨|Rp| * (w₀ + 4 * F₀ ^ 3 * (Real.log F₀ + 1)), hS.mono fun n hn => ?_⟩
  obtain ⟨T, z, Rc, V, y, hr, hc, hN, hw⟩ := hn
  exact T.abs_receiver_le R z hr hc hp hN hw e

end SignedSamples

end SectionConjecture.LogBound
