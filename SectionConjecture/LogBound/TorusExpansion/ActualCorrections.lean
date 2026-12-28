import SectionConjecture.LogBound.TorusExpansion.CorrectedRecords
import SectionConjecture.LogBound.TorusExpansion.CompareDivisions
import SectionConjecture.LogBound.SignedSamples.ReceiverRoots
import SectionConjecture.LogBound.SmallDivision.DivisionLipschitz

/-!
# Doubt 4b: the actual corrections and the two base points

Register #3672, doubt 4b. Proof-Bands §§12, 14–15, Proof-InternalSpecialization §1 and
Proof-MarkedFibres, "Equality of germs and weights".

Fix a receiver event of the packet: a label `a`, a request `μ` and an embedding `w` in
`P.readings.event a μ`. Take the representative `j` of `MarkedAgreement.Plan.record`. Its divided
sample tuple `localEntries P u z j` is the actual receiver tuple.

* `actual_corrections`: there is one receiver time, the image `θ` of the arc time. At `θ`, every
  ordinary slot of the actual tuple differs from the truncated arc by at most `exp (-k ^ (1 + ε))`.
  The bound is uniform in the label, the request, the embedding and the slot. The coefficients of
  the truncation are read on the fixed coefficient field, so the truncated values do not depend
  on the event. The proof goes through the local input of the tape. `entries_close` compares the
  sample tuple with it, slot by slot. The group slots use the closeness of the two roots at the
  level, and the horizontal slots the closeness of the two evaluations. The vertical slots also
  use the doubling argument of Proof-Bands §15 (`SmallDivision.Disk.values_lipschitz`), which needs
  the fixed doubling denominator to be bounded below on the disk. `MovingGates.deep_tail` then
  compares the local input with the truncated arc.
* `actual_deep`: for any assignment of slots to the error axes of a lead block, these differences
  are the `hd` input of `ReceiverRoots.deep_corrections`.
* `actual_base`: at the same representative, the designated corrections are those of
  `Interpolation.Corrects`, read at the algebraic centre of the label. Under the embedding, its
  designated values are the actual ones. This is the hypothesis of `compare_divisions`, which
  pairs the full fibres and identifies the arc and common readings on the shared increments.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds LocalSplitting.Receiver
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

open PeriodBounds.ExactCosts MarkedDraws MarkedCentres MarkedTransfer MarkedAgreement
open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
attribute [local instance] Packet.ground Packet.tower

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}
  {r : Stages f C₁} {E : IntermediateField f.π.F ℂ_[p]} {D : s.Ring c}
  {W : Set (D.S → ℂ_[p])}
  {Z : MarkedJets.Preparation T z} {H : D.ListOnOpen z Z.rate Z.field Z.exponent}

/-- The arc of a slot at level `n`, truncated after degree `⌊h ^ 2⌋₊` and evaluated at the arc
time. The coefficients are read on the fixed coefficient field, so the value is the same for
every receiver agreeing with it there. -/
def truncAt (Y : Interpolation A c₀ d) (n : ℕ) (h : ℝ) (i : Slots σ ρ f.π.a ⊕ τ) : ℂ_[p] :=
  (PowerSeries.trunc (⌊h ^ 2⌋₊ + 1) (Y.arc n i)).eval₂
    ((algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom) (algebraMap k ℂ_[p] Q.rule.t.val)

omit [CharZero k] [Finite σ] [Finite ρ] [Finite τ] in
/-- The local input of the tape at level `n`, read in `ℂ_p`, is the divided tuple of the
completed local point, divided at the root of depth `n` of its point in the disk. -/
theorem completion_input (n : ℕ) (e : Slots σ ρ f.π.a) :
    completion k p (input hv hw d n (.inl e)) =
      ((D.evaluate D.localPoint z).divide l.sectionAtZero (2 ^ n)
        (B₀.root B₀.of_complete x.odd (Approximation.p_lt_one p) n
          (hw.embed d.center)).val).entries u e := by
  rw [hw.root d n]
  have h3 := MarkedJets.map_divide l.sectionAtZero (s.logTuple z) (d.root n).val (completion k p)
    (d.point n)
  have h4 := congrFun (Tuple.map_entries (completion k p)
    ((s.logTuple z).divide l.sectionAtZero (2 ^ n) (d.root n).val) u) e
  rw [h3] at h4
  exact h4.symm

omit [CharZero k] [Finite σ] [Finite ρ] [Finite τ] in
/-- **Slot by slot.** Compare two divided tuples of the ring at the same level `n`: two
evaluations `g`, `g'` of the common algebra, whose undivided points `y`, `y'` lie in the disk,
each divided at its root of depth `n` in the disk. Suppose the points are `t`-close in the disk
coordinates, and the evaluations are `t`-close on the horizontal and vertical logarithm entries.
Then every ordinary slot of the two tuples is `K t`-close. The constant depends on the disk and
on the fixed doubling law, not on `n`. It needs a lower bound on the doubling denominator over
the disk (`Disk.values_lipschitz`). -/
theorem entries_close (hu : ∀ a, u a ∈ B₀.s) {κ : ℝ} (hκ : 0 < κ)
    (hden : ∀ y : B₀.Point, κ ≤ ‖MvPolynomial.aeval (y.val ∘ u) T.law.den‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ∀ (n : ℕ) (g g' : D.S →ₐ[k] ℂ_[p]) (y y' : B₀.Point),
      y.val = g.comp D.projected → y'.val = g'.comp D.projected →
      AV.Local.Near B₀.s y'.val y.val t →
      (∀ a, ‖g (D.z (z a)) - g' (D.z (z a))‖ ≤ t) → (∀ a, ‖g (D.v a) - g' (D.v a)‖ ≤ t) →
      ∀ e : Slots σ ρ f.π.a,
        ‖((D.evaluate g z).divide l.sectionAtZero (2 ^ n)
            (B₀.root B₀.of_complete x.odd (Approximation.p_lt_one p) n y).val).entries u e -
          ((D.evaluate g' z).divide l.sectionAtZero (2 ^ n)
            (B₀.root B₀.of_complete x.odd (Approximation.p_lt_one p) n y').val).entries u e‖ ≤
          K * t := by
  obtain ⟨K, hK, hk⟩ := B₀.values_lipschitz B₀.of_complete x.odd (Approximation.p_lt_one p)
    l.sectionAtZero T hκ hden
  have h2 (n : ℕ) : ‖((2 ^ n : ℕ) : ℂ_[p])‖ = 1 :=
    Disk.norm_power x.odd (Approximation.p_lt_one p) n
  refine ⟨K + 1, by positivity, fun t ht n g g' y y' hy hy' hn hz hv' e => ?_⟩
  have hK1 : t ≤ (K + 1) * t := by nlinarith
  rcases e with b | a | a
  · exact ((B₀.near_roots B₀.of_complete x.odd (Approximation.p_lt_one p) n y' y ht).mpr hn
      (u b) (hu b)).trans hK1
  · change ‖(1 + g (D.z (z a)) / ((2 ^ n : ℕ) : ℂ_[p])) -
      (1 + g' (D.z (z a)) / ((2 ^ n : ℕ) : ℂ_[p]))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← sub_div, norm_div, h2, div_one]
    exact (hz a).trans hK1
  · have hd := hk t ht n y' y hn a
    rw [hy, hy'] at hd
    change ‖(1 + (g (D.v a) + (D.evaluate g z).discrepancy l.sectionAtZero (2 ^ n)
        (B₀.root B₀.of_complete x.odd (Approximation.p_lt_one p) n y).val a) /
          ((2 ^ n : ℕ) : ℂ_[p])) -
      (1 + (g' (D.v a) + (D.evaluate g' z).discrepancy l.sectionAtZero (2 ^ n)
        (B₀.root B₀.of_complete x.odd (Approximation.p_lt_one p) n y').val a) /
          ((2 ^ n : ℕ) : ℂ_[p]))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← sub_div, norm_div, h2, div_one, add_sub_add_comm]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hv' a).trans hK1) ?_)
    exact hd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le)

omit [CharZero k] in
/-- A constant times the original accuracy `exp (-k ^ (1 + γ / 8) / 2)` is eventually below
`exp (-k ^ (1 + ε))`, for every `ε < γ / 8`. -/
theorem eventually_const (r : Stages f C₁) {ε : ℝ} (hγ : ε < r.window.γ / 8) (K : ℝ) :
    ∀ᶠ i in atTop, K * exp (-r.accuracy i / 2) ≤ exp (-((r.round.k i : ℝ) ^ (1 + ε))) := by
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  have h1 := hk.eventually (MarkedCatalogue.eventually_accuracy
    (γ := (8 * ε + r.window.γ) / 2) (ε := ε) (by linarith))
  have h2 := hk.eventually (MarkedCatalogue.eventually_accuracy
    (γ := r.window.γ) (ε := (8 * ε + r.window.γ) / 2 / 8) (by linarith))
  have h3 := (Real.tendsto_exp_atTop.comp (Filter.Tendsto.atTop_div_const
    (by norm_num : (0 : ℝ) < 4) r.accuracy_grows)).eventually_ge_atTop K
  filter_upwards [h1, h2, h3] with i h1 h2 h3
  simp only [Function.comp_apply] at h3
  have ha : r.accuracy i = (r.round.k i : ℝ) ^ (1 + r.window.γ / 8) := rfl
  calc K * exp (-r.accuracy i / 2) ≤ exp (r.accuracy i / 4) * exp (-r.accuracy i / 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = exp (-(r.accuracy i / 4)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ exp (-((r.round.k i : ℝ) ^ (1 + ε))) := by
        apply Real.exp_le_exp.mpr
        rw [ha]
        linarith

/-- **Doubt 4b, the actual corrections.** At a receiver event take the representative of
`Plan.record`. Every ordinary slot of its divided sample tuple, designated or not, is within
`exp (-k ^ (1 + ε))` of the truncated arc at the one receiver time. Here `k` is the arithmetic
size of the stage. The bound is uniform in the packet, the label, the request, the embedding and
the slot. The torus values `τ` are not corrected: both sides evaluate them on the displaced
section.

The proof compares the sample tuple with the local input of the tape (`entries_close`), then the
local input with the truncated arc (`MovingGates.deep_tail`). The vertical slots need the
doubling denominator of the fixed law to be bounded below on the disk (`hden`), a condition on
the fixed disk alone. -/
theorem actual_corrections (Y : Interpolation A c₀ d) (r : Stages f C₁) {ε : ℝ}
    (hε : ε < 1) (hγ : ε < r.window.γ / 8) (hR : 0 < R) (hu : ∀ a, u a ∈ B₀.s)
    {κ : ℝ} (hκ : 0 < κ)
    (hden : ∀ y : B₀.Point, κ ≤ ‖MvPolynomial.aeval (y.val ∘ u) T.law.den‖)
    (X : Plan s c Z) (hi : X.Included E) (hg : W ⊆ X.guard D) :
    ∀ᶠ i in atTop, ∀ {t q : ℕ} (P : Packet r E D B₀ W t i q)
      (C : ∀ a : P.Label, Centre P a H) (a : P.Label) (μ : Fin (2 * f.π.a) → ℤ)
      (w : qbar →+* ℂ_[p]), w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a μ →
      ∃ j, Actual P a μ w j ∧
        (w.comp (C a).ext.toQ) ∘ MarkedJets.entries (C a).g (r.level i) =
          localEntries P u z j ∧
        ∀ e : Slots σ ρ f.π.a,
          ‖localEntries P u z j e - Y.truncAt (r.level i) (r.round.k i) (.inl e)‖ ≤
            exp (-((r.round.k i : ℝ) ^ (1 + ε))) := by
  classical
  have : Fintype ρ := Fintype.ofFinite ρ
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  have hψ : (localPlace Q.ground.ξ).cHom.comp Q.ground.φ =
      (algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom :=
    congrArg (algebraMap (PadicAlgCl p) ℂ_[p]).comp Q.ground.agrees
  refine (entries_close (D := D) (T := T) (z := z) hu hκ hden).elim fun K hK' => ?_
  let L : Finset D.S := Finset.univ.image (fun a => D.z (z a)) ∪ Finset.univ.image D.v
  have hy' : (hw.embed d.center).val = D.localPoint.comp D.projected := by
    change (completion k p).comp d.center.val = _
    rw [d.actual]
    rfl
  filter_upwards [hk.eventually (Q.rule.deep_tail hε (by omega)),
    D.precise L r.accuracy_grows, eventually_const r hγ K] with i htail hprec hK
  intro t q P C a μ w he
  refine (X.record (P := P) (a := a) (ν := μ) (H := H) (C a) w hi hg he).elim fun j hj => ?_
  refine ⟨j, hj.1, hj.2, fun e => ?_⟩
  have hgap := P.point.lifted.close j
  have hnear := hprec (P.point.lifted.eval j) hgap
  have h1 : ‖localEntries P u z j e - completion k p (input hv hw d (r.level i) (.inl e))‖ ≤
      exp (-((r.round.k i : ℝ) ^ (1 + ε))) := by
    rw [completion_input]
    refine (hK'.2 _ (Real.exp_pos _) (r.level i) (P.point.lifted.eval j) D.localPoint
      (P.point.lifted.base P.point.admissible j) (hw.embed d.center) rfl hy' ?_ ?_ ?_ e).trans hK
    · rw [hy']
      exact P.point.admissible.precise _ hgap
    · exact fun a => hnear _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_univ a)))
    · exact fun a => hnear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_univ a)))
  have h2 : ‖completion k p (input hv hw d (r.level i) (.inl e)) -
      Y.truncAt (r.level i) (r.round.k i) (.inl e)‖ ≤
      exp (-((r.round.k i : ℝ) ^ (1 + ε))) := by
    have hj := htail _ c₀ A.expansion.chart (Y.targets (r.level i)) (Y.values (r.level i))
      (.inl e)
    rw [hψ] at hj
    exact hj
  rw [← dist_eq_norm] at h1 h2 ⊢
  exact (dist_triangle_max _ _ _).trans (max_le h1 h2)

open SignedSamples in
/-- **The consumer.** Assign a slot to each axis of a lead block. On its error axes, differences
bounded as in `actual_corrections` are the `hd` input of `ReceiverRoots.deep_corrections`, so
they pay for the correction disks of depth at most `C₀ κ`, whatever the root orders. -/
theorem actual_deep {κ α s₁ G₁ count : ℝ} {hk : 2 ≤ κ} {n₁ j₁ h₁ o₁ : ℕ} {q₁ : ℝ}
    {v : MarkedRows hk n₁ j₁ h₁ q₁ o₁} {Bd : Scales.Band} {Qs : Finset ℚ} {Cc : ℝ}
    {τ' : qbar →+* ℂ_[p]} (L : v.LeadGates Bd s₁ G₁ count ⟨p, Fact.out⟩ Qs Cc τ')
    {Sl : Type} (actual trunc : Sl → ℂ_[p]) (slot : v.L → Sl)
    {C₀ ε : ℝ} (hC : C₀ ≤ κ ^ ε) (ha : 0 ≤ α) (hS : ∀ l ∈ L.errors, v.S l ≤ C₀ * κ)
    (hd : ∀ e, ‖actual e - trunc e‖ ≤ exp (-(κ ^ (1 + ε)))) :
    ∀ l ∈ L.errors, ‖actual (slot l) - trunc (slot l)‖ ≤ exp (-(v.S l / κ ^ α)) :=
  L.deep_corrections hC ha hS (actual ∘ slot) (trunc ∘ slot) fun l _ => hd (slot l)

/-- **Doubt 4b, the base point at the same representative.** For each packet fix one conjugation
`g` of the algebraic numbers, aligning the coefficient field of the tape with the centres. At a
receiver event take a place `ξ` reading the conjugated embedding and the representative `j` of
`Plan.record`. Read the algebraic centre `v` of the label at the level through
`χ = g⁻¹ ∘ ext`. Then its group coordinates are those of the actual sample point `Q_ϖ` at `j`.
Its designated coordinates have corrections (`Interpolation.Corrects`) at the same receiver time.
These are the hypotheses on the centre in `compare_divisions` with `n = r.level i` and
`h = k`. That theorem then pairs the full fibres and identifies the arc and common readings for
every shared increment. -/
theorem actual_base (Y : Interpolation A c₀ d) (r : Stages f C₁) {R₀ ε δ : ℝ}
    (hγ : ε < r.window.γ / 8) (hu : ∀ a, u (ν.index a) ∈ B₀.s)
    (htail : ∀ᶠ h : ℝ in atTop, ∀ n, Y.CorrectsAt n R₀ h ε δ)
    (X : Plan s c Z) (hi : X.Included E) (hg : W ⊆ X.guard D)
    (hF : TorusCharts.Contains E Q.ground.F) :
    ∀ᶠ i in atTop, ∀ {t q : ℕ} (P : Packet r E D B₀ W t i q)
      (C : ∀ a : P.Label, Centre P a H),
      ∃ g : qbar ≃ₐ[ℚ] qbar, (∀ a x, g (Q.ground.φ x) = (C a).ext.toQ x.val) ∧
      ∀ a (μ : Fin (2 * f.π.a) → ℤ) (w : qbar →+* ℂ_[p]),
        w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a μ →
        ∃ (ξ : qbar →+* PadicAlgCl p) (j : P.point.C.sample.R.reps),
          (localPlace ξ).cHom = w.comp g.toRingEquiv.toRingHom ∧ Actual P a μ w j ∧
          (w.comp (C a).ext.toQ) ∘ MarkedJets.entries (C a).g (r.level i) =
            localEntries P u z j ∧
          let χ := g.symm.toRingEquiv.toRingHom.comp (C a).ext.toQ
          let v := (C a).g.q (r.level i)
          (∀ e : σ, (localPlace ξ).cHom (χ (v (u e))) = (P.point.middle j).val (u e)) ∧
          Y.Corrects (r.level i) R₀ (r.round.k i) δ (localPlace ξ).cHom
            (fun e => χ (v (u (ν.index e)))) := by
  filter_upwards [Y.records (H := H) r hγ hu htail X hi hg hF] with i h
  intro t q P C
  have h' : Y.CorrectsRecords (P := P) (H := H) R₀ δ C := h P C
  unfold CorrectsRecords at h'
  obtain ⟨g, hcopy, hrec⟩ := h'
  refine ⟨g, hcopy, fun a μ w he => ?_⟩
  refine (hrec a μ w he).elim fun ξ h2 => h2.elim fun j h2 => ?_
  refine ⟨ξ, j, h2.1, h2.2.1, h2.2.2.1, fun e => ?_, ?_⟩
  · have hh : w ((C a).ext.toQ ((C a).g.q (r.level i) (u e))) =
        (P.point.middle j).val (u e) := congrFun h2.2.2.1 (.inl e)
    refine (RingHom.congr_fun h2.1 _).trans ?_
    exact (congrArg w (g.apply_symm_apply ((C a).ext.toQ ((C a).g.q (r.level i) (u e))))).trans hh
  · exact (congrArg (fun ω : qbar →+* ℂ_[p] => Y.Corrects (r.level i) R₀ (r.round.k i) δ ω
      (fun e => g.symm ((C a).ext.toQ ((C a).g.q (r.level i) (u (ν.index e)))))) h2.1).mpr
      h2.2.2.2

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
