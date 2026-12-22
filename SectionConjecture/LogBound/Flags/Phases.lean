import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Instances.Discrete

/-!
# Choosing one phase for all replica levels

For §23, Lemma `lem:orbit`, the nonprivate angles must be fixed *before* the
geometric choices. This proves the selection step from S, Lemma
`lem:limits-phase` ("Keeping the transport angles fixed"), by compactness.

Along with each observed bit string, record for each finite prescription and
each lower bound whether the conditional probability of that prescription is
positive at some later index. This second string depends only on the phase,
so its law is unchanged in a weak limit. A compact subset of good pairs has
measurable projection, which lets us lift a limiting pair to an actual phase.
-/

open Filter MeasureTheory Set ProbabilityTheory Topology
open scoped ENNReal Classical

namespace SectionConjecture.LogBound.Flags.Phases

noncomputable section

private abbrev Pattern := ℕ → Bool
private abbrev Prescription := Finset (ℕ × Bool)
private abbrev History := ℕ × Prescription → Bool
private abbrev Record := History × Pattern

private def bit (a : ℕ × Bool) : Set Record := {r | r.2 a.1 = a.2}

private theorem clopen_bit (a : ℕ × Bool) : IsClopen (bit a) :=
  (isClopen_discrete {a.2}).preimage ((continuous_apply a.1).comp continuous_snd)

private def forbidden (n : ℕ) (F : Prescription) : Set Record :=
  (⋂ a ∈ F, bit a) ∩ {r | r.1 (n, F) = false}

private theorem clopen_forbidden (n : ℕ) (F : Prescription) :
    IsClopen (forbidden n F) :=
  (isClopen_biInter_finset (fun a _ => clopen_bit a)).inter
    ((isClopen_discrete {false}).preimage ((continuous_apply (n, F)).comp continuous_fst))

private theorem many_hits (q : ProbabilityMeasure Record) {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ j, c ≤ q.toMeasure (bit (j, true))) :
    0 < q.toMeasure (⋂ n : ℕ, ⋃ j ≥ n, bit (j, true)) := by
  let tails (n : ℕ) := ⋃ j ≥ n, bit (j, true)
  have ha : Antitone tails := by
    intro n m hnm
    exact iUnion₂_mono' fun j hj => ⟨j, hnm.trans hj, Subset.rfl⟩
  have hm (n) : MeasurableSet (tails n) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      (clopen_bit (j, true)).isClosed.measurableSet
  refine hc.trans_le (ge_of_tendsto
    (tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet) ha
      ⟨0, measure_ne_top q.toMeasure _⟩) (Eventually.of_forall fun n => ?_))
  exact (h n).trans (measure_mono (subset_iUnion₂ (s := fun j (_ : j ≥ n) => bit (j, true))
    n le_rfl))

private theorem compact_witness (p : ℕ → ProbabilityMeasure Record)
    (prior : ProbabilityMeasure History) (hp : ∀ b, (p b).map Prod.fst = prior)
    (hban : ∀ n F, ∀ᶠ b in atTop, (p b).toMeasure (forbidden n F) = 0)
    {c : ℝ≥0∞} (hc : 0 < c)
    (hwin : ∀ j, ∀ᶠ b in atTop, c ≤ (p b).toMeasure (bit (j, true))) :
    ∃ K : Set Record, IsCompact K ∧ 0 < prior.toMeasure (Prod.fst '' K) ∧
      ∀ r ∈ K, (∃ᶠ j in atTop, r.2 j = true) ∧
        ∀ n F, (∀ a ∈ F, r.2 a.1 = a.2) → r.1 (n, F) = true := by
  obtain ⟨q, s, hs, hq⟩ := CompactSpace.tendsto_subseq p
  have hfirst : q.map Prod.fst = prior := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hq continuous_fst
    simp only [Function.comp_apply, hp] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hqwin (j) : c ≤ q.toMeasure (bit (j, true)) := by
    refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hq
      (clopen_bit (j, true)).isClosed)
    exact le_limsup_of_frequently_le (hs.tendsto_atTop.eventually (hwin j)).frequently
  have hqban (n F) : q.toMeasure (forbidden n F) = 0 := by
    refine nonpos_iff_eq_zero.mp (le_trans
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hq
        (clopen_forbidden n F).isOpen) ?_)
    exact liminf_le_of_frequently_le
      ((hs.tendsto_atTop.eventually (hban n F)).mono fun _ h => h.le).frequently
  let bad := ⋃ n, ⋃ F, forbidden n F
  have hnull : q.toMeasure bad = 0 :=
    measure_iUnion_null fun n => measure_iUnion_null (hqban n)
  let good := (⋂ n : ℕ, ⋃ j ≥ n, bit (j, true)) \ bad
  have hg : MeasurableSet good :=
    (MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun j => MeasurableSet.iUnion
      fun _ => (clopen_bit (j, true)).isClosed.measurableSet).diff
      (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun F =>
        (clopen_forbidden n F).isClosed.measurableSet)
  have hpos : 0 < q.toMeasure good := by
    unfold good
    rw [measure_sdiff_null hnull]
    exact many_hits q hc hqwin
  obtain ⟨K, hK, hKc, hKm⟩ := hg.exists_lt_isCompact hpos
  refine ⟨K, hKc, ?_, ?_⟩
  · rw [← hfirst, ProbabilityMeasure.map_apply' _ measurable_fst.aemeasurable
      (hKc.image continuous_fst).measurableSet]
    exact hKm.trans_le (measure_mono (subset_preimage_image _ _))
  · intro r hr
    obtain ⟨hh, hb⟩ := hK hr
    refine ⟨frequently_atTop.mpr fun n => ?_, ?_⟩
    · obtain ⟨j, hj, hjr⟩ := mem_iUnion₂.mp (mem_iInter.mp hh n)
      exact ⟨j, hj, hjr⟩
    · intro n F hF
      by_contra h
      exact hb (mem_iUnion₂.mpr ⟨n, F, (mem_iInter₂.mpr hF), Bool.eq_false_iff.mpr h⟩)

section Sample

variable {Θ : Type*} [MeasurableSpace Θ] {Y : ℕ → Type*} [∀ b, MeasurableSpace (Y b)]
    (κ : ∀ b, Kernel Θ (Y b)) [∀ b, IsMarkovKernel (κ b)]
    (X : ∀ b, Θ × Y b → ℕ → Bool) (hX : ∀ b, Measurable (X b))

private def fits (b : ℕ) (F : Prescription) : Set (Θ × Y b) :=
  ⋂ a ∈ F, {z | X b z a.1 = a.2}

include hX in
private theorem measurableSet_fits (b : ℕ) (F : Prescription) :
    MeasurableSet (fits X b F) :=
  MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
    ((measurable_pi_apply a.1).comp (hX b)) (measurableSet_singleton a.2)

private def possible (n : ℕ) (F : Prescription) : Set Θ :=
  ⋃ b ≥ n, {θ | 0 < κ b θ (Prod.mk θ ⁻¹' fits X b F)}

private def history (θ : Θ) : History :=
  fun a => if θ ∈ possible κ X a.1 a.2 then true else false

include hX in
private theorem measurable_history : Measurable (history κ X) := by
  refine Measurable.of_eval fun a => Measurable.ite ?_ measurable_const measurable_const
  exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const
      (Kernel.measurable_kernel_prodMk_left (κ := κ b) (measurableSet_fits X hX b a.2))

private def record (b : ℕ) (z : Θ × Y b) : Record := (history κ X z.1, X b z)

include hX in
private theorem measurable_record (b : ℕ) : Measurable (record κ X b) :=
  ((measurable_history κ X hX).comp measurable_fst).prodMk (hX b)

variable (μ : Measure Θ) [IsProbabilityMeasure μ]

private def sample (b : ℕ) : ProbabilityMeasure (Θ × Y b) :=
  ⟨μ ⊗ₘ κ b, inferInstance⟩

include hX in
private theorem same_history (b : ℕ) :
    ((sample κ μ b).map (record κ X b)).map Prod.fst =
      ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure Θ) (history κ X) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_fst (measurable_record κ X hX b)]
  change (μ ⊗ₘ κ b).map (history κ X ∘ Prod.fst) = μ.map (history κ X)
  rw [← Measure.map_map (measurable_history κ X hX) measurable_fst]
  exact congrArg (Measure.map (history κ X)) (Measure.fst_compProd μ (κ b))

include hX in
private theorem no_forbidden (n : ℕ) (F : Prescription) (b : ℕ) (hb : n ≤ b) :
    ((sample κ μ b).map (record κ X b)).toMeasure (forbidden n F) = 0 := by
  have hm := (clopen_forbidden n F).isClosed.measurableSet
  rw [ProbabilityMeasure.map_apply' _ (measurable_record κ X hX b).aemeasurable hm]
  change (μ ⊗ₘ κ b) _ = _
  rw [Measure.compProd_apply ((measurable_record κ X hX b) hm)]
  have hz (θ : Θ) :
      κ b θ (Prod.mk θ ⁻¹' (record κ X b ⁻¹' forbidden n F)) = 0 := by
    by_cases H : θ ∈ possible κ X n F
    · have he : Prod.mk θ ⁻¹' (record κ X b ⁻¹' forbidden n F) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        have heq : history κ X θ (n, F) = false := hy.2
        simp [history, H] at heq
      rw [he, measure_empty]
    · have hz' : κ b θ (Prod.mk θ ⁻¹' fits X b F) ≤ 0 :=
        le_of_not_gt fun h => H (mem_iUnion₂.mpr ⟨b, hb, h⟩)
      refine nonpos_iff_eq_zero.mp ((measure_mono ?_).trans hz')
      exact fun _ hy => mem_iInter₂.mpr fun a ha => mem_iInter₂.mp hy.1 a ha
  simp only [hz, lintegral_zero]

omit [∀ b, IsMarkovKernel (κ b)] in
private theorem realize (θ : Θ) (x : Pattern)
    (hx : ∀ n F, (∀ a ∈ F, x a.1 = a.2) → history κ X θ (n, F) = true) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ y : ∀ i, Y (s i), ∀ i j, j < i → X (s i) (θ, y i) j = x j := by
  have lift (n : ℕ) : ∃ b ≥ n, ∃ y : Y b, ∀ j < n, X b (θ, y) j = x j := by
    let F := (Finset.range n).image fun j => (j, x j)
    have hF : ∀ a ∈ F, x a.1 = a.2 := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      rfl
    have hθ : θ ∈ possible κ X n F := by simpa [history] using hx n F hF
    obtain ⟨b, hb, hy⟩ := mem_iUnion₂.mp hθ
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (show
      0 < κ b θ (Prod.mk θ ⁻¹' fits X b F) from hy).ne'
    refine ⟨b, hb, y, fun j hj => ?_⟩
    exact mem_iInter₂.mp hy (j, x j)
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  choose b hb y hy using lift
  obtain ⟨s, hs, hbs⟩ :=
    strictMono_subseq_of_tendsto_atTop (tendsto_atTop_mono hb tendsto_id)
  exact ⟨b ∘ s, hbs, fun i => y (s i), fun i j hj => hy (s i) j (hj.trans_le (hs.id_le i))⟩

include hX in
/-- §23 (`lem:orbit`), fixed-phase selection, S `lem:limits-phase`.
The auxiliary space may vary with the sampling index. At a single phase
we realize longer and longer prefixes of one pattern with infinitely many
ones. No independence across bits or separability of the phase is needed. -/
theorem fixed_phase {c : ℝ≥0∞} (hc : 0 < c)
    (hwin : ∀ j, c ≤ liminf (fun b => (μ ⊗ₘ κ b) {z | X b z j = true}) atTop) :
    ∃ (θ : Θ) (x : ℕ → Bool), (∃ᶠ j in atTop, x j = true) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ y : ∀ i, Y (s i), ∀ i j, j < i → X (s i) (θ, y i) j = x j := by
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  let p := fun b => (sample κ μ b).map (record κ X b)
  have hw (j) : ∀ᶠ b in atTop, d ≤ (p b).toMeasure (bit (j, true)) := by
    filter_upwards [eventually_lt_of_lt_liminf (hdc.trans_le (hwin j))] with b hb
    unfold p
    rw [ProbabilityMeasure.map_apply' _ (measurable_record κ X hX b).aemeasurable
      (clopen_bit _).isClosed.measurableSet]
    exact hb.le
  obtain ⟨K, hK, hpos, hgood⟩ := compact_witness p _ (same_history κ X hX μ)
    (fun n F => (eventually_ge_atTop n).mono (no_forbidden κ X hX μ n F)) hd hw
  change 0 < μ.map (history κ X) (Prod.fst '' K) at hpos
  rw [Measure.map_apply (measurable_history κ X hX) (hK.image continuous_fst).measurableSet] at hpos
  obtain ⟨θ, r, hr, he⟩ := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨ho, hy⟩ := hgood r hr
  exact ⟨θ, r.2, ho, realize κ X θ r.2 (he ▸ hy)⟩

end Sample

end

end SectionConjecture.LogBound.Flags.Phases
