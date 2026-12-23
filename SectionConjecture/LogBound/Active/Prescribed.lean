import SectionConjecture.LogBound.Active.Indices

/-!
# Lifting a prescribed ultrafilter of ordinary indices

Sections 14 and 23.8. When the arithmetic schedule has already
been thinned out, internal stage choices can respect all events
of its prescribed free ultrafilter. No further restriction depends
on a register, a subgroup or a request.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid Transport Availability
open Filter

namespace SectionConjecture.LogBound.Active

noncomputable section

variable {u v : ℕ → ℕ} {c : ℕ}

open Stage

/-- Choose a huge stage inside one prescribed cofinal test. -/
theorem stages_in (hu : StrictMono u) (hv : StrictMono v) {s : Set ℕ}
    (hs : ∃ᶠ i in atTop, i ∈ s) : ∀ᵂ M, ∃ i : ★ ℕ,
      test s i ∧ Huge (value id i) ∧ Huge (value u i) ∧ Huge (value v i) := by
  eventually M =>
  obtain ⟨x, hx⟩ := exists_huge (M := M)
  have h : ∃ i : ★ ℕ, test s i ∧ x ≤ value id i ∧ x ≤ value u i ∧ x ≤ value v i := by
    unfold value test
    transfer +merge
    obtain ⟨n, hn⟩ := exists_nat_gt x
    obtain ⟨i, hi, hin⟩ := (hs.and_eventually (eventually_ge_atTop n)).exists
    have hi' : x ≤ (i : ℝ) := hn.le.trans (by exact_mod_cast hin)
    exact ⟨i, hi, hi', hi'.trans (by exact_mod_cast hu.id_le i),
      hi'.trans (by exact_mod_cast hv.id_le i)⟩
  obtain ⟨i, h₀, h₁, h₂, h₃⟩ := h
  exact ⟨i, h₀, fun n => (hx n).trans_le h₁, fun n => (hx n).trans_le h₂,
    fun n => (hx n).trans_le h₃⟩

namespace Stage

private theorem split_test (s t : Set ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, test (s ∩ t) i → test s i ∧ test t i := by
  eventually M =>
  intro i h
  unfold test at *
  transfer +merge [h]
  exact h

private abbrev base (u v : ℕ → ℕ) (c : ℕ) : Filter (Stage u v c) :=
  comap Stage.world World.good

private theorem projects : Tendsto Stage.world (base u v c) World.good :=
  tendsto_iff_comap.mpr le_rfl

/-- Impose the ordinary tests in addition to all the transfer laws. -/
def prescribed (u v : ℕ → ℕ) (c : ℕ) (L : Filter ℕ) : Filter (Stage u v c) where
  sets := {A | ∃ s ∈ L, ∀ᶠ q in base u v c, test (M := q.world) s q.i → q ∈ A}
  univ_sets := ⟨Set.univ, univ_mem, .of_forall fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s, hs, h⟩ hsub
    exact ⟨s, hs, h.mono fun _ hq e => hsub (hq e)⟩
  inter_sets := by
    rintro _ _ ⟨s, hs, h⟩ ⟨t, ht, k⟩
    refine ⟨s ∩ t, inter_mem hs ht, ?_⟩
    filter_upwards [h, k, projects.eventually (split_test s t)] with q a b d e
    obtain ⟨es, et⟩ := d q.i e
    exact ⟨a es, b et⟩

variable {L : Filter ℕ}

/-- Imposing ordinary events keeps every eventual transfer law. -/
theorem prescribed_good : Tendsto Stage.world (prescribed u v c L) World.good := by
  apply tendsto_iff_comap.mpr
  intro A h
  exact ⟨Set.univ, univ_mem, (show ∀ᶠ q in base u v c, q ∈ A from h).mono fun _ hq _ => hq⟩

/-- Every event in the prescribed filter holds on the projected indices. -/
theorem prescribed_le {U : Filter (Stage u v c)}
    (h : U ≤ prescribed u v c L) (hg : Tendsto Stage.world U World.good) :
    indices hg ≤ L := by
  intro s hs
  exact (mem hg).mpr (h (show {q : Stage u v c | test (M := q.world) s q.i} ∈
    prescribed u v c L from ⟨s, hs, .of_forall fun _ he => he⟩))

/-- The eventual tests imposed in the definition of `prescribed`
have the finite intersection property, uniformly in the sequences
and the ordinary filter. -/
theorem prescribed_exists :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {u v : ℕ → ℕ}, StrictMono u → StrictMono v →
      ∀ L : Filter ℕ, L.NeBot → L ≤ atTop → (prescribed u v c L).NeBot := by
  obtain ⟨c, hc, h⟩ := grids
  refine ⟨c, hc, ?_⟩
  intro u v hu hv L hL htop
  rw [neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨s, hs, ht⟩
  have hf : ∃ᶠ i in atTop, i ∈ s :=
    (show ∀ᶠ i in L, i ∈ s from hs).frequently.filter_mono htop
  obtain ⟨t, ht', he⟩ := ht
  have ht'' : ∀ᶠ M in World.good, M ∈ t := ht'
  obtain ⟨M, hM, ar, br, g, f, e⟩ :=
    (ht''.and (Arith.event.and (BandRules.event.and
      (h.and ((stages_in hu hv hf).and engines))))).exists
  let : Arith M := ar
  let : BandRules M := br
  obtain ⟨i, hi, hi₀, hi₁, hi₂⟩ := f
  let q : Stage u v c := ⟨M, i, hi₀, hi₁, hi₂, e _ hi₁, g⟩
  exact @he q hM hi

end Stage

/-- Specify *every* ordinary event in advance. This applies in
particular to an ultrafilter obtained by extracting convergent
centres on any retained subsequence. -/
theorem lift_indices :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {u v : ℕ → ℕ}, StrictMono u → StrictMono v →
      ∀ L : Ultrafilter ℕ, L.toFilter ≤ atTop →
      ∃ U : Ultrafilter (Stage u v c), ∃ hU : Tendsto Stage.world U.toFilter World.good,
        indices hU = L.toFilter := by
  obtain ⟨c, hc, h⟩ := Stage.prescribed_exists
  refine ⟨c, hc, ?_⟩
  intro u v hu hv L hL
  have := h hu hv L.toFilter L.neBot hL
  let U := Ultrafilter.of (prescribed u v c L.toFilter)
  have he : U.toFilter ≤ prescribed u v c L.toFilter := Ultrafilter.of_le _
  have hg : Tendsto Stage.world U.toFilter World.good := prescribed_good.mono_left he
  exact ⟨U, hg, L.unique (prescribed_le he hg) (free hg)⟩

end
end SectionConjecture.LogBound.Active
