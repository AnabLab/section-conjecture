import SectionConjecture.LogBound.SeedEstimates.VerticalPath
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearRoutesProof

/-!
# Uniform choices for vertical comparison

Trmark 164–186 and trcal 238–246. Keep each lift's itinerary, note
names and integral matrix while moving its interpolated vertices.
Fix a common determinant bound and a positive separation radius on
neighbourhoods of all the lifts before issuing any addresses.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedCharts
open Filter Topology

/-- Separation of the cusp from the other holes and of the reference
point from every hole, measured in the normalized line coordinate. -/
def Margin (S : Bottom) (a : S.A →+* ℂ) (r : ℝ) : Prop :=
  r ≤ 1 ∧ ∀ j ∈ S.C.holes, (a j = a S.c ∨ r ≤ ‖a j - a S.c‖) ∧
    r ≤ ‖a j - a S.c - 1‖

variable {S : Bottom}

theorem Margin.mono {a : S.A →+* ℂ} {r r' : ℝ} (h : Margin S a r) (le : r' ≤ r) :
    Margin S a r' :=
  ⟨le.trans h.1, fun j hj => ⟨(h.2 j hj).1.imp_right le.trans, le.trans (h.2 j hj).2⟩⟩

/-- In particular the auxiliary section itself is permissible when it
is normalized to displacement one. -/
theorem avoids_aux (a : S.A →+* ℂ) (normalized : S.C.aux = S.c + 1) :
    ∀ j ∈ S.C.holes, a j ≠ a S.c + 1 := by
  intro j hj eq
  have h := ((S.C.clear j hj).map a).ne_zero
  rw [map_sub, normalized, map_add, map_one, eq, sub_self] at h
  exact h rfl

private theorem margin_near {Y : Type} [TopologicalSpace Y] (a : Y → S.A →+* ℂ)
    (x : Y) (cont : ∀ f, ContinuousAt (fun y => a y f) x)
    (cusp : S.c ∈ S.C.holes) (ok : ∀ j ∈ S.C.holes, a x j ≠ a x S.c + 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ y in 𝓝 x, Margin S (a y) r := by
  have each (j : S.C.holes) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ y in 𝓝 x,
      (a y j = a y S.c ∨ r ≤ ‖a y j - a y S.c‖) ∧ r ≤ ‖a y j - a y S.c - 1‖ := by
    have sep : 0 < ‖a x j - a x S.c - 1‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro e
      exact ok j j.property (by linear_combination e)
    have gap : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ y in 𝓝 x,
        a y j = a y S.c ∨ r ≤ ‖a y j - a y S.c‖ := by
      by_cases h : j.val = S.c
      · exact .of_forall fun _ => .of_forall fun _ => .inl (congrArg _ h)
      have ne := ((S.C.sep _ j.property _ cusp h).map (a x)).ne_zero
      rw [map_sub] at ne
      filter_upwards [(eventually_lt_nhds (norm_pos_iff.mpr ne)).filter_mono nhdsWithin_le_nhds] with r hr
      exact (((cont j).sub (cont S.c)).norm.eventually (le_mem_nhds hr)).mono
        fun _ h' => .inr h'
    filter_upwards [gap, (eventually_lt_nhds sep).filter_mono nhdsWithin_le_nhds] with r hr he
    exact hr.and ((((cont j).sub (cont S.c)).sub continuousAt_const).norm.eventually
      (le_mem_nhds he))
  filter_upwards [eventually_all.mpr each, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr he
  filter_upwards [eventually_all.mpr hr] with y hy
  exact ⟨he.le, fun j hj => hy ⟨j, hj⟩⟩

/-- A finite set of reference lifts. The number and identities of the
addresses that will use their neighbourhoods play no part in the bounds.
The notes of every route are read on its moving marked lift. -/
theorem reference_bounds {J : Type} [Finite J]
    {T : J → Type} [∀ i, TopologicalSpace (T i)] {P : ∀ i, MarkedLines (T i)}
    {I : J → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {B : ∀ i, Bell (P i) (I i)} {Z : J → Type} {L : J → Bottom}
    (c : ∀ i, ShearRoutes (B i) (Z i)) (x : ∀ i, (P i).Y)
    (a : ∀ i, (P i).Y → (L i).A →+* ℂ) (f : ∀ i, (P i).Y → Z i → ℂ)
    (cont : ∀ i h, ContinuousAt (fun y => a i y h) (x i))
    (cusp : ∀ i, (L i).c ∈ (L i).C.holes)
    (ok : ∀ i, ∀ j ∈ (L i).C.holes, a i (x i) j ≠ a i (x i) (L i).c + 1)
    (vertices : ∀ i z, Continuous (fun y => f i y z))
    (sings : ∀ i, (c i).Sings (f i (x i)) (x i)) :
    ∃ (D : ℕ) (r : ℝ), 0 < r ∧ ∀ i, (c i).mat.det ≠ 0 ∧ (c i).mat.det.natAbs ≤ D ∧
      ∀ᶠ y in 𝓝 (x i), Margin (L i) (a i y) r ∧ (c i).Sings (f i y) y := by
  obtain ⟨D, hD⟩ := (eventually_all.mpr fun i => eventually_ge_atTop (c i).mat.det.natAbs).exists
  have h := eventually_all.mpr fun i =>
    margin_near (S := L i) (a i) (x i) (cont i) (cusp i) (ok i)
  obtain ⟨r, hr, pos⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨D, r, pos, fun i => ⟨(c i).det, hD i, (hr i).and ?_⟩⟩
  exact ShearRoutes.By.moving stride_abides (f := f i) (vertices i) (sings i)

/-- Pass to a neighbourhood of the base point. On each nearby
fibre take the mark at exactly displacement one. In particular,
a horizontal address need not prescribe this reference marking. -/
theorem near_at_one {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [Fintype I] [DecidableEq I] {B : Bell P I} {Z : Type}
    {c : ShearRoutes B Z} {x : P.Y} {r : ℝ}
    (a : T → S.A →+* ℂ) (f : T → Z → ℂ)
    (cont : ContinuousAt (fun t => a t S.c) (P.base x))
    (origin : P.z x = a (P.base x) S.c + 1)
    (h : ∀ᶠ y in 𝓝 x, Margin S (a (P.base y)) r ∧ c.Sings (f (P.base y)) y) :
    ∀ᶠ t in 𝓝 (P.base x), Margin S (a t) r ∧
      ∃ y, P.base y = t ∧ P.z y = a t S.c + 1 ∧ c.Sings (f t) y := by
  have ht : Tendsto (fun t => (t, a t S.c + 1)) (𝓝 (P.base x)) (𝓝 (P.co x)) := by
    rw [P.co_eq x, origin]
    exact tendsto_id.prodMk_nhds (cont.tendsto.add tendsto_const_nhds)
  filter_upwards [ht (P.local_co.isOpenMap.image_mem_nhds h)] with t he
  obtain ⟨y, hy, eq⟩ := he
  have e : P.base y = t := (Prod.mk.inj eq).1
  change Margin S (a (P.base y)) r ∧ c.Sings (f (P.base y)) y at hy
  rw [e] at hy
  exact ⟨hy.1, y, e, (Prod.mk.inj eq).2, hy.2⟩

end

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
