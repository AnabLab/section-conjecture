import SectionConjecture.LogBound.FlagLimits.Profile

/-!
# One outer limit for every reading time

Lemma 15.2 (`lem:source`) and Theorem 17.4 (`thm:short`). Use
the ultrafilter fixed before selecting the subgroup tests.
-/

open Filter Topology

namespace SectionConjecture.LogBound.FlagLimits

noncomputable section

open Flags Axis

variable {b : ℕ} {C : ℝ} {ι : Type*} {z : ι → Profile}

/-- Preservation of each inequality under a pointwise limit. -/
theorem Valid.limit {l : Filter ι} [l.NeBot] {p : Profile} (hp : Tendsto z l (𝓝 p))
    (hz : ∀ᶠ i in l, Valid b C (z i)) : Valid b C p := by
  have h := tendsto_pi_nhds.mp hp
  have hs : Tendsto (fun i => speed b (z i)) l (𝓝 (speed b p)) :=
    tendsto_finsetSum _ fun j _ => h (layer j)
  have ha : Tendsto (fun i => amount b (z i)) l (𝓝 (amount b p)) :=
    tendsto_finsetSum _ fun j _ => h (len (j+1))
  constructor
  · intro k
    have hc : IsClosed (box C k) := by cases k <;> exact isClosed_Icc
    exact hc.mem_of_tendsto (h k) (hz.mono fun i hi => hi.bounded k)
  · exact tendsto_nhds_unique (h (len (b+1))) (tendsto_const_nhds.congr'
      (hz.mono fun i hi => hi.stop.symm))
  · exact le_of_tendsto hs (hz.mono fun i hi => hi.cap)
  · intro t
    exact le_of_tendsto_of_tendsto (h (signal t)) (hs.const_mul _)
      (hz.mono fun i hi => hi.positive t)
  · intro t T ht
    exact le_of_tendsto_of_tendsto (((h (signal 0)).const_mul _).add
      ((h (signal T)).const_mul _)) (h (signal t)) (hz.mono fun i hi => hi.along t T ht)
  · intro j hj t
    exact le_of_tendsto_of_tendsto ((h (signal 0)).add ((h (len (j+1))).const_mul _))
      (h (probe (j+1) t)) (hz.mono fun i hi => hi.near j hj t)
  · intro j hj t
    exact le_of_tendsto_of_tendsto (h (probe (j+1) t)) ((h (len (j+1))).const_mul _)
      (hz.mono fun i hi => hi.far j hj t)
  · intro t
    exact le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun j _ => h (probe (j+1) t))
      (h (signal t)) (hz.mono fun i hi => hi.nested t)
  · intro t
    exact le_of_tendsto_of_tendsto ((h (signal t)).add
      (tendsto_finsetSum _ fun j _ => h (loss j))) (ha.const_mul _)
      (hz.mono fun i hi => hi.grade t)

/-- Compactness at every individual time is enough. All coordinates,
including arbitrarily late probes, use the given ultrafilter. -/
theorem Valid.exists_limit {U : Ultrafilter ι} (hz : ∀ᶠ i in U.toFilter, Valid b C (z i)) :
    ∃ p : Profile, Tendsto z U.toFilter (𝓝 p) ∧ Valid b C p := by
  have hc : IsCompact (Set.univ.pi (box C)) :=
    isCompact_univ_pi fun k => by cases k <;> exact isCompact_Icc
  have h : ∀ᶠ i in U.toFilter, z i ∈ Set.univ.pi (box C) :=
    hz.mono fun i hi k _ => hi.bounded k
  obtain ⟨p, -, hp⟩ := hc.ultrafilter_le_nhds' (U.map z) h
  exact ⟨p, hp, limit hp hz⟩

/-- This identifies the whole measured length when the summands
already have limits in the common lattice. -/
theorem amount_eq {U : Filter ι} [U.NeBot] {p : Profile} {m : ℕ → ℝ}
    (hp : Tendsto z U (𝓝 p))
    (h : ∀ j < b, Tendsto (fun i => z i (len (j+1))) U (𝓝 (m j))) :
    amount b p = ∑ j ∈ Finset.range b, m j :=
  Finset.sum_congr rfl fun j hj => tendsto_nhds_unique (tendsto_pi_nhds.mp hp _)
    (h j (Finset.mem_range.mp hj))

end
end SectionConjecture.LogBound.FlagLimits
