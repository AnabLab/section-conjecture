import SectionConjecture.LogBound.ValuedWindow.Joint

/-!
# From values along an ultrafilter to the predicates of `ValuedWindow.Rows`

Equations (22.1)–(22.3), §23.7 and Corollary 23.5 (`cor:orduse`). The fields of
`ValuedWindow.Rows` are read along the leaf's cloud ultrafilter, while the programs and the
tables are evaluated along their own index maps. Three bookkeeping steps connect the two:

* `ValuedWindow.Samples.ofEval`: the evaluations of the readings along maps `g i` into their
  clouds are `Samples`, for the fields `actual` and `receiver`;
* `Hubs.Lists.ofRows` and `Signed.Matched.of_mem`: families of rows on common covers form the
  lists of a replica, and a member of the family with the right two hub limits gives
  `Signed.Matched`, for the fields `ordinary` and `negative`;
* `ValuedWindow.Limited.of_tendsto_comp`: an eventual bound along the program's filter passes to
  the cloud ultrafilter, for the fields `finite` and `infinite`.
-/

open Filter Topology

namespace SectionConjecture.LogBound.ValuedWindow

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing
open PadicSchanuel.LocalWeights
open Volume

variable [HasFullValueGroup] [ValuedLatticeLaws] {α : Type} {u v : Term α} {n : ℕ} {p t : ℝ}
  {U : Ultrafilter ℕ}

/-- **Evaluations along a map into each cloud are samples.** Reading both prices of every
reading at `g i j`, where `g i` tends to the cloud of the `i`-th reading, gives actual terms
that match the readings. -/
theorem Samples.ofEval (a : Fin n → Reading u v p) (g : ∀ i, ℕ → (a i).ι)
    (hg : ∀ i, Tendsto (g i) U (a i).W.U) :
    Samples U a t (fun j => ⟨fun i => (a i).plus t (g i j), fun i => (a i).minus t (g i j)⟩) :=
  fun i => ⟨g i, hg i, .of_forall fun _ => ⟨rfl, rfl⟩⟩

omit [HasFullValueGroup] [ValuedLatticeLaws] in
/-- **Boundedness passes along a map of filters.** If `F` is eventually bounded on `l` and
`g` tends to `l` along `U`, then every `f` that eventually equals `F ∘ g` is limited. -/
theorem Limited.of_tendsto_comp {ι : Type*} {l : Filter ι} {F : ι → ℝ} {g : ℕ → ι}
    {f : ℕ → ℝ} (hg : Tendsto g U l) (hF : ∃ c, ∀ᶠ κ in l, |F κ| ≤ c)
    (hf : ∀ᶠ i in U, f i = F (g i)) : Limited U f := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, (hg.eventually hc).and hf |>.mono fun i h => h.2 ▸ h.1⟩

end

end SectionConjecture.LogBound.ValuedWindow

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open UnitGrid

variable {p h d : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}

/-- **Lists from families of rows.** On a cloud ultrafilter that refines `atTop` (such as the
cloud of a retained outcome, `Outcome.free`), any families of rows on common covers of positive
dimension form the lists of a replica (§23.7), with tolerances `1 / (i + 1)`. -/
def Lists.ofRows (hU : (U : Filter ℕ) ≤ atTop) (dim : ℕ → Request h d → ℕ)
    (pos : ∀ i ν, 0 < dim i ν) (family : ∀ j i ν, ok i j → Family p (dim i ν)) :
    Lists p h d U ok where
  dim := dim
  pos := pos
  tol i := 1 / ((i : ℝ) + 1)
  positive i := by positivity
  small := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  family := family

/-- The families of `Lists.ofRows` are the given ones. -/
@[simp] theorem Lists.ofRows_family (hU : (U : Filter ℕ) ≤ atTop) (dim : ℕ → Request h d → ℕ)
    (pos : ∀ i ν, 0 < dim i ν) (family : ∀ j i ν, ok i j → Family p (dim i ν)) :
    (Lists.ofRows hU dim pos family).family = family := rfl

end

end SectionConjecture.LogBound.Hubs

namespace SectionConjecture.LogBound.Signed

noncomputable section

open Hubs UnitGrid

variable {p h d j : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Lists p h d U ok} {u : ∀ i ν, Torus p (L.dim i ν)} {ν : Request h d}

/-- **A matched row from a member of the list.** Suppose that eventually, at every successful
index, some row of the family has hub limit of suprema `b i` and hub limit `c i` at the lower
level of the tuple. If `best` and `actual` eventually equal `b` and `c`, the row is matched. -/
theorem Matched.of_mem {best actual b c : ℕ → ℝ}
    (h : ∀ᶠ i in U, ∀ hj : ok i j, ∃ a : Fin (L.family j i ν hj).n,
      b i = ((L.family j i ν hj).row a).bestLimit ∧
      c i = ((L.family j i ν hj).row a).limit (((L.family j i ν hj).root a).lower (u i ν)))
    (hb : ∀ᶠ i in U, best i = b i) (hc : ∀ᶠ i in U, actual i = c i) :
    Matched L j u ν best actual := by
  filter_upwards [h, hb, hc] with i hi hbi hci hj
  obtain ⟨a, ha, ha'⟩ := hi hj
  exact ⟨a, hbi.trans ha, hci.trans ha'⟩

end

end SectionConjecture.LogBound.Signed
