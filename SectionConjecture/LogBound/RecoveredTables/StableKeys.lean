import SectionConjecture.LogBound.RecoveredTables.Keys

/-!
# A simultaneous choice of weights and window counts on a marked cloud

Theorem 19.1, §23.8, trchoice.tex 407–425 and Proof-PrescribedRows §§7–10.
The positions in the issued catalogue are specified before taking any limits.
Use one cell of the original ultrafilter for all requests and both orders.
No boundedness away from zero of continuous weights would ensure this step.
-/

namespace SectionConjecture.LogBound.RecoveredTables

noncomputable section

open Filter JointPlan Volume Sampling RowLaws

variable {Bm : Model} {h d N q : ℕ} {v : RowLaws.Batch Bm h N q} {r : Reports v}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome} {m j : ℕ} {σ : ℝ}

/-- The two directions at every strike use the prescribed keys on a successful cell.
The lengths and weights may still depend on the raw sample, but take only finitely
many values on the cell. Only the lengths must be common to the five tests. -/
structure Menu (r : Reports v) (sel : ℕ → ℕ) (u : (v.stage.T.retain sel).experiment.Outcome)
    (d m j : ℕ) (σ : ℝ) where
  I : Request h d → Test → Type
  tails : ∀ ν a, I ν a → Decay
  mesh : ∀ ν a, Thresholds (tails ν a) σ
  Rp : Request h d → Test → ℝ
  Rc : Request h d → Test → ℝ
  live : Set ℕ
  large : live ∈ u.cloud
  ok : ∀ l ∈ live, u.ok m l j
  length : ℕ → Request h d → ℕ
  price : ℕ → Request h d → Test → ℝ
  lengths : ∀ ν, (Set.range fun l : live => length l ν).Finite
  prices : ∀ ν a, (Set.range fun l : live => price l ν a).Finite
  pos : ∀ l ∈ live, ∀ ν a, 0 < price l ν a
  entry : ∀ l ∈ live, ∀ ν a, Bool → ∀ x : (mesh ν a).mesh.Q,
    Key r sel u m a (length l ν) (mesh ν a) (Rp ν a) (Rc ν a) (price l ν a) l x.val

namespace Menu

variable (M : Menu r sel u d m j σ)

/-- The lengths and prices fixed on the same cell for every comparison. -/
structure Cell where
  S : Set ℕ
  mem : S ∈ u.cloud
  live : S ⊆ M.live
  n : Request h d → ℕ
  W : Request h d → Test → ℝ
  length : ∀ l ∈ S, ∀ ν, M.length l ν = n ν
  weight : ∀ l ∈ S, ∀ ν a, M.price l ν a = W ν a

private theorem constant {α : Type} {V : Ultrafilter ℕ} {S : Set ℕ} (h : S ∈ V)
    (f : ℕ → α) (hf : (Set.range fun i : S => f i).Finite) :
    ∃ x, ∀ᶠ i in V, f i = x := by
  have he : ∀ᶠ i in V, ∃ x ∈ Set.range (fun j : S => f j), f i = x := by
    filter_upwards [h] with i hi
    exact ⟨f i, ⟨⟨i, hi⟩, rfl⟩, rfl⟩
  obtain ⟨x, -, hx⟩ := (Ultrafilter.eventually_exists_mem_iff hf).mp he
  exact ⟨x, hx⟩

/-- Take the finite intersection after stabilization. There is no dependence on the
choice of units, which will be made only after taking this cell. -/
theorem exists_cell : Nonempty M.Cell := by
  choose n hn using fun ν => constant M.large (fun l => M.length l ν) (M.lengths ν)
  choose W hW using fun ν a => constant M.large (fun l => M.price l ν a) (M.prices ν a)
  have hn' : ∀ᶠ l in u.cloud, ∀ ν, M.length l ν = n ν := eventually_all.mpr hn
  have hW' : ∀ᶠ l in u.cloud, ∀ ν a, M.price l ν a = W ν a :=
    eventually_all.mpr fun ν => eventually_all.mpr (hW ν)
  refine ⟨⟨M.live ∩ {_l | (∀ ν, M.length _l ν = n ν) ∧ ∀ ν a, M.price _l ν a = W ν a},
    ?_, Set.inter_subset_left, n, W, fun _ hl => hl.2.1, fun _ hl => hl.2.2⟩⟩
  exact inter_mem (show M.live ∈ u.cloud.toFilter from M.large) (hn'.and hW')

namespace Cell

variable {M} (e : M.Cell)

theorem positive (ν : Request h d) (a : Test) : 0 < e.W ν a := by
  obtain ⟨l, hl⟩ := Filter.nonempty_of_mem (show e.S ∈ u.cloud.toFilter from e.mem)
  rw [← e.weight l hl]
  exact M.pos l (e.live hl) ν a

/-- Only the proofs of the length and weight equalities change. In particular
the key is the actual issued position, even when two rows share their prices. -/
def key (ν : Request h d) (a : Test) (dir : Bool) (l : ℕ) (hl : l ∈ e.S)
    (_ : u.ok m l j) (x : (M.mesh ν a).mesh.Q) :
    Key r sel u m a (e.n ν) (M.mesh ν a) (M.Rp ν a) (M.Rc ν a) (e.W ν a) l x.val :=
  let b := M.entry l (e.live hl) ν a dir x
  { b with length := b.length.trans (e.length l hl ν), weight := b.weight.trans (e.weight l hl ν a) }

/-- The two ordered trials on the original charged book. -/
def pair (ν : Request h d) (a : Test) : Pair r.book sel u m j a (e.n ν) σ :=
  Key.pairOn (e.positive ν a) e.mem (e.key ν a true) (e.key ν a false)

/-- The signed observations in both orders at every strike of this test are
read at the designated keys, on the full common cell. -/
theorem blocks {l : ℕ} (hl : l ∈ e.S) (ν : Request h d) (a : Test)
    (x : (M.mesh ν a).mesh.Q) :
    (e.pair ν a).forward.block x l =
      (e.key ν a true l hl (M.ok l (e.live hl)) x).read (j := j) ∧
    (e.pair ν a).reverse.block x l =
      (e.key ν a false l hl (M.ok l (e.live hl)) x).read (j := j) :=
  ⟨Key.trialsOn_block (e.positive ν a) (e.key ν a true) hl (M.ok l (e.live hl)) x,
   Key.trialsOn_block (e.positive ν a) (e.key ν a false) hl (M.ok l (e.live hl)) x⟩

end Cell
end Menu
end
end SectionConjecture.LogBound.RecoveredTables
