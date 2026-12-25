import SectionConjecture.LogBound.RowLaws.Reports

/-!
# Raw pairs from keys of the reports

Lemma 17.1 (`lem:table`), §23.8 and Appendix A; blueprint `Proof-PrescribedRows.md` §§7, 9.
Keys of the reports with the prescribed test, strike, scales, weight and length give a raw pair
of signed trials on the book (`Key.pair`, a `JointPlan.Pair`) whose blocks are the readings at the
keys. These are the raw pairs of the leaf `JointInputs.ReplicaLeaf`.
-/

namespace SectionConjecture.LogBound.RecoveredTables

noncomputable section
open Filter JointPlan Volume Sampling RowLaws

variable {Bm : Model} {h N q : ℕ} {v : RowLaws.Batch Bm h N q} {r : Reports v}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome} {m j : ℕ} {a : Test} {n : ℕ}
  {σ : ℝ} {I : Type} {tails : I → Decay} {τ : Thresholds tails σ}

/-- A key of the reports at the cloud position `l`: an index of the list at the thinned raw
index whose report has the prescribed test, strike, scales, weight and length, and an allowance
at most that of the thresholds. -/
structure Key (r : Reports v) (sel : ℕ → ℕ) (u : (v.stage.T.retain sel).experiment.Outcome)
    (m : ℕ) (a : Test) (n : ℕ) (τ : Thresholds tails σ) (Rp Rc W : ℝ) (l : ℕ) (x : ℝ) where
  key : r.I m (sel (u.index l))
  length : r.length m _ key = n
  test : (r.report m _ key).a = a
  strike : (r.report m _ key).strike = x
  scaleP : (r.report m _ key).Rp = Rp
  scaleC : (r.report m _ key).Rc = Rc
  weight : (r.report m _ key).weight = W
  allowance : (r.report m _ key).allowance ≤ τ.allowance

/-- The block read by a key at the sample. -/
def Key.read {Rp Rc W : ℝ} {l : ℕ} {x : ℝ} (k : Key r sel u m a n τ Rp Rc W l x) :
    Signed.Block n :=
  k.length ▸ (r.report m _ k.key).read (sample v.stage.setup sel u l j)

/-- The trials read by keys on the successful tail. -/
def Key.trials {Rp Rc W : ℝ} (hW : 0 < W)
    (k : ∀ l, u.ok m l j → ∀ x : τ.mesh.Q, Key r sel u m a n τ Rp Rc W l x.val) :
    Signed.Trials n τ where
  weight _ := W
  positive _ := hW
  block x l := by
    classical
    exact if ho : u.ok m l j then (k l ho x).read (j := j) else ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, 0, 0⟩

/-- The trials read by keys are registered on the book of the reports. -/
theorem Key.uses {Rp Rc W : ℝ} (hW : 0 < W)
    (k : ∀ l, u.ok m l j → ∀ x : τ.mesh.Q, Key r sel u m a n τ Rp Rc W l x.val) :
    Uses r.book sel u m j a Rp Rc (Key.trials hW k) := by
  refine Filter.Eventually.of_forall fun l ho x => ?_
  have hb : (Key.trials hW k).block x l = (k l ho x).read (j := j) := by
    exact dite_eq_left ho
  rw [hb]
  generalize k l ho x = K
  obtain ⟨key, hl, ht, hs, hp, hc, hw, ha⟩ := K
  subst hl
  exact ⟨(r.report m _ key).probe, ⟨key, rfl⟩, ht, hs, hp, hc, hw, ha, rfl⟩

/-- **A raw pair from keys** (blueprint `Proof-PrescribedRows.md` §§7, 9): keys of the reports in
both orders, at every mesh point of the thresholds and at one weight, give a raw pair of signed
trials on the book. A key of the issued level is a key of the retained level once the `Issued`
equality (`TorusLevels.ListData.Issued`) is eliminated. -/
def Key.pair {Rp Rc W : ℝ} (hW : 0 < W)
    (kf kr : ∀ l, u.ok m l j → ∀ x : τ.mesh.Q, Key r sel u m a n τ Rp Rc W l x.val) :
    Pair r.book sel u m j a n σ where
  I := I
  tails := tails
  t := τ
  Rp := Rp
  Rc := Rc
  forward := Key.trials hW kf
  reverse := Key.trials hW kr
  first := Key.uses hW kf
  second := Key.uses hW kr

/-- The trials read by keys on a set `S` of cloud positions: the key reading at the successful
positions of `S`, and the zero block elsewhere. -/
def Key.trialsOn {Rp Rc W : ℝ} (hW : 0 < W) (S : Set ℕ)
    (k : ∀ l ∈ S, u.ok m l j → ∀ x : τ.mesh.Q, Key r sel u m a n τ Rp Rc W l x.val) :
    Signed.Trials n τ where
  weight _ := W
  positive _ := hW
  block x l := by
    classical
    exact if hs : l ∈ S ∧ u.ok m l j then (k l hs.1 hs.2 x).read (j := j)
      else ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, 0, 0⟩

theorem Key.trialsOn_block {Rp Rc W : ℝ} (hW : 0 < W) {S : Set ℕ}
    (k : ∀ l ∈ S, u.ok m l j → ∀ x : τ.mesh.Q, Key r sel u m a n τ Rp Rc W l x.val)
    {l : ℕ} (hl : l ∈ S) (ho : u.ok m l j) (x : τ.mesh.Q) :
    (Key.trialsOn hW S k).block x l = (k l hl ho x).read (j := j) :=
  dite_eq_left ⟨hl, ho⟩

/-- The trials read by keys on a set of the cloud are registered on the book of the reports. -/
theorem Key.usesOn {Rp Rc W : ℝ} (hW : 0 < W) {S : Set ℕ} (hS : S ∈ u.cloud)
    (k : ∀ l ∈ S, u.ok m l j → ∀ x : τ.mesh.Q, Key r sel u m a n τ Rp Rc W l x.val) :
    Uses r.book sel u m j a Rp Rc (Key.trialsOn hW S k) := by
  filter_upwards [hS] with l hl ho x
  rw [Key.trialsOn_block hW k hl ho x]
  generalize k l hl ho x = K
  obtain ⟨key, hl, ht, hs, hp, hc, hw, ha⟩ := K
  subst hl
  exact ⟨(r.report m _ key).probe, ⟨key, rfl⟩, ht, hs, hp, hc, hw, ha, rfl⟩

/-- **A raw pair from keys on a set of the cloud** (blueprint `Proof-PrescribedRows.md` §7): keys
in both orders at the successful positions of a set of the cloud ultrafilter, at every mesh point
and at one weight and length. On the cell of the ultrafilter where the lengths and weights take
one value these are the lookups of §7; if success fails on a set of the cloud, take that set. -/
def Key.pairOn {Rp Rc W : ℝ} (hW : 0 < W) {S : Set ℕ} (hS : S ∈ u.cloud)
    (kf kr : ∀ l ∈ S, u.ok m l j → ∀ x : τ.mesh.Q, Key r sel u m a n τ Rp Rc W l x.val) :
    Pair r.book sel u m j a n σ where
  I := I
  tails := tails
  t := τ
  Rp := Rp
  Rc := Rc
  forward := Key.trialsOn hW S kf
  reverse := Key.trialsOn hW S kr
  first := Key.usesOn hW hS kf
  second := Key.usesOn hW hS kr

end
end SectionConjecture.LogBound.RecoveredTables
