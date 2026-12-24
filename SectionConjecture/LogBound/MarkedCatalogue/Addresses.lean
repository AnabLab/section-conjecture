import SectionConjecture.LogBound.OperandTests.Register

/-!
# Recover concrete addresses for a registered mesh

Lemmas 22.4 and 23.2, §23.8. The positions are chosen at the retained sample.
-/

namespace SectionConjecture.LogBound.MarkedCatalogue

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning JointPlan RowLaws OperandTests
open scoped Classical

variable {B : Model} {h d q N n b m j : ℕ} {v : RowLaws.Batch B h N q}
  {r : Reports v} {sel : ℕ → ℕ} {a : Test}
  {u : (v.stage.T.retain sel).experiment.Outcome}
  {I : Type} {A : I → Decay} {σ Rp Rc W : ℝ} {t : Thresholds A σ}

/-- An actual position for any entry of the book, including
the equality of arities needed for the original array. -/
theorem position {z : Probe v.stage.setup m b n} (hz : ⟨n, z⟩ ∈ r.book.entries m b) :
    ∃ x : Position r m b n, probe x = z := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨h, he⟩ := Sigma.mk.inj hi
  subst n
  exact ⟨⟨i, rfl⟩, eq_of_heq he⟩

/-- Registration of a finite mesh with a fixed restoring factor
gives actual addresses on a common tail. The addresses do not
depend on any choice of the future p-adic tuple. -/
theorem addresses {T : Signed.Trials n t} (hw : ∀ q, T.weight q = W)
    (h : Uses r.book sel u m j a Rp Rc T) :
    ∃ f : Lookup r sel u m j a n Rp Rc W t, ∀ᶠ i in u.cloud,
      u.ok m i j → ∀ q, f.block q i = T.block q i := by
  let active := fun i => ∀ q : t.mesh.Q, ∃ k : Position r m (sel (u.index i)) n,
    let z := probe k
    z.a = a ∧ z.q = q.val ∧ z.Rp = Rp ∧ z.Rc = Rc ∧ z.weight = W ∧
    z.allowance ≤ t.allowance ∧ z.read (sample v.stage.setup sel u i j) = T.block q i
  have cover : ∀ᶠ i in u.cloud, u.ok m i j → active i := by
    filter_upwards [h] with i hi ho q
    obtain ⟨z, hz, ha, hq, hp, hc, h₀, h₁, he⟩ := hi ho q
    obtain ⟨k, rfl⟩ := position hz
    exact ⟨k, ha, hq, hp, hc, h₀.trans (hw q), h₁, he⟩
  let f : Lookup r sel u m j a n Rp Rc W t :=
    { active := active
      covered := cover
      key := fun i hi q => (hi q).choose
      same := by
        intro i hi q
        obtain ⟨ha, hq, hp, hc, h₀, h₁, _⟩ := (hi q).choose_spec
        exact ⟨ha, hq, hp, hc, h₀, h₁⟩ }
  refine ⟨f, ?_⟩
  filter_upwards [cover] with i hi ho q
  have hact : f.active i := hi ho
  rw [Lookup.block, dite_eq_left hact]
  exact ((hi ho q).choose_spec).2.2.2.2.2.2

end
end SectionConjecture.LogBound.MarkedCatalogue
