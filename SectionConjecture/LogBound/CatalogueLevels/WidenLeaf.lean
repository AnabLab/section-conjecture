import SectionConjecture.LogBound.CatalogueLevels.MeasuredLeaf
import SectionConjecture.LogBound.Volume.FixedMesh

/-!
# A single tolerance for measured displays

Theorem 19.1, §23.8 (trchoice.tex 351–367 and 425–442), `Proof-Schedule` §5.
The comparison on the marked lists can use the original tolerance throughout. Increasing
the tolerance keeps both lists of signed observations on the original mesh, hence the
same programs and geometric witnesses after specialization at the receiver.
-/

namespace SectionConjecture.LogBound

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning JointPlan

variable {l n m j : ℕ} {σ τ : ℝ} {a : Test}
  {w : Setup l} {s : ℕ → ℕ} {r : (w.T.retain s).experiment.Outcome} {c : Catalogue w}

namespace JointPlan

variable {I : Type} {A : I → Decay} {t : Thresholds A σ} {Rp Rc : ℝ}

/-- The same probes still pay for every block when the mesh allowance increases. -/
theorem Uses.widen {T : Signed.Trials n t} (h : Uses c s r m j a Rp Rc T) (hστ : σ ≤ τ) :
    Uses c s r m j a Rp Rc (⟨T.weight, T.positive, T.block⟩ : Signed.Trials n (t.widen hστ)) := by
  filter_upwards [h] with i hi ho q
  obtain ⟨z, hz, ha, hq, hp, hc, hw, he, hb⟩ := hi ho q
  exact ⟨z, hz, ha, hq, hp, hc, hw, he.trans (t.allowance_le_widen hστ), hb⟩

/-- Widen both orders on the original catalogue, before any choice of units. -/
def Pair.widen (e : Pair c s r m j a n σ) (hστ : σ ≤ τ) : Pair c s r m j a n τ where
  I := e.I
  tails := e.tails
  t := e.t.widen hστ
  Rp := e.Rp
  Rc := e.Rc
  forward := ⟨e.forward.weight, e.forward.positive, e.forward.block⟩
  reverse := ⟨e.reverse.weight, e.reverse.positive, e.reverse.block⟩
  first := e.first.widen hστ
  second := e.second.widen hστ

end JointPlan

namespace OperandTests

/-- A witness for either endpoint keeps the same repetition at a larger tolerance. -/
theorem Listed.mono {d : ℕ} {C : ComplexList d} {w : UnitAddTorus (Fin d)} {e : Fin n → ℝ}
    (h : Listed C w σ e) (hστ : σ ≤ τ) : Listed C w τ e :=
  h.imp_right fun ⟨j, hj, hu⟩ => ⟨j, hj.trans hστ, hu⟩

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

/-- The same two mean-square bounds at a larger tolerance. -/
theorem Points.Close.mono {P : Operands.{1} n} {u v : Points P}
    (h : u.Close v σ) (hσ : 0 ≤ σ) (hστ : σ ≤ τ) : u.Close v τ := by
  have hp := P.positive
  have hb : (n : ℝ) * (σ * P.R) ^ 2 ≤ n * (τ * P.R) ^ 2 := by gcongr
  exact ⟨h.1.trans hb, h.2.trans hb⟩

end OperandTests

namespace RecoveredTables

open OAI.NumberTheory.Transcendence PadicSchanuel.LocalWeights
open OperandTests Hubs UnitGrid Realization MeasuredFlags

variable {p h d i : ℕ} [Fact p.Prime] [HasFullValueGroup] {Γ : ℕ → Type}
  [∀ i, Fintype (Γ i)] {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t T : ℝ} {b' : ℕ}
  {ω : Population Γ} {G : ∀ i, Set (Γ i)} {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ}
  {β ε : ℝ} {C : ComplexList w.B.d} {L : Lists p h d r.cloud (r.ok m)}
  {u : ∀ i ν, Torus p (L.dim i ν)} {ν : Request h d} {g : Flags.Transport}
  {N : ℕ} {pairs : ∀ a, Pair c s r m j a N σ}

attribute [local instance] Programs.localSize Programs.complexSize

/-- Widening the thresholds preserves all measurements at the same receiver tuple.
Only the cost of the receiver endpoints and the two listed allowances need comparison. -/
theorem Measures.widen (hg : g.arc.n = N)
    (hm : Measures P k t T b' ω G x β ε i C L u ν g (hg.symm ▸ pairs))
    (hσ : 0 ≤ σ) (hστ : σ ≤ τ) :
    Measures P k t T b' ω G x β ε i C L u ν g (hg.symm ▸ fun a => (pairs a).widen hστ) := by
  subst hg
  obtain ⟨b₀, b₁, pr, z, y, y', hz, hy, ht, hr, hd, hs, hc⟩ := hm
  let pr' : ∀ a, Programs ((pairs a).widen hστ) L u ν := fun a => { pr a with }
  exact ⟨b₀, b₁, pr', z, y, y', fun a => (hz a).mono hσ hστ, hy,
    fun a => ⟨(ht a).1.mono hστ, (ht a).2.mono hστ⟩, hr, hd, hs, hc⟩

end RecoveredTables

namespace JointInputs

open Hubs UnitGrid Realization MeasuredFlags

variable {Bm : Model} {h d q N : ℕ} {v : RowLaws.Batch Bm h N q}
  {r : RowLaws.Reports v} {sel : ℕ → ℕ}
  {u : (v.stage.T.retain sel).experiment.Outcome} {kr : ℝ} {z : Regime}
  {p : ℕ} [Fact p.Prime] {i : ℕ} {place : Reverse.Place p}
  {Γ : ℕ → Type} [∀ i, Fintype (Γ i)]
  {P : ℕ → Flags.Presentation} {k : ℕ → ℕ} {t T : ℝ} {b' : ℕ} {ω : Population Γ}
  {G : ∀ i, Set (Γ i)} {x : ∀ i, Γ i → MeasuredFlags.Reference h d → ℝ} {β B ε : ℝ}

/-- A measured replica at a larger tolerance, with exactly the same book, receivers
and transports. The choice of the widened pairs still precedes the tuple. -/
def ReplicaLeaf.widen (e : ReplicaLeaf place r sel u m P k t T b' ω G x i σ β B ε z kr)
    (hστ : σ ≤ τ) : ReplicaLeaf place r sel u m P k t T b' ω G x i τ β B ε z kr where
  one_lt := e.one_lt
  T_pos := e.T_pos
  β_nonneg := e.β_nonneg
  β_lt := e.β_lt.trans_le hστ
  B_nonneg := e.B_nonneg
  ε_le := e.ε_le.trans (pow_le_pow_left₀ (sub_nonneg.mpr e.β_lt.le)
    (sub_le_sub_right hστ β) _)
  x_nonneg := e.x_nonneg
  mean_le := e.mean_le
  book := e.book
  receivers := e.receivers
  display j hj hs := by
    let _ := place.valuation
    obtain ⟨n, pairs, hp⟩ := e.display j hj hs
    refine ⟨n, fun ν a => (pairs ν a).widen hστ, fun v₀ hv ν => ?_⟩
    obtain ⟨g, hg, hm⟩ := hp v₀ hv ν
    exact ⟨g, hg, hm.widen hg (e.β_nonneg.trans e.β_lt.le) hστ⟩

end JointInputs

end
end SectionConjecture.LogBound
