import SectionConjecture.LogBound.Planning.Protocol
import SectionConjecture.LogBound.Planning.Charges
import SectionConjecture.LogBound.Construction.Specialize

/-!
# Both ordered tests at the same retained sample

Lemma 22.2 (`lem:pivot`) and §§23.7–23.8. Every threshold
uses the prices on the unselected arithmetic experiment.
The replica m and the orbit position j are separate indices.
No unit choice is made in this step.
-/

namespace SectionConjecture.LogBound.Planning

noncomputable section

open Filter Flags Volume Sampling Construction

variable {l m i j n : ℕ} {I : Type} {tails : I → Decay} {σ Rp Rc : ℝ}
  {t : Thresholds tails σ} {a : Test}
  (w : Setup l) (s : ℕ → ℕ) (r : (w.T.retain s).experiment.Outcome)

/-- Read all prices at one position of the private orbit with
the sample on the corresponding original cloud. -/
def observed (m i j : ℕ) (a : Fin l) : ℝ :=
  ((w.tests m (s (r.index i))).price a).cost
    ((w.T.retain s).pair r i, (w.T.retain s).action.angle r.phase +
      j • (w.T.retain s).action.v)

/-- Successful arithmetic conditions on the thinned experiment
still pay for all of the original rows. -/
theorem observed_lt (h : r.ok m i j) : ∀ a, observed w s r m i j a < 1 :=
  Tests.passes (w.tests m) r h

/-- Register each summand of a directed comparison with one of
the observed entries. Several thresholds may use the same entry. -/
def Registered (m j : ℕ) (a : Test) (Rp Rc : ℝ) (T : Signed.Trials n t) : Prop :=
  ∀ᶠ i in r.cloud, r.ok m i j → ∀ q,
    Entries (T.block q i) Rp Rc a (Charged (observed w s r m i j) (T.weight q) t.allowance)

variable {w s r}

/-- The pointwise estimates are simultaneous on the actual
rotation. No independence of the directed tests is required. -/
theorem Registered.paid {T : Signed.Trials n t}
    (h : Registered w s r m j a Rp Rc T) :
    ∀ᶠ i in r.cloud, r.ok m i j → ∀ q, T.cost a Rp Rc q i ≤ 1 := by
  filter_upwards [h] with i hi ho q
  exact (div_le_one t.allowance_pos).2
    ((hi ho q).le t.allowance_pos (observed_lt w s r ho))

/-- The fixed mesh and its two registered programs. The operands
and the unit tuples are still unspecified. -/
structure Orders {l : ℕ} (w : Setup l) (s : ℕ → ℕ)
    (r : (w.T.retain s).experiment.Outcome) (m j : ℕ) (a : Test) (n : ℕ) (σ : ℝ) where
  I : Type
  tails : I → Decay
  t : Thresholds tails σ
  Rp : ℝ
  Rc : ℝ
  forward : Signed.Trials n t
  reverse : Signed.Trials n t
  first : Registered w s r m j a Rp Rc forward
  second : Registered w s r m j a Rp Rc reverse

/-- Recover both inequalities of the ledger from the one
arithmetic event, including all thresholds of the same mesh. -/
def Orders.ledger (z : Orders w s r m j a n σ) :
    Ledger r.cloud (r.ok m) j a n σ where
  I := z.I
  tails := z.tails
  t := z.t
  r := z.Rp
  s := z.Rc
  forward := z.forward
  reverse := z.reverse
  paid := (z.first.paid.and z.second.paid).mono fun _ h ho q => ⟨h.1 ho q, h.2 ho q⟩

end
end SectionConjecture.LogBound.Planning
