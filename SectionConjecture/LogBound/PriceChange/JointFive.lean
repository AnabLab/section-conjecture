import SectionConjecture.LogBound.PriceChange.UniformPair
import SectionConjecture.LogBound.OperandLetters.Five

/-!
# Five signed readings with one ordinary reference alphabet

Trmark 299–301 and Proof-PrescribedRows §§5 and 8. Fix all
ordinary point digits before choosing a reference position.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds VolumeComparison
open LeafPlacement LeafTemplates LeafLinks

/-- The four ordinary reference positions. H uses an independent pair. -/
abbrev Ordinary := {t : Test // t ≠ .H}

/-- Thermal parameters at scale one for a prescribed pair of menus.
The rate and gate allowances refer to both jobs at once. -/
structure PairPlan {R : Type} (m m' : Menu) (u : R → List ℝ)
    (D E : ℕ) (β : ℝ) where
  T : ℝ
  C : ℝ
  q : ℕ
  ζ : ℝ
  K : ℝ
  hc : 0 < C
  hz : 0 < ζ
  fit : Fits (Sum.elim (pairSites 1 m m') u) T
  close : ζ + C / √(2 ^ q) ≤ β
  gates : gateAllowance m + gateAllowance m' ≤ K
  rate : ∀ k : ℝ, 0 < k → rateConstant k (k * T) (D + E) = C

namespace PairPlan

variable {R : Type} {m m' : Menu} {u : R → List ℝ} {D E : ℕ} {β : ℝ}

/-- Choose a common temperature and copy depth before the scale.
The width bound is the only hypothesis on the reference list. -/
theorem exists_plan [Finite R] (m m' : Menu) (u : R → List ℝ) (hu : ∀ l, ∀ x ∈ u l, 0 ≤ x)
    (l : R) (T₀ : ℝ) (D E : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ p : PairPlan m m' u D E β, T₀ ≤ p.T := by
  obtain ⟨T, ht, C, q, ζ, K, hc, hz, hf, hq, hK, h⟩ :=
    uniform_pair m m' u hu (.leaf l) T₀ D E hβ
  exact ⟨⟨T, C, q, ζ, K, hc, hz, hf, hq, hK, fun k hk => (h k hk).1⟩, ht⟩

variable (p : PairPlan m m' u D E β)

/-- Each test reads one leaf of the full reference alphabet. -/
def design (l : R) : OperandLetters.Design :=
  pairDesign p.fit (.leaf l) p.q p.hc p.K p.hz

theorem scaled {k : ℝ} (hk : 0 < k) (l : R) :
    pairDesign (scaled_pair_fits p.fit hk) (.leaf l) p.q p.hc p.K p.hz = p.design l :=
  scaled_pair_design p.fit hk (.leaf l) p.q p.hc p.K p.hz

variable {ma ma' : Menu} {r : Ordinary → List ℝ} {a : Unit → List ℝ}
    {Da Ea : ℕ} (o : PairPlan m m' r D E β) (h : PairPlan ma ma' a Da Ea β)

/-- Four readings with literally the same point expression and digit
choices. The H design may have different menus, widths and job bounds. -/
def five : OperandLetters.Five where
  common := o.design ⟨.F, by decide⟩
  second := .leaf (⟨.E, by decide⟩ : Ordinary)
  graph := .leaf (⟨.graph, by decide⟩ : Ordinary)
  last := .leaf (⟨.V, by decide⟩ : Ordinary)
  arc := h.design ()

theorem ordinary (l : Ordinary) :
    (five o h).reading l.val = o.design l := by
  rcases l with ⟨_ | _ | _ | _ | _, ne⟩
  · exact (ne rfl).elim
  all_goals rfl

theorem ordinary_scaled {k : ℝ} (hk : 0 < k) (l : Ordinary) :
    pairDesign (scaled_pair_fits o.fit hk) (.leaf l) o.q o.hc o.K o.hz =
      (five o h).reading l.val :=
  (o.scaled hk l).trans (ordinary o h l).symm

theorem arc_scaled {k : ℝ} (hk : 0 < k) :
    pairDesign (scaled_pair_fits h.fit hk) (.leaf ()) h.q h.hc h.K h.hz =
      (five o h).reading .H :=
  h.scaled hk ()

end PairPlan


end
end SectionConjecture.LogBound.PriceChange
