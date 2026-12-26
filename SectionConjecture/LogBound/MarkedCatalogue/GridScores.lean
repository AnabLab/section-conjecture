import SectionConjecture.LogBound.PriceRows.Align
import SectionConjecture.LogBound.MarkedCatalogue.Prescribed
import SectionConjecture.LogBound.PriceRows.RetainedWeights

/-!
# Exact scores of the marked columns at the retained weights

Equations (22.1)–(22.3) and §23.8. Round the unstruck shifts and
fill bounds once. On the common strike mesh every mark has exact
receiver scores at each retained square cloud index. The same argument
covers both common signs, the internal rows and the positive H row.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds
open Schanuel.Presentation Schanuel.Pairing Pivot
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection RowLaws PriceRows

namespace FullRows.RowData

variable {J K : Type} [Fintype J] [Field K] [NumberField K] {p : ℕ} {w q : ℝ}

/-- The unstruck condition on the two expressions and their fills. -/
structure OnGrid (r : RowData J K) (p : ℕ) (w : ℝ) : Prop where
  left : ∀ l, ((Branch.compile r.u).label l).2 ∈ scoreGrid p w
  right : ∀ l, ((Branch.compile r.v).label l).2 ∈ scoreGrid p w
  first : r.C₁ ∈ scoreGrid p w
  second : r.C₂ ∈ scoreGrid p w

omit [Fintype J] in
/-- Apply the raw shift also to the second fill. -/
theorem OnGrid.score {r : RowData J K} (h : r.OnGrid p w) (hq : q ∈ scoreGrid p w)
    (sign : Bool) (c : Cols r.u r.v ⊕ Fills) :
    (r.mark sign q).test.score c ∈ scoreGrid p w :=
  canonicalScore_mem (scoreGrid p w) h.left h.right hq h.first h.second c

/-- Make the shifts and the two fill bounds exact before taking a strike
or a sign. The gates, sites, ports and layout are unchanged. -/
def rounded (r : RowData J K) (p : ℕ) (δ : ℝ) : RowData J K :=
  { r with
    u := alignTerm p δ r.u
    v := alignTerm p δ r.v
    C₁ := align p δ r.C₁
    C₂ := align p δ r.C₂ }

omit [Fintype J] [NumberField K] in
theorem rounded_onGrid (r : RowData J K) (p : ℕ) (δ : ℝ)
    (hw : 0 < w) (hi : ∃ n : ℕ, w = n) : (r.rounded p δ).OnGrid p w :=
  ⟨alignTerm_mem p δ hw hi r.u, alignTerm_mem p δ hw hi r.v,
    align_mem p δ r.C₁ hw hi, align_mem p δ r.C₂ hw hi⟩

omit [Fintype J] [NumberField K] in
theorem rounded_sealed (r : RowData J K) (p : ℕ) (δ : ℝ) {o : Atom r.I r.J}
    (hu : r.u.Sealed o r.C₁) (hv : r.v.Sealed o r.C₂) :
    let r' := r.rounded p δ
    r'.u.Sealed o r'.C₁ ∧ r'.v.Sealed o r'.C₂ :=
  ⟨alignTerm_sealed p δ hu, alignTerm_sealed p δ hv⟩

end FullRows.RowData

namespace SignedSamples.MarkedRows

attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {p b j h o : ℕ} [Fact p.Prime] [HasFullValueGroup]
  {pool : Fountain p} {k q : ℝ} {hk : 2 ≤ k}

/-- Both signs of every column are scored exactly at the chosen level.
No angle or unit has yet been selected. -/
theorem scored {c : Parameters} {l : c.Λ}
    (v : MarkedRows hk b j h ((units hk b j).R * q) o) (sign : Bool)
    (hb : IsSquare (b + 1)) (hq : (units hk b j).R * q ∈ scoreGrid p (c.weight l))
    (hg : ∀ i, (v.rows i).OnGrid p (c.weight l)) (i : Fin h) :
    ((v.suite sign).T i).Scored (.frost .full) (c.charge b l) 0
      (pool.deluge.ι ∘ frostScalars p ((v.suite sign).T i).score (c.charge b l)) :=
  scored_frost_square p (a := v.suite sign) (pool := pool) hb i
    (fun x => (hg i).score hq sign x)

/-- At a retained exponent, use the actual raw mesh and temperature.
The grid for the unstruck parameters can depend on this exponent. -/
theorem scored_on_mesh {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop}
    (u : Scales.Rounded K α P) {J : Type} [Fintype J] (a : J → ℚ)
    {i : ℕ} (hi : 1 ≤ u.k i) (m n : ℕ) {l : J} (ha : 0 ≤ a l) (hd : (a l).den ≤ u.depth i)
    {hk : 2 ≤ (u.k i : ℝ)} {M ε : ℝ} (s : StrikeMesh p M ε (signal (u.k i) j))
    (hq : q ∈ s.mesh.Q) (v : MarkedRows hk b j h (signal (u.k i) j * q) o)
    (hg : ∀ x, (v.rows x).OnGrid p ((u.k i : ℝ) ^ (a l : ℝ)))
    (hb : IsSquare (b + 1)) (sign : Bool) (x : Fin h) :
    let c := u.levels a i hi m n
    ((v.suite sign).T x).Scored (.frost .full) (c.charge b l) 0
      (pool.deluge.ι ∘ frostScalars p ((v.suite sign).T x).score (c.charge b l)) :=
  v.scored (c := u.levels a i hi m n) (l := l) (pool := pool) (q := q) sign hb
    (u.levels_strike s hq ha hd) hg x

end SignedSamples.MarkedRows

end
end SectionConjecture.LogBound
