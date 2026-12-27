import SectionConjecture.LogBound.ArchProducts.Template
import SectionConjecture.LogBound.PassiveWindows.Costs

/-!
# The full-array costs at infinity from gated templates

Lemma 22.1 (`lem:compile5`, trmean.tex 37–109) at infinity, piece P6 of its assembly. By W1 of the
Addendum (Addendum-Sections-covers-and-abelian-logarithms.tex, §`ss:L221`, lines 1198 and 1213) each
full operand is a geodesic expression `E e` whose leaves are gated templates, and by W3–W4 (lines
1200–1201 and 1217; trmean.tex 67–77) the tree of the compiled pair on its gated leaves is within
the placement error of the same expression.

* `ArchProducts.template_pair`: on the padded register `X ◇ ampR X n`, with the product `both`
  and letter gates acting as the template gates, the tree of either order of the pair is within
  `√(X.rate / 2 * ((2t-a)² + t²) / 2ⁿ)` of `E e` at the padded template.
* `PassiveWindows.full_costs_of_template`: if the tree on the leaves is within `ε` of `E e` at
  points `x₀`, one for each leaf, and the operands are within `η₁ R` of `E e` at `x₀` in root
  mean square (trchoice.tex 430–434), then the two sums of `PassiveWindows.full_costs` hold for
  every `β ≥ ζ + η₁ + ε / R`.

The second statement does not mention the template, because the register `(a j).X` of the terms
is a field. A realization that takes `X := Xt ◇ ampR Xt n`, `G j := both …` and
`A := GatedTrees.archCode …` gets its hypothesis `hT` from the first statement.
-/

namespace SectionConjecture.LogBound.ArchProducts

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice Schanuel.Window
open PlacementMean
open ScanReading (Product)

variable {ι γ : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    [Presentation.Sound] [HasCellAction] [HasInterchange]
    (T : GHZ.System W) (hx : X.Warm) {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- **The template bound for a pair, in either order** (P6 of the assembly of `lem:compile5`;
Addendum W3–W4, lines 1200–1201 and 1217; trmean.tex 67–77). Suppose the trees of the pair are
the placement products of the geodesic expressions `E e`, and the letter gates act as the
template gates of the leaf gates `U`. Then on the gated leaves of `both`, either tree is within
`√(X.rate / 2 * ((2t-a)² + t²) / 2ⁿ)` of `E e` at the padded template, with each leaf gate
extended by the identity on the padding. For the other order apply this to `B.flip` and
`E ∘ not`. -/
theorem template_pair {C K ζ : ℝ} {hC : 0 < C} {n : ℕ}
    (B : GatedTrees.Pair (γ × Label n) hC K ζ) (c : ∀ i, GHZ.Config (X i)) {a t : ℝ}
    (h : a ≤ t) (E : Bool → SignalTerms.Tree γ) (hB : ∀ e, B.tree e = product (E e) (program n))
    (U : γ → (beltP P m ◇ X ⇝ beltP P m ◇ X))
    (V : γ × Label n → (beltP P m ◇ (X ◇ ampR X n) ⇝ beltP P m ◇ (X ◇ ampR X n)))
    (hV : ∀ ci y, (V ci).enter y = (templateGate U (GHZ.shear X c) n ci).enter y) (e : Bool) :
    dist ((B.tree e).value fun ci =>
        (V ci).enter ((Product.origin W (beltP P m)).prod (both T hx a (2*t-a) n)).x)
      ((E e).value fun l => (invG assocG ⨟ (U l ⨷ idG) ⨟ assocG).enter
        (cellO W (beltP P m) ⊠ (T.ghz X a t ⊠ amp (cellO W X) n))) ≤
      √(X.rate / 2 * ((2*t-a) ^ 2 + t ^ 2) / 2 ^ n) := by
  rw [hB e]
  refine (template_tree T hx c h n (E e) U V hV).trans_eq' ?_
  congr 1
  symm
  refine PlacementMean.carry (E e) ((isometry_run assocG).comp
    (isometry_pack_right (amp (cellO W X) n))) _ _ fun l => ?_
  simp only [Function.comp_apply, ScanReading.enter_eq]
  rw [run_seq, run_seq, run_inv_assoc, run_par, run_id]

end
end SectionConjecture.LogBound.ArchProducts

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

open Schanuel.Pairing WindowErrors FinitePanels ArchDecay
open scoped Classical

variable {α : Type} {P d n : ℕ} {r : Regime} {k : ℝ}

attribute [local instance] Arch.nonzero

variable {q : ProductDisks.Grouped r k d} [NeZero q.P] {p : ∀ j, Factors (q.v j)}

/-- **The full-array costs at infinity from gated templates** (P6 of the assembly of
`lem:compile5`, trmean.tex 37–109; Addendum W1, lines 1198 and 1213; the accounting of §23,
trchoice.tex 425–438). Take the codes of `full_costs`. Let `E` be one geodesic expression for
both orders, with leaf gates `U j` and one point `x₀ j l` for each leaf `l` on each chart.
Suppose the tree of the pair on the gated leaves is within `ε` of `E e` (`hT`), and the operands
are within `η₁ R` of `E e` in root mean square (W1, `hx` and `hy`). Then the outputs are within
`β R` of the operands in root mean square for every `β ≥ ζ + η₁ + ε / R`.

The points depend on the leaf because the leaves of `E` can be templates of different widths
(W1). One common point, as after W3–W4, is the case of a constant `x₀ j`. -/
theorem full_costs_of_template {C K ζ R η₁ ε β : ℝ} {hC : 0 < C}
    (B : GatedTrees.Pair α hC K ζ) (hR : 0 < R)
    (a : ∀ j, Terms (B.term R false) (B.term R true) (p j))
    (G : ∀ j, ScanReading.Product (q.v j).F.W (a j).X)
    (hG : ∀ j, Rate (G j) (R * C))
    (V : ∀ j, α → (beltP q.P (q.v j).w.m ◇ (a j).X) ⇝ (beltP q.P (q.v j).w.m ◇ (a j).X))
    (ho : ∀ j, V j B.o = idG) (hv : ∀ j i, Within (V j i) (R * K))
    (hA : ∀ j, (a j).A = GatedTrees.archCode (G := G j) B hR (V j) (ho j))
    {γ : Type} (E : Bool → SignalTerms.Tree γ)
    (U : ∀ j, γ → (beltP q.P (q.v j).w.m ◇ (a j).X) ⇝ (beltP q.P (q.v j).w.m ◇ (a j).X))
    (x₀ : ∀ j, γ → Cell (q.v j).F.W (beltP q.P (q.v j).w.m ◇ (a j).X))
    (hT : ∀ j e, dist ((B.tree e).value fun i =>
        (V j i).enter ((ScanReading.Product.origin _ (beltP q.P (q.v j).w.m)).prod (G j)).x)
      ((E e).value fun l => (U j l).enter (x₀ j l)) ≤ ε)
    (hη₁ : 0 ≤ η₁)
    (hx : ∑ j, dist (a j).moving ((E false).value fun l => (U j l).enter (x₀ j l)) ^ 2 ≤
      q.m * (η₁ * R) ^ 2)
    (hy : ∑ j, dist (a j).target ((E true).value fun l => (U j l).enter (x₀ j l)) ^ 2 ≤
      q.m * (η₁ * R) ^ 2)
    (hβ : ζ + (η₁ + ε / R) ≤ β) :
    (∑ j, dist ((a j).program.output (B.term R false)) (a j).moving ^ 2 ≤
        q.m * (β * R) ^ 2) ∧
      ∑ j, dist ((a j).program.output (B.term R true)) (a j).target ^ 2 ≤
        q.m * (β * R) ^ 2 := by
  have hl (j) : (a j).leaves = fun i =>
      (V j i).enter ((ScanReading.Product.origin _ (beltP q.P (q.v j).w.m)).prod (G j)).x := by
    unfold Terms.leaves
    rw [hA]
    rfl
  rcases isEmpty_or_nonempty (Fin q.m) with hm | ⟨⟨j₀⟩⟩
  · constructor <;> simp [Finset.univ_eq_empty] <;> positivity
  have hε : 0 ≤ ε := dist_nonneg.trans (hT j₀ false)
  have key (e : Bool) (w : ∀ j, Cell (q.v j).F.W (beltP q.P (q.v j).w.m ◇ (a j).X))
      (hw : ∑ j, dist (w j) ((E e).value fun l => (U j l).enter (x₀ j l)) ^ 2 ≤
        q.m * (η₁ * R) ^ 2) :
      ∑ j, dist ((B.tree e).value (a j).leaves) (w j) ^ 2 ≤ q.m * ((η₁ + ε / R) * R) ^ 2 := by
    have hT' : ∑ j, dist ((B.tree e).value (a j).leaves)
        ((E e).value fun l => (U j l).enter (x₀ j l)) ^ 2 ≤ q.m * ε ^ 2 := by
      calc _ ≤ ∑ _j : Fin q.m, ε ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [hl j]
            exact pow_le_pow_left₀ dist_nonneg (hT j e) 2
        _ = q.m * ε ^ 2 := by simp
    have hxyz (j) : dist ((B.tree e).value (a j).leaves) (w j) ≤
        dist ((B.tree e).value (a j).leaves) ((E e).value fun l => (U j l).enter (x₀ j l)) +
          dist (w j) ((E e).value fun l => (U j l).enter (x₀ j l)) :=
      dist_triangle_right _ _ _
    rw [add_mul, div_mul_cancel₀ ε hR.ne', add_comm (η₁ * R) ε]
    exact sum_sq_le_add hε (mul_nonneg hη₁ hR.le) (fun _ => dist_nonneg) hxyz hT' hw
  exact full_costs B hR a G hG V ho hv hA (add_nonneg hη₁ (div_nonneg hε hR.le)) hβ
    (key false _ hx) (key true _ hy)

end
end SectionConjecture.LogBound.PassiveWindows
