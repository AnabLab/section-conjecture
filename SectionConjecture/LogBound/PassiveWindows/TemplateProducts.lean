import SectionConjecture.LogBound.ArchProducts.Template
import SectionConjecture.LogBound.GatedTrees.Pair

/-!
# Templates of several widths at infinity

Lemma 22.1 (`lem:compile5`, trmean.tex 37–109) at infinity, piece P7 of its assembly (#2100), in
the binary form of `blueprint/Proof-TemplateProducts.md` §§4–5 (#2335). By W1 of the Addendum
(Addendum-Sections-covers-and-abelian-logarithms.tex, §`ss:L221`, line 1198) the leaves of the
operands are gated products of templates, whose widths can change from leaf to leaf. One common
product of two wires serves all of them: at each leaf the register `X` is split into digit
registers, the template of width `u` on a digit comes from a chord of the two wires at the fraction
`u / τ` (W3, line 1200), and the extra factors are removed by the placement mean (W4, line 1201).

* `PlacementMean.chords`: the chord recursion `zⱼ = [zⱼ₋₁, Sⱼ zⱼ₋₁]_{θ j}` as one tree, whose leaf
  `v` stands for the shears of the digits marked in `v`; `PlacementMean.chordPorts`: those shears
  as port permutations, in digit coordinates `X ≃ ∏ⱼ Dⱼ`. Both are the same at the two places.
* `PlacementMean.graft`, `PlacementMean.expansion`, `PlacementMean.expansionGate`: the tree of a
  pair whose leaves carry their own doubled presentations, and its gates (`program` and
  `operators` are the case of one presentation `two`).
* `ArchProducts.chords_value` (§4): from the doubled wire `Q_X(0) ⊠ Q_X(τ)` the chord tree at the
  fractions `θ j ≤ 1/2` gives the product `templates T D (θ τ)` of the templates
  `R_{D j}(0, θ j τ)`, carried to `X`, times an extra factor centred at the origin within squared
  distance `X.rate τ²`.
* `ArchProducts.expansion_pair` (§5): if at each leaf a tree of gates presents a point `x ℓ` from
  the doubled wire with a centred extra factor within squared distance `ν`, the tree of the pair on
  the gated leaves of `both X a a' n` is within `√(ν / 2ⁿ)` of `E e` at the points `x ℓ`.
* `ArchProducts.templates_pair` (§§4–5): the two together, on `both X 0 τ n`, with the error
  `√(X.rate τ² / 2ⁿ)`. With `X := X ◇ ampR X n` and `G := both X 0 τ n` in the terms, its conclusion
  is the hypothesis `hT` of `PassiveWindows.full_costs_of_template`, one point for each leaf.
-/

namespace SectionConjecture.LogBound.PlacementMean

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel
open Circuit

variable {R : Type*} [GateSystem R] {A B : R} {β γ : Type}

/-- Replace each leaf `ℓ` of `T` by the tree `S ℓ`, keeping both labels. This is `product` for a
tree `S ℓ` that depends on the leaf. -/
def graft (T : SignalTerms.Tree γ) (S : γ → SignalTerms.Tree β) : SignalTerms.Tree (γ × β) :=
  substitute T fun ℓ => substitute (S ℓ) fun v => .leaf (ℓ, v)

/-- The placement tree of depth `n` with each leaf replaced by the tree `S` of a doubled
presentation, and the clipping letter `none` (Addendum W4; trmean.tex 75–77). For `S = two` this
is `program n`. -/
def expansion (S : SignalTerms.Tree β) (n : ℕ) : SignalTerms.Tree (Option (Slot n × β)) :=
  substitute (product (tree n) S) fun i => .leaf (some i)

/-- The gates of `expansion S n` for the gates `g` of the doubled presentation: the identity at the
clipping letter, and `leaf g n i` at the letter `i`. For `g = endpoint s` these are
`operators s n`. -/
def expansionGate (g : β → (A ◇ B ⇝ A ◇ B)) (n : ℕ) :
    Option (Slot n × β) → (A ◇ ampR B n ⇝ A ◇ ampR B n)
  | none => idG
  | some i => leaf g n i

/-- The chord recursion `zⱼ = [zⱼ₋₁, Sⱼ zⱼ₋₁]_{θ j}` of Proof-TemplateProducts §4 as one tree. The
leaf `v` stands for the shears `Sⱼ` of the digits `j` with `v[j] = true`; the chord at `θ 0` is the
outermost. -/
def chords : {g : ℕ} → (Fin g → unitInterval) → SignalTerms.Tree (List Bool)
  | 0, _ => .leaf []
  | _ + 1, θ => .mix (substitute (chords (Fin.tail θ)) fun v => .leaf (false :: v))
      (substitute (chords (Fin.tail θ)) fun v => .leaf (true :: v)) (θ 0)

/-- The port permutation of the leaf `v` of `chords`: in the digit coordinates
`φ i : X i ≃ ∀ j, D j i` of the two copies, the shear `σ j i` on the two copies of each digit `j`
with `v[j] = true`, and the identity on the other digits. -/
def chordPorts {ι : Type} {X : ι → Type} {g : ℕ} {D : Fin g → ι → Type}
    (φ : ∀ i, X i ≃ ∀ j, D j i) (σ : ∀ j i, Equiv.Perm (D j i × D j i)) (v : List Bool)
    (i : ι) : Equiv.Perm (X i × X i) :=
  (((φ i).prodCongr (φ i)).trans
      (Equiv.arrowProdEquivProdArrow (Fin g) (fun j => D j i) fun j => D j i).symm).symm.permCongr
    (Equiv.piCongrRight fun j => if v.getD j false then σ j i else Equiv.refl _)

end
end SectionConjecture.LogBound.PlacementMean

namespace SectionConjecture.LogBound.ArchProducts

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice Schanuel.Window
open PlacementMean
open ScanReading (Product)

variable {ι γ : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    [Presentation.Sound] [HasCellAction] [HasInterchange]
    (T : GHZ.System W) (hx : X.Warm) {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- The register of the tuples of digits, one in each register `D j`: the product `∏ⱼ Dⱼ` of the
digit registers, as `TapTemplates.row` at the receiver. -/
abbrev row {w : ThermalScale ι} {g : ℕ} (D : Fin g → ThermalReg w) : ThermalReg w :=
  ThermalReg.mkOf w fun i => ∀ j, D j i

/-- The product `⊗ⱼ R_{D j}(0, u j)` of the templates of widths `u j` with bottom zero, one on each
digit register, on the register `row D` of the tuples of digits. -/
def templates : {g : ℕ} → (D : Fin g → ThermalReg W.thermalScale) → (Fin g → ℝ) →
    Cell W (row D)
  | 0, D, _ => cellO W (row D)
  | _ + 1, D, u =>
    run (MatrixIso.perm (X := D 0 ◇ row (Fin.tail D)) (Y := row D) fun i =>
        Fin.consEquiv fun j => D j i)
      (T.ghz (D 0) 0 (u 0) ⊠ templates (Fin.tail D) (Fin.tail u))

/-- The gate of the leaf `v` of `chords` at infinity: the XOR shears of the bit identifications
`c j i` of the digits marked in `v`, in the digit coordinates `φ` (`chordPorts`). -/
abbrev shearGate {g : ℕ} {D : Fin g → ThermalReg W.thermalScale} (φ : ∀ i, X i ≃ ∀ j, D j i)
    (c : ∀ j i, GHZ.Config (D j i)) (v : List Bool) : X ◇ X ⇝ X ◇ X :=
  MatrixIso.perm (chordPorts φ (fun j i => (c j i).shear) v)

/-- The gate of the leaf `(ℓ, i)` of `graft E fun ℓ => expansion (S ℓ) n`: the expansion gate `i`
of the gates `g ℓ` of the leaf on the padded register, then the leaf gate `U ℓ` on the belt and the
active register. For `g = fun _ => endpoint s` this is `templateGate U s n`. -/
def templatesGate (U : γ → (beltP P m ◇ X ⇝ beltP P m ◇ X)) {β : Type}
    (g : γ → β → (X ◇ X ⇝ X ◇ X)) (n : ℕ) (ci : γ × Option (Slot n × β)) :
    beltP P m ◇ (X ◇ ampR X n) ⇝ beltP P m ◇ (X ◇ ampR X n) :=
  (idG ⨷ expansionGate (g ci.1) n ci.2) ⨟ (invG assocG ⨟ (U ci.1 ⨷ idG) ⨟ assocG)

omit [HasInterchange] in
/-- **The chord recursion on the digits at infinity** (P7 of the assembly of `lem:compile5`;
Proof-TemplateProducts §4; Addendum W3, line 1200; trmean.tex 67–74; [S, lines 7033–7089]). Split
`X` into the digit registers `D j` by `φ`, and let the leaf `v` of `chords θ` run the XOR shears
`shearGate φ c v`, at fractions `θ j ≤ 1/2`. On the doubled wire `Q_X(0) ⊠ Q_X(τ)` the value of the
chord tree is the product of the templates `R_{D j}(0, θ j τ)`, carried to `X` by `φ`, times an
extra factor `y` centred at the origin with `d(y, O)² ≤ X.rate τ²`.

One digit at a time, `GHZ.System.shear_chord` with `a = 0`, `b = τ` and `p = θ j` replaces the
pair `Q_{D j}(0) ⊠ Q_{D j}(τ)` by `R_{D j}(0, θ j τ)` times the Walsh image of
`R_{D j}(τ - θ j τ, τ)`, at squared distance `rate (D j) / 2 · ((τ - θ j τ)² + τ²) ≤ rate (D j) τ²`
from the origin (`run_wing_cellO`, `dist_ghz_sq`); the other factors stay fixed. The squares add
because each factor is centred (`Balanced.sq_pack_left`), and `X.rate = ∑ⱼ rate (D j)`. This needs
further decomposition. -/
theorem chords_value {g : ℕ} (D : Fin g → ThermalReg W.thermalScale) (hD : ∀ j, (D j).Warm)
    (c : ∀ j i, GHZ.Config (D j i)) (φ : ∀ i, X i ≃ ∀ j, D j i) {τ : ℝ} (hτ : 0 ≤ τ)
    (θ : Fin g → unitInterval) (hθ : ∀ j, (θ j : ℝ) ≤ 1 / 2) :
    ∃ y : Cell W X, Balanced (cellO W X) y ∧ dist y (cellO W X) ^ 2 ≤ X.rate * τ ^ 2 ∧
      (chords θ).value (fun v => run (shearGate φ c v) (T.ghz X 0 0 ⊠ T.ghz X τ τ)) =
        run (MatrixIso.perm (X := row D) (Y := X) fun i => (φ i).symm)
          (templates T D fun j => (θ j : ℝ) * τ) ⊠ y := by
  sorry

/-- **The pair bound for doubled presentations at the leaves, at infinity** (P7 of the assembly
of `lem:compile5`; Proof-TemplateProducts §5; Addendum W4, lines 1201 and 1217; trmean.tex 75–77).
Let the trees of the pair be the expansions of trees `S ℓ` grafted at the leaves `ℓ` of `E e`, and
let the letter gates act as `templatesGate`, with the gates `g ℓ` at the leaves of `S ℓ`. Suppose
that at each leaf `S ℓ` presents a point `x ℓ` from the doubled wire `Q_X(a) ⊠ Q_X(a')`, with an
extra factor `y ℓ` centred at the origin and `d(y ℓ, O)² ≤ ν`. Then on the gated leaves of
`both a a' n` either tree is within `√(ν / 2ⁿ)` of `E e` at the points `x ℓ`, padded with origins,
with each leaf gate extended by the identity on the padding. For the other order apply this to
`B.flip` and `E ∘ not`.

Proof: from `PlacementMean.squared` at each leaf, on `pad_point`, and
`SignalTerms.Tree.perturb` along `E e`. -/
theorem expansion_pair {C K ζ ν : ℝ} {hC : 0 < C} {n : ℕ} {β : Type}
    (B : GatedTrees.Pair (γ × Option (Slot n × β)) hC K ζ) (E : Bool → SignalTerms.Tree γ)
    (S : γ → SignalTerms.Tree β) (hB : ∀ e, B.tree e = graft (E e) fun ℓ => expansion (S ℓ) n)
    {a a' : ℝ} (g : γ → β → (X ◇ X ⇝ X ◇ X)) (x y : γ → Cell W X)
    (hS : ∀ ℓ, (S ℓ).value (fun v => run (g ℓ v) (T.ghz X a a ⊠ T.ghz X a' a')) = x ℓ ⊠ y ℓ)
    (hb : ∀ ℓ, Balanced (cellO W X) (y ℓ)) (hy : ∀ ℓ, dist (y ℓ) (cellO W X) ^ 2 ≤ ν)
    (U : γ → (beltP P m ◇ X ⇝ beltP P m ◇ X))
    (V : γ × Option (Slot n × β) → (beltP P m ◇ (X ◇ ampR X n) ⇝ beltP P m ◇ (X ◇ ampR X n)))
    (hV : ∀ ci z, (V ci).enter z = (templatesGate U g n ci).enter z) (e : Bool) :
    dist ((B.tree e).value fun ci =>
        (V ci).enter ((Product.origin W (beltP P m)).prod (both T hx a a' n)).x)
      ((E e).value fun ℓ => (invG assocG ⨟ (U ℓ ⨷ idG) ⨟ assocG).enter
        (cellO W (beltP P m) ⊠ (x ℓ ⊠ amp (cellO W X) n))) ≤
      √(ν / 2 ^ n) := by
  set o := cellO W X
  set b := cellO W (beltP P m)
  set z := T.ghz X a a ⊠ T.ghz X a' a'
  let h : γ → Cell W (beltP P m ◇ (X ◇ ampR X n)) → Cell W (beltP P m ◇ (X ◇ ampR X n)) :=
    fun ℓ => run (invG assocG ⨟ (U ℓ ⨷ idG) ⨟ assocG)
  have hl : (fun ci : γ × Option (Slot n × β) =>
      (V ci).enter ((Product.origin W (beltP P m)).prod (both T hx a a' n)).x) =
      fun ci => h ci.1 (b ⊠ run (expansionGate (g ci.1) n ci.2) (pad o z n)) := by
    funext ci
    rw [hV, ScanReading.enter_eq]
    change run _ (b ⊠ (both T hx a a' n).x) = _
    rw [pad_point, templatesGate, run_seq, run_par, run_id]
  rw [hB e, hl, graft, blocks]
  refine (E e).perturb fun ℓ => ?_
  have hi : Isometry (fun w => h ℓ (b ⊠ w)) := (isometry_run _).comp (isometry_pack_left b)
  rw [blocks, ScanReading.enter_eq, carry (expansion (S ℓ) n) hi
    (fun i => run (expansionGate (g ℓ) n i) (pad o z n))
    (fun v => (SignalTerms.Tree.leaf (ℓ, v)).value _) (fun _ => rfl), hi.dist_eq, expansion,
    blocks]
  have hsq := squared o (g ℓ) z (S ℓ) (x ℓ) (y ℓ) (hS ℓ) (hb ℓ) n
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact hsq.le.trans (div_le_div_of_nonneg_right (hy ℓ) (by positivity))

/-- **The template bridge for several widths, at infinity** (P7 of the assembly of
`lem:compile5`; Proof-TemplateProducts §§4–5; Addendum W1, W3–W4, lines 1198–1201 and 1217;
trmean.tex 67–77). Let the trees of the pair be the expansions of the chord trees `chords (θ ℓ)`
grafted at the leaves `ℓ` of `E e`, and let the letter gates act as `templatesGate` with the digit
shears `shearGate (φ ℓ) (c ℓ)` of each leaf. Then on the gated leaves of the common product
`both X 0 τ n` either tree is within `√(X.rate τ² / 2ⁿ)` of `E e` at one point for each leaf `ℓ`:
the product of the templates `R_{D ℓ j}(0, θ ℓ j τ)` carried to `X` by `φ ℓ`, behind the belt
origin and padded with origins. With `X := X ◇ ampR X n`, `G := both X 0 τ n` and the leaf gates
extended by the identity on the padding, this is the hypothesis `hT` of
`PassiveWindows.full_costs_of_template`. For the other order apply this to `B.flip` and
`E ∘ not`. -/
theorem templates_pair {C K ζ : ℝ} {hC : 0 < C} {n : ℕ}
    (B : GatedTrees.Pair (γ × Option (Slot n × List Bool)) hC K ζ)
    (E : Bool → SignalTerms.Tree γ) {g : γ → ℕ} (θ : ∀ ℓ, Fin (g ℓ) → unitInterval)
    (hθ : ∀ ℓ j, (θ ℓ j : ℝ) ≤ 1 / 2)
    (hB : ∀ e, B.tree e = graft (E e) fun ℓ => expansion (chords (θ ℓ)) n)
    (D : ∀ ℓ, Fin (g ℓ) → ThermalReg W.thermalScale) (hD : ∀ ℓ j, (D ℓ j).Warm)
    (c : ∀ ℓ j i, GHZ.Config (D ℓ j i)) (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i) {τ : ℝ} (hτ : 0 ≤ τ)
    (U : γ → (beltP P m ◇ X ⇝ beltP P m ◇ X))
    (V : γ × Option (Slot n × List Bool) →
      (beltP P m ◇ (X ◇ ampR X n) ⇝ beltP P m ◇ (X ◇ ampR X n)))
    (hV : ∀ ci z, (V ci).enter z =
      (templatesGate U (fun ℓ => shearGate (φ ℓ) (c ℓ)) n ci).enter z) (e : Bool) :
    dist ((B.tree e).value fun ci =>
        (V ci).enter ((Product.origin W (beltP P m)).prod (both T hx 0 τ n)).x)
      ((E e).value fun ℓ => (invG assocG ⨟ (U ℓ ⨷ idG) ⨟ assocG).enter
        (cellO W (beltP P m) ⊠
          (run (MatrixIso.perm (X := row (D ℓ)) (Y := X) fun i => (φ ℓ i).symm)
            (templates T (D ℓ) fun j => (θ ℓ j : ℝ) * τ) ⊠ amp (cellO W X) n))) ≤
      √(X.rate * τ ^ 2 / 2 ^ n) := by
  choose y hb hy hS using fun ℓ => chords_value T (D ℓ) (hD ℓ) (c ℓ) (φ ℓ) hτ (θ ℓ) (hθ ℓ)
  exact expansion_pair T hx B E (fun ℓ => chords (θ ℓ)) hB (fun ℓ => shearGate (φ ℓ) (c ℓ)) _ y
    hS hb hy U V hV e

end
end SectionConjecture.LogBound.ArchProducts
