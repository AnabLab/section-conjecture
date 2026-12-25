import SectionConjecture.LogBound.PassiveWindows.TemplateProducts
import SectionConjecture.LogBound.PlacementMean.Ports
import SectionConjecture.LogBound.TapTemplates.Arrays
import SectionConjecture.LogBound.ValuedProducts.Template

/-!
# Templates of several widths at the receiver

Lemma 22.1 (`lem:compile5`, trmean.tex 37–109) at the receiver, piece P7 of its assembly (#2100),
in the binary form of `blueprint/Proof-TemplateProducts.md` §§4–5 (#2335). As at infinity
(`PassiveWindows/TemplateProducts.lean`), each leaf splits `X` into digit registers, the template
of width `u` on a digit comes from a chord of the two wires `Q_X(0)`, `Q_X(τ)` at the fraction
`u / τ` (Addendum W3, line 1200), and the extra factors are removed by the placement mean (W4, line
1201). The chord trees `PlacementMean.chords` and their port permutations
`PlacementMean.chordPorts` are those of infinity; only the shear of a digit is the valued shear
`FlagTests.skew` of an additive structure on it.

* `PlacementMean.expansionPorts`: the port permutations of the gates of `expansion S n` when the
  gates of `S` are permutations (`expansionGate_perm`), as `operatorPorts` for `program n`.
* `ValuedProducts.chords_value` (§4): from the doubled wire `Q_X(0) ⊠ Q_X(τ)` the chord tree at
  the fractions `θ j ≤ 1/2` gives the product `templates C D (θ τ)` of the templates
  `R_{D j}(0, θ j τ)`, carried to `X`, times an extra factor centred at the origin within squared
  distance `X.rate τ²`.
* `ValuedProducts.expansion_pair` (§5): if at each leaf a tree of permutation gates presents a point
  `x ℓ` from the doubled wire with a centred extra factor within squared distance `ν`, the tree of
  the pair on the repeated point of `both X a a' n` is within `√(ν / 2ⁿ)` of `E e` at the points
  `x ℓ`.
* `ValuedProducts.templates_pair` (§§4–5): the two together, on `both X 0 τ n`, with the error
  `√(X.rate τ² / 2ⁿ)`.

As for `ValuedProducts.template_pair`, these statements live on the padded register
`(belt P m).prod (X ◇ ampR X n).toReg`, not on the register `(belt P a.m).prod (active a.run)` of a
row. They give the hypothesis `hT` of `MarkedWindows.paid_of_template` only after the product, the
gates and the points are carried to the row register by one bijection of the ports
(Proof-TemplateProducts §5, last paragraph), which is left to the realization.
-/

namespace SectionConjecture.LogBound.PlacementMean

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel.Circuit
open AdmissibleGate.PermTrace (perm_idG)

variable {ι : Type} {m : ValuedScale ι} {A B : Safe m} {β : Type}

/-- The port permutations of the gates `expansionGate (fun v => AdmissibleGate.perm (f v)) n`: the
identity at the clipping letter, and the leaf permutations otherwise. For `f = endpointPorts f'`
these are `operatorPorts f' n`. -/
def expansionPorts (f : β → ∀ k, Equiv.Perm ((A ◇ B) k)) (n : ℕ) :
    Option (Slot n × β) → ∀ k, Equiv.Perm ((A ◇ ampR B n) k)
  | none => fun _ => Equiv.refl _
  | some i => leafPorts f n i

/-- **The expansion gates of permutation gates are permutation gates**: the gate
`expansionGate (fun v => AdmissibleGate.perm (f v)) n i` is the permutation gate of
`expansionPorts f n i`, as `operators_perm` for `program n`. -/
theorem expansionGate_perm (f : β → ∀ k, Equiv.Perm ((A ◇ B) k)) (n : ℕ)
    (i : Option (Slot n × β)) :
    expansionGate (A := A) (B := B) (fun v => AdmissibleGate.perm (f v)) n i =
      AdmissibleGate.perm (expansionPorts f n i) := by
  cases i with
  | none => exact perm_idG
  | some i => exact leaf_perm (fun _ => rfl) n i

end
end SectionConjecture.LogBound.PlacementMean

namespace SectionConjecture.LogBound.ValuedProducts

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open PeriodBounds Schanuel.Circuit FlagTests
open ValuedReading ValuedCenter PlacementMean
open Schanuel.Window (belt)
open TapTemplates (row)

section Digits

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι}

/-- The product `⊗ⱼ R_{D j}(0, u j)` of the templates of widths `u j` with bottom zero in the price
system `C`, one on each digit register, on the register `row D` of the tuples of digits. -/
def templates (C : PriceSystem ι) : {g : ℕ} → (D : Fin g → Safe C.mood) → (Fin g → ℝ) →
    Hall C (row D)
  | 0, D, _ => hallO C (row D)
  | _ + 1, D, u =>
    run (AdmissibleGate.perm (X := D 0 ◇ row (Fin.tail D)) (Y := row D) fun i =>
        Fin.consEquiv fun j => D j i)
      (C.ghz (D 0) 0 (u 0) ⊠ templates C (Fin.tail D) (Fin.tail u))

/-- The port permutations of the leaf `v` of `chords` at the receiver: the valued shears
`FlagTests.skew` of the additive structures `c j i` of the digits marked in `v`, in the digit
coordinates `φ` (`chordPorts`). -/
abbrev shearPorts {m : ValuedScale ι} {X : Safe m} {g : ℕ} {D : Fin g → Safe m}
    (φ : ∀ i, X i ≃ ∀ j, D j i) (c : ∀ j i, AddCommGroup (D j i)) (v : List Bool) :
    ∀ i, Equiv.Perm ((X ◇ X) i) :=
  chordPorts φ (fun j i => FlagTests.skew (c j i)) v

/-- **The chord recursion on the digits at the receiver** (P7 of the assembly of `lem:compile5`;
Proof-TemplateProducts §4; Addendum W3, line 1200; trmean.tex 67–74; [S, lines 7033–7089]). Split
`X` into the digit registers `D j` by `φ`, and let the leaf `v` of `chords θ` run the valued shears
`shearPorts φ c v`, at fractions `θ j ≤ 1/2`. On the doubled wire `Q_X(0) ⊠ Q_X(τ)` the value of the
chord tree is the product of the templates `R_{D j}(0, θ j τ)`, carried to `X` by `φ`, times an
extra factor `y` centred at the origin with `d(y, O)² ≤ X.rate τ²`.

One digit at a time, `FlagTemplateLaws.hale` with `a = 0`, `b = d = τ` and `p = θ j` (that is,
`FlagTemplateLaws.hail`) replaces the pair `Q_{D j}(0) ⊠ Q_{D j}(τ)` by `R_{D j}(0, θ j τ)` times
the signed flag with ends `τ` and `τ - θ j τ`, at squared distance
`rate (D j) / 2 · (τ² + (τ - θ j τ)²) ≤ rate (D j) τ²` from the origin (`flag_zero`,
`dist_flag_sq`, `balanced_flag`); the other factors stay fixed. The squares add because each factor
is centred (`Balanced.sq_pack_left`), and `X.rate = ∑ⱼ rate (D j)`. This needs further
decomposition. -/
theorem chords_value (w : FlagTemplateLaws C) {X : Safe C.mood} {g : ℕ} (D : Fin g → Safe C.mood)
    (hD : ∀ j, (D j).Warm) (c : ∀ j i, AddCommGroup (D j i)) (φ : ∀ i, X i ≃ ∀ j, D j i)
    {τ : ℝ} (hτ : 0 ≤ τ) (θ : Fin g → unitInterval) (hθ : ∀ j, (θ j : ℝ) ≤ 1 / 2) :
    ∃ y : Hall C X, Balanced (hallO C X) y ∧ dist y (hallO C X) ^ 2 ≤ X.rate * τ ^ 2 ∧
      (chords θ).value (fun v =>
          run (AdmissibleGate.perm (shearPorts φ c v)) (C.ghz X 0 0 ⊠ C.ghz X τ τ)) =
        run (AdmissibleGate.perm (X := row D) (Y := X) fun i => (φ i).symm)
          (templates C D fun j => (θ j : ℝ) * τ) ⊠ y := by
  sorry

end Digits

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X : Safe (b.frost k)} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)] {γ : Type}

local notation "C₀" => PriceSystem.frost b k s p
local notation "W₀" => b.envₚ s p

local instance (n : ℕ) :
    Schanuel.CAT.Space (ValuedOriginComponent W₀ ((belt P m).prod (X ◇ ampR X n).toReg)) :=
  Presentation.instSpaceValuedOriginComponent

/-- **The pair bound for doubled presentations at the leaves, at the receiver** (P7 of the
assembly of `lem:compile5`; Proof-TemplateProducts §5; Addendum W4, lines 1201 and 1217;
trmean.tex 75–77). Let the trees of the pair be the expansions of trees `S ℓ` grafted at the leaves
`ℓ` of `E e`, and let each letter gate act as its leaf gate after the permutation of the ports of
its label (`expansionPorts (f ℓ)`). Suppose that at each leaf `S ℓ`, with the permutation gates of
`f ℓ`, presents a point `x ℓ` from the doubled wire `Q_X(a) ⊠ Q_X(a')`, with an extra factor `y ℓ`
centred at the origin and `d(y ℓ, O)² ≤ ν`. Then on the repeated point of `both a a' n` either tree
is within `√(ν / 2ⁿ)` of `E e` at the points `x ℓ`, with the belt and the padding at the origin.
For the other order apply this to `B.flip` and `E ∘ not`.

Proof: from `PlacementMean.squared` at each leaf, on `pad_point` read on the marked points by
`point_run_passive` and `expansionGate_perm`, and `SignalTerms.Tree.perturb` along `E e`. -/
theorem expansion_pair (l : Laced C₀) (w : FlagTemplateLaws C₀) (hx : X.Warm) {a a' : ℝ} {n : ℕ}
    {C K ζ ν : ℝ} {hC : 0 < C} {β : Type} (B : GatedTrees.Pair (γ × Option (Slot n × β)) hC K ζ)
    (E : Bool → SignalTerms.Tree γ) (S : γ → SignalTerms.Tree β)
    (hB : ∀ e, B.tree e = graft (E e) fun ℓ => expansion (S ℓ) n)
    (f : γ → β → ∀ i, Equiv.Perm ((X ◇ X) i)) (x y : γ → Hall C₀ X)
    (hS : ∀ ℓ, (S ℓ).value (fun v => run (AdmissibleGate.perm (f ℓ v))
      ((C₀).ghz X a a ⊠ (C₀).ghz X a' a')) = x ℓ ⊠ y ℓ)
    (hb : ∀ ℓ, Balanced (hallO C₀ X) (y ℓ)) (hy : ∀ ℓ, dist (y ℓ) (hallO C₀ X) ^ 2 ≤ ν)
    (U : γ → ValuedAction.Gate W₀ ((belt P m).prod (X ◇ ampR X n).toReg))
    (V : γ × Option (Slot n × β) → ValuedAction.Gate W₀ ((belt P m).prod (X ◇ ampR X n).toReg))
    (hV : ∀ ci z, (V ci).act z = (U ci.1).act (((ValuedAction.Gate.perm W₀ _
      (expansionPorts (f ci.1) n ci.2)).passive (belt P m)).act z))
    (kG : (both s p X a a' n).Plays) (e : Bool) :
    dist ((B.tree e).value fun ci => (V ci).act (Product.repeatOn (belt P m) kG))
      ((E e).value fun ℓ => (U ℓ).act
        (hallO C₀ ((belt P m).safe (b.frost k)) ⊠ (x ℓ ⊠ amp (hallO C₀ X) n)).point) ≤
      √(ν / 2 ^ n) := by
  set o := hallO C₀ X
  set ob := hallO C₀ ((belt P m).safe (b.frost k))
  set z := (C₀).ghz X a a ⊠ (C₀).ghz X a' a'
  let pt : Hall C₀ ((belt P m).safe (b.frost k) ◇ (X ◇ ampR X n)) →
      ValuedOriginComponent W₀ ((belt P m).prod (X ◇ ampR X n).toReg) := fun x => x.point
  have hpt : Isometry pt := Zone.isometry_point
  have hr : Product.repeatOn (belt P m) kG = (ob ⊠ pad o z n).point :=
    Presents.point s p (Presents.prod s p (cold s p _) (pad_point s p l w hx a a' n) l)
  have hl : (fun ci : γ × Option (Slot n × β) => (V ci).act (Product.repeatOn (belt P m) kG)) =
      fun ci => (U ci.1).act (pt (ob ⊠ run (expansionGate (A := X) (B := X)
        (fun v => AdmissibleGate.perm (f ci.1 v)) n ci.2) (pad o z n))) := by
    funext ci
    rw [hV, hr, ← point_run_passive, expansionGate_perm, run_par, run_id]
  rw [hB e, hl, graft, blocks]
  refine (E e).perturb fun ℓ => ?_
  have hi : Isometry (fun w => (U ℓ).act (pt (ob ⊠ w))) :=
    (Isometry.of_dist_eq (U ℓ).dist_eq).comp (hpt.comp (isometry_pack_left ob))
  rw [blocks, carry (expansion (S ℓ) n) hi (fun i => run (expansionGate (A := X) (B := X)
      (fun v => AdmissibleGate.perm (f ℓ v)) n i) (pad o z n))
    (fun v => (SignalTerms.Tree.leaf (ℓ, v)).value _) (fun _ => rfl), hi.dist_eq, expansion,
    blocks]
  have hsq := squared o (fun v => AdmissibleGate.perm (f ℓ v)) z (S ℓ) (x ℓ) (y ℓ) (hS ℓ) (hb ℓ) n
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact hsq.le.trans (div_le_div_of_nonneg_right (hy ℓ) (by positivity))

/-- **The template bridge for several widths, at the receiver** (P7 of the assembly of
`lem:compile5`; Proof-TemplateProducts §§4–5; Addendum W1, W3–W4, lines 1198–1201 and 1217;
trmean.tex 67–77). Let the trees of the pair be the expansions of the chord trees `chords (θ ℓ)`
grafted at the leaves `ℓ` of `E e`, and let each letter gate act as its leaf gate after the
permutation of the ports of its label, with the digit shears `shearPorts (φ ℓ) (c ℓ)` of each leaf.
Then on the repeated point of the common product `both X 0 τ n` either tree is within
`√(X.rate τ² / 2ⁿ)` of `E e` at one point for each leaf `ℓ`: the product of the templates
`R_{D ℓ j}(0, θ ℓ j τ)` carried to `X` by `φ ℓ`, with the belt and the padding at the origin. For
the other order apply this to `B.flip` and `E ∘ not`. -/
theorem templates_pair (l : Laced C₀) (w : FlagTemplateLaws C₀) (hx : X.Warm) {τ : ℝ}
    (hτ : 0 ≤ τ) {n : ℕ} {C K ζ : ℝ} {hC : 0 < C}
    (B : GatedTrees.Pair (γ × Option (Slot n × List Bool)) hC K ζ)
    (E : Bool → SignalTerms.Tree γ) {g : γ → ℕ} (θ : ∀ ℓ, Fin (g ℓ) → unitInterval)
    (hθ : ∀ ℓ j, (θ ℓ j : ℝ) ≤ 1 / 2)
    (hB : ∀ e, B.tree e = graft (E e) fun ℓ => expansion (chords (θ ℓ)) n)
    (D : ∀ ℓ, Fin (g ℓ) → Safe (b.frost k)) (hD : ∀ ℓ j, (D ℓ j).Warm)
    (c : ∀ ℓ j i, AddCommGroup (D ℓ j i)) (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i)
    (U : γ → ValuedAction.Gate W₀ ((belt P m).prod (X ◇ ampR X n).toReg))
    (V : γ × Option (Slot n × List Bool) →
      ValuedAction.Gate W₀ ((belt P m).prod (X ◇ ampR X n).toReg))
    (hV : ∀ ci z, (V ci).act z = (U ci.1).act (((ValuedAction.Gate.perm W₀ _
      (expansionPorts (shearPorts (φ ci.1) (c ci.1)) n ci.2)).passive (belt P m)).act z))
    (kG : (both s p X 0 τ n).Plays) (e : Bool) :
    dist ((B.tree e).value fun ci => (V ci).act (Product.repeatOn (belt P m) kG))
      ((E e).value fun ℓ => (U ℓ).act (hallO C₀ ((belt P m).safe (b.frost k)) ⊠
        (run (AdmissibleGate.perm (X := row (D ℓ)) (Y := X) fun i => (φ ℓ i).symm)
          (templates C₀ (D ℓ) fun j => (θ ℓ j : ℝ) * τ) ⊠ amp (hallO C₀ X) n)).point) ≤
      √(X.rate * τ ^ 2 / 2 ^ n) := by
  choose y hb hy hS using fun ℓ => chords_value w (D ℓ) (hD ℓ) (c ℓ) (φ ℓ) hτ (θ ℓ) (hθ ℓ)
  exact expansion_pair s p l w hx B E (fun ℓ => chords (θ ℓ)) hB
    (fun ℓ => shearPorts (φ ℓ) (c ℓ)) _ y hS hb hy U V hV kG e

end
end SectionConjecture.LogBound.ValuedProducts
