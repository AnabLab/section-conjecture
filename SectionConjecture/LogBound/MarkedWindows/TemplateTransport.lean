import SectionConjecture.LogBound.MarkedWindows.TemplateProducts
import SectionConjecture.LogBound.WindowReindex.Transport

/-!
# The template bridge carried to the register of a row

Lemma 22.1 (`lem:compile5`, trmean.tex 37–109) at the receiver, piece P7 of its assembly (#2100).
`ValuedProducts.templates_pair` lives on the padded register `(belt P m).prod (X ◇ ampR X n).toReg`
and a row on `(belt P a.m).prod (active a.run)`. One bijection `π` of the ports of `X ◇ ampR X n`
onto a register `Y`, tensored by the identity on the belt, is fixed before the receiver tuple and
used for the wire rows, the endpoint permutations and the last gates (Proof-TemplateProducts §5,
line 105; trmean.tex 74–81 and 86–88: equally sized outputs are identified by a permutation among
the last gates, independently of the frequency; Addendum, lines 1217 and 1221).

* `ValuedProducts.templates_pair_reindex`: `templates_pair` for the product
  `(both X 0 τ n).reindex π` and gates on `(belt P m).prod Y`, at the relabeled template points.
  Its conclusion has the shape of the hypothesis `hT` of `MarkedWindows.LeafRows.paid` (and of
  `MarkedWindows.paid_of_template`) for `G z := (both X 0 τ n).reindex π`.
* `ValuedProducts.templates_rate`: the rate of `both X 0 τ n`, from `template_rate` at `a = 0` and
  `t = τ / 2`. With `WireDecay.Rate.reindex` it gives the hypothesis `hG` of `LeafRows.paid` for
  the same product.
-/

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

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X : Safe (b.frost k)} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)] {γ : Type}

local notation "C₀" => PriceSystem.frost b k s p
local notation "W₀" => b.envₚ s p

local instance (Y : Reg ι) : Schanuel.CAT.Space (ValuedOriginComponent W₀ ((belt P m).prod Y)) :=
  Presentation.instSpaceValuedOriginComponent

/-- **The rate of the common product of the template bridge** (Proof-TemplateProducts §5, line 94:
the valued bound with `a = 0`, `t = T/2`; "Added origins cost zero"). This is `template_rate` at
`a := 0` and `t := τ / 2`; the heated slot of width zero costs nothing. -/
theorem templates_rate (w : FlagTemplateLaws C₀) (hx : X.Warm) {τ d e R C : ℝ} (hd : 0 < d)
    (he : 0 < e) (ht : X.rate * τ ^ 2 ≤ e ^ 2) (hC : d + e ≤ R * C) (n : ℕ) :
    WireDecay.Rate (both s p X 0 τ n) (R * C) := by
  have hτ : 2 * (τ / 2) - 0 = τ := by ring
  have h := template_rate s p w hx (a := 0) (t := τ / 2) hd he (by simpa using sq_nonneg d)
    (by rwa [hτ]) hC n
  rwa [hτ] at h

/-- **The template bridge for several widths, carried to another register** (P7 of the assembly
of `lem:compile5`; Proof-TemplateProducts §§5–6, line 105; trmean.tex 74–81 and 86–88; Addendum,
lines 1217 and 1221). Fix a bijection `π` of the ports of `X ◇ ampR X n` onto a register `Y`,
tensored by the identity on the belt. Let the trees of the pair be the expansions of the chord
trees `chords (θ ℓ)` grafted at the leaves `ℓ` of `E e`, and let each letter gate on
`(belt P m).prod Y` act as its leaf gate after the permutation of the ports of its label, with the
digit shears `shearPorts (φ ℓ) (c ℓ)` of each leaf carried by `π`. Then on the repeated point of
the carried common product `(both X 0 τ n).reindex π` either tree is within `√(X.rate τ² / 2ⁿ)` of
`E e` at the relabeled template points of the leaves (the template points of `templates_pair`).
For the other order apply this to `B.flip` and `E ∘ not`.

With `kG := (hG z).plays` this is the hypothesis `hT` of `MarkedWindows.LeafRows.paid` for the
product `G z := (both X 0 τ n).reindex π`, the gates `U` and the relabeled template points.

Proof: from `templates_pair` for the gates pulled back along `π`, with `act_reindex`,
`reindex_perm`, `reindex_passive` and `repeatOn_reindex`, and `PlacementMean.carry` for the
isometry `SmallSpaces.reindex`. -/
theorem templates_pair_reindex (l : Laced C₀) (w : FlagTemplateLaws C₀) (hx : X.Warm) {τ : ℝ}
    (hτ : 0 ≤ τ) {n : ℕ} {C K ζ : ℝ} {hC : 0 < C}
    (B : GatedTrees.Pair (γ × Option (Slot n × List Bool)) hC K ζ)
    (E : Bool → SignalTerms.Tree γ) {g : γ → ℕ} (θ : ∀ ℓ, Fin (g ℓ) → unitInterval)
    (hθ : ∀ ℓ j, (θ ℓ j : ℝ) ≤ 1 / 2)
    (hB : ∀ e, B.tree e = graft (E e) fun ℓ => expansion (chords (θ ℓ)) n)
    (D : ∀ ℓ, Fin (g ℓ) → Safe (b.frost k)) (hD : ∀ ℓ j, (D ℓ j).Warm)
    (c : ∀ ℓ j i, AddCommGroup (D ℓ j i)) (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i)
    {Y : Reg ι} (π : ∀ i, (X ◇ ampR X n).toReg i ≃ Y i)
    (U : γ → ValuedAction.Gate W₀ ((belt P m).prod Y))
    (V : γ × Option (Slot n × List Bool) → ValuedAction.Gate W₀ ((belt P m).prod Y))
    (hV : ∀ ci z, (V ci).act z = (U ci.1).act (((ValuedAction.Gate.perm W₀ Y fun i =>
      (π i).permCongr (expansionPorts (shearPorts (φ ci.1) (c ci.1)) n ci.2 i)).passive
        (belt P m)).act z))
    (kG : ((both s p X 0 τ n).reindex π).Plays) (e : Bool) :
    dist ((B.tree e).value fun ci => (V ci).act (Product.repeatOn (belt P m) kG))
      ((E e).value fun ℓ => (U ℓ).act (SmallSpaces.reindex s p _ _
        (fun i => (Equiv.refl _).prodCongr (π i))
        (hallO C₀ ((belt P m).safe (b.frost k)) ⊠
          (run (AdmissibleGate.perm (X := row (D ℓ)) (Y := X) fun i => (φ ℓ i).symm)
            (templates C₀ (D ℓ) fun j => (θ ℓ j : ℝ) * τ) ⊠ amp (hallO C₀ X) n)).point)) ≤
      √(X.rate * τ ^ 2 / 2 ^ n) := by
  have hact (G : ValuedAction.Gate W₀ ((belt P m).prod Y)) :=
    ValuedAction.Gate.reindex_symm_act s p (R := (belt P m).prod (X ◇ ampR X n).toReg)
      (fun i => (Equiv.refl ((belt P m) i)).prodCongr (π i)) G
  have hV' : ∀ ci z, ((V ci).reindex fun i =>
      ((Equiv.refl ((belt P m) i)).prodCongr (π i)).symm).act z =
      ((U ci.1).reindex fun i => ((Equiv.refl ((belt P m) i)).prodCongr (π i)).symm).act
        (((ValuedAction.Gate.perm W₀ (X ◇ ampR X n).toReg
          (expansionPorts (shearPorts (φ ci.1) (c ci.1)) n ci.2)).passive (belt P m)).act z) := by
    intro ci z
    rw [hact, hact, hV, ValuedAction.Gate.act_reindex s p, ValuedAction.Gate.reindex_passive,
      ValuedAction.Gate.reindex_perm]
  -- `templates_pair` for the gates pulled back to the padded register
  have key := templates_pair s p l w hx hτ B E θ hθ hB D hD c φ
    (fun ℓ => (U ℓ).reindex fun i => ((Equiv.refl ((belt P m) i)).prodCongr (π i)).symm)
    (fun ci => (V ci).reindex fun i => ((Equiv.refl ((belt P m) i)).prodCongr (π i)).symm)
  replace key := key hV' (Product.plays_of_reindex s p π kG) e
  have hi := (SmallSpaces.reindex s p ((belt P m).prod (X ◇ ampR X n).toReg) ((belt P m).prod Y)
    fun i => (Equiv.refl ((belt P m) i)).prodCongr (π i)).symm.isometry
  refine le_of_eq_of_le ?_ key
  rw [← hi.dist_eq]
  congr 1
  · exact (carry _ hi _ _ fun ci => by rw [hact, ← ValuedReading.Product.repeatOn_reindex]).symm
  · exact (carry _ hi _ _ fun ℓ => hact (U ℓ) _).symm

end
end SectionConjecture.LogBound.ValuedProducts
