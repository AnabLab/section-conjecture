import SectionConjecture.LogBound.ValuedProducts.Uniform
import SectionConjecture.LogBound.WireScan.Product

/-!
# The template tree at the receiver

Addendum, Lemma 22.1 (W1)–(W4), at the finite place. A gate of the price system with the
same matrices as a valued gate acts on the marked points as that gate does. So a placement
gate that is a port permutation acts on the points as the valued permutation gate. Substitute
the placement program into a tree of leaf gates. The leaf `(c, i)` applies the valued
permutation of the placement gate `i` and then the leaf gate `U c`. Its value at the common
product `both a (2t-a) n` behind the belt is within the placement error of the tree evaluated
at the gated copies of the template of width `a ≤ t`, with the belt and the padding at the
origin.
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

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X Y : Safe (b.frost k)}

local notation "C₀" => PriceSystem.frost b k s p
local notation "W₀" => b.envₚ s p

/-- A gate of the price system acts on the marked points as any valued gate with the same
matrices. -/
theorem point_run (g : Y ⇝ Y) (D : ValuedAction.Gate W₀ Y.toReg) (h : ∀ i, D.mat i = g.mat i)
    (x : Hall C₀ Y) : (run g x).point = D.act x.point := by
  refine Component.ext ((Hall.val_run g x).trans ?_)
  show AmbientLattice.push (x.val.rescale _) _ g.twist.mat g.twist.surj =
    AmbientLattice.push x.val _ D.mat D.onto
  rw [AmbientLattice.rescale_self]
  congr 1
  exact (funext h).symm

/-- Bridge for port permutations: the price-system permutation gate acts on the marked points
as the valued permutation gate. -/
theorem point_run_perm (f : ∀ i, Equiv.Perm (Y i)) (x : Hall C₀ Y) :
    (run (AdmissibleGate.perm f : Y ⇝ Y) x).point =
      (ValuedAction.Gate.perm W₀ Y.toReg f).act x.point :=
  point_run s p _ _ (fun _ => rfl) x

/-- A permutation on the second factor of a pair acts as the valued permutation gate repeated
on the passive first factor. -/
theorem point_run_passive (f : ∀ i, Equiv.Perm (Y i)) (x : Hall C₀ (X ◇ Y)) :
    (run (idG ⨷ (AdmissibleGate.perm f : Y ⇝ Y)) x).point =
      ((ValuedAction.Gate.perm W₀ Y.toReg f).passive X.toReg).act x.point :=
  point_run s p _ _ (fun _ => rfl) x

variable (c : ∀ i, AddCommGroup (X i))
    {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)] {γ : Type}

local instance (n : ℕ) :
    Schanuel.CAT.Space (ValuedOriginComponent W₀ ((belt P m).prod (X ◇ ampR X n).toReg)) :=
  Presentation.instSpaceValuedOriginComponent

/-- Lemma 22.1 (W1)–(W4) at the receiver, Addendum §`ss:L221`. Let `E` be a tree of valued
leaf gates `U c` on the full register, and let the placement gates be port permutations
`σ i`. If the leaf `(c, i)` of `product E (program n)` acts as the permutation `σ i` on the
passive belt followed by `U c`, then at the common product `both a (2t-a) n` behind the belt
(`Product.repeatOn`) the value of the product tree is within
`√(X.rate/2·((2t-a)²+t²)/2ⁿ)` of the value of `E` at the gated copies of the marked template
`ghz X a t`, with the belt and the padding at the origin.

The gates `V` only need to act in this way, so that the clipping letter may be the literal
identity. -/
theorem template_tree (l : Laced C₀) (w : FlagTemplateLaws C₀) (hx : X.Warm) {a t : ℝ}
    (h : a ≤ t) (n : ℕ)
    (σ : Label n → ∀ i, Equiv.Perm ((X ◇ ampR X n) i))
    (hσ : ∀ i, operators (FlagTests.shear X c) n i = AdmissibleGate.perm (σ i))
    (E : SignalTerms.Tree γ)
    (U : γ → ValuedAction.Gate W₀ ((belt P m).prod (X ◇ ampR X n).toReg))
    (V : γ × Label n → ValuedAction.Gate W₀ ((belt P m).prod (X ◇ ampR X n).toReg))
    (hV : ∀ ci y, (V ci).act y = (U ci.1).act
      (((ValuedAction.Gate.perm W₀ _ (σ ci.2)).passive (belt P m)).act y))
    (kG : (both s p X a (2*t-a) n).Plays) :
    dist ((product E (program n)).value fun ci =>
        (V ci).act (Product.repeatOn (belt P m) kG))
      (E.value fun c => (U c).act
        (hallO C₀ ((belt P m).safe (b.frost k)) ⊠ ((C₀).ghz X a t ⊠ amp (hallO C₀ X) n)).point) ≤
      √(X.rate / 2 * ((2*t-a) ^ 2 + t ^ 2) / 2 ^ n) := by
  set o := hallO C₀ X
  set ob := hallO C₀ ((belt P m).safe (b.frost k))
  set z := (C₀).ghz X a a ⊠ (C₀).ghz X (2*t-a) (2*t-a)
  let F : Label n → Hall C₀ ((belt P m).safe (b.frost k) ◇ (X ◇ ampR X n)) :=
    fun i => ob ⊠ run (operators (FlagTests.shear X c) n i) (pad o z n)
  let pt : Hall C₀ ((belt P m).safe (b.frost k) ◇ (X ◇ ampR X n)) →
      ValuedOriginComponent W₀ ((belt P m).prod (X ◇ ampR X n).toReg) := fun x => x.point
  have hpt : Isometry pt := Zone.isometry_point
  let f := fun i => pt (F i)
  have hF : dist ((program n).value F) (ob ⊠ ((C₀).ghz X a t ⊠ amp o n)) =
      √(X.rate / 2 * ((2*t-a) ^ 2 + t ^ 2) / 2 ^ n) := by
    rw [carry (program n) (isometry_pack_left ob) _ F (fun _ => rfl),
      (isometry_pack_left ob).dist_eq, ← TemplateWires.hall w hx c h n,
      Real.sqrt_sq dist_nonneg]
  have hS : dist ((program n).value f) (pt (ob ⊠ ((C₀).ghz X a t ⊠ amp o n))) ≤
      √(X.rate / 2 * ((2*t-a) ^ 2 + t ^ 2) / 2 ^ n) := by
    rw [carry (program n) hpt F f (fun _ => rfl), hpt.dist_eq, hF]
  have hp := product_perturb E (program n) (fun c => (U c).act)
    (fun c => Isometry.of_dist_eq (U c).dist_eq) f _ hS
  have hr : Product.repeatOn (belt P m) kG = (ob ⊠ pad o z n).point :=
    Presents.point s p (Presents.prod s p (cold s p _) (pad_point s p l w hx a (2*t-a) n) l)
  have hl : (fun ci : γ × Label n => (V ci).act (Product.repeatOn (belt P m) kG)) =
      fun ci => (U ci.1).act (f ci.2) := by
    funext ci
    rw [hV, hr, ← point_run_passive, ← hσ, run_par, run_id]
  rw [hl]
  exact hp

/-- The rate of the common product, from `ValuedProducts.full_rate`: the two heated slots
of widths `a` and `2t-a` cost at most `d + e ≤ R C`. -/
theorem template_rate (w : FlagTemplateLaws C₀) (hx : X.Warm) {a t d e R C : ℝ} (hd : 0 < d)
    (he : 0 < e) (ha : X.rate * a ^ 2 ≤ d ^ 2) (ht : X.rate * (2*t-a) ^ 2 ≤ e ^ 2)
    (hC : d + e ≤ R * C) (n : ℕ) : WireDecay.Rate (both s p X a (2*t-a) n) (R * C) := by
  have k := full_rate s p w hx a (2*t-a) hd he ha ht n
  have hp : 0 < d + e := add_pos hd he
  refine ⟨hp.trans_le hC, k.plays, fun q hq => ?_, fun q hq => ?_⟩
  · exact (k.outward q hq).trans (ArchDecay.widen hq hp.le hC)
  · exact (k.inward q hq).trans (ArchDecay.widen hq hp.le hC)

end
end SectionConjecture.LogBound.ValuedProducts
