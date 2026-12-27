import SectionConjecture.LogBound.ArchProducts.Input
import SectionConjecture.LogBound.ScanReading.Clipping

/-!
# The template tree at the complex place

Addendum, Lemma 22.1 (W1)–(W4). Substitute the placement program into a tree of
leaf gates. The leaf `(c, i)` runs the placement gate `i` on the padded template and then
the leaf gate `U c` on the belt and the active register. Its value at the common product
`both a (2t-a) n` is within the placement error of the tree evaluated at the gated copies
of the template of width `a ≤ t`, with the padding at the origin.
-/

namespace SectionConjecture.LogBound.ArchProducts

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice Schanuel.Window
open PlacementMean
open ScanReading (Product enter_eq)

variable {ι γ : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    [Presentation.Sound] [HasCellAction] [HasInterchange]
    (T : GHZ.System W) (hx : X.Warm) {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- The gate of the leaf `(c, i)` of the product tree: the placement gate `i` of the
shear `s` on the padded register, then the leaf gate `U c` on the belt and the active
register. -/
def templateGate (U : γ → (beltP P m ◇ X ⇝ beltP P m ◇ X)) (s : X ◇ X ⇝ X ◇ X) (n : ℕ)
    (ci : γ × Label n) : beltP P m ◇ (X ◇ ampR X n) ⇝ beltP P m ◇ (X ◇ ampR X n) :=
  (idG ⨷ operators s n ci.2) ⨟ (invG assocG ⨟ (U ci.1 ⨷ idG) ⨟ assocG)

omit [HasInterchange] in
/-- A leaf gate acts as the placement gate followed by the reassociated leaf gate. -/
theorem run_templateGate (U : γ → (beltP P m ◇ X ⇝ beltP P m ◇ X)) (s : X ◇ X ⇝ X ◇ X)
    (n : ℕ) (ci : γ × Label n) (b : Cell W (beltP P m)) (y : Cell W (X ◇ ampR X n)) :
    run (templateGate U s n ci) (b ⊠ y) =
      run (invG assocG ⨟ (U ci.1 ⨷ idG) ⨟ assocG) (b ⊠ run (operators s n ci.2) y) := by
  rw [templateGate, run_seq, run_par, run_id]

include hx in
/-- Lemma 22.1 (W1)–(W4) at the complex place, Addendum §`ss:L221`. Let `E` be a tree of
leaf gates `U c`, and let the leaf `(c, i)` of `product E (program n)` act as `templateGate`.
At the common product `both a (2t-a) n` behind the belt origin, the value of the product
tree is within `√(X.rate/2·((2t-a)²+t²)/2ⁿ)` of the value of `E` at the gated copies of
the template `ghz X a t`, padded with the origin and reassociated.

The gates `V` only need to act as `templateGate`, so that the clipping letter may be the
literal identity. -/
theorem template_tree (c : ∀ i, GHZ.Config (X i)) {a t : ℝ} (h : a ≤ t) (n : ℕ)
    (E : SignalTerms.Tree γ) (U : γ → (beltP P m ◇ X ⇝ beltP P m ◇ X))
    (V : γ × Label n → (beltP P m ◇ (X ◇ ampR X n) ⇝ beltP P m ◇ (X ◇ ampR X n)))
    (hV : ∀ ci y, (V ci).enter y = (templateGate U (GHZ.shear X c) n ci).enter y) :
    dist ((product E (program n)).value fun ci =>
        (V ci).enter ((Product.origin W (beltP P m)).prod (both T hx a (2*t-a) n)).x)
      (run assocG (E.value (fun c => (U c).enter (cellO W (beltP P m) ⊠ T.ghz X a t)) ⊠
        amp (cellO W X) n)) ≤
      √(X.rate / 2 * ((2*t-a) ^ 2 + t ^ 2) / 2 ^ n) := by
  set o := cellO W X
  set b := cellO W (beltP P m)
  set z := T.ghz X a a ⊠ T.ghz X (2*t-a) (2*t-a)
  let g : γ → Cell W (beltP P m ◇ (X ◇ ampR X n)) → Cell W (beltP P m ◇ (X ◇ ampR X n)) :=
    fun c => run (invG assocG ⨟ (U c ⨷ idG) ⨟ assocG)
  let f : Label n → Cell W (beltP P m ◇ (X ◇ ampR X n)) :=
    fun i => b ⊠ run (operators (GHZ.shear X c) n i) (pad o z n)
  have hS : dist ((program n).value f) (b ⊠ (T.ghz X a t ⊠ amp o n)) ≤
      √(X.rate / 2 * ((2*t-a) ^ 2 + t ^ 2) / 2 ^ n) := by
    rw [carry (program n) (isometry_pack_left b) _ f (fun _ => rfl),
      (isometry_pack_left b).dist_eq, ← TemplateWires.complex T hx c h n]
    exact (Real.sqrt_sq dist_nonneg).ge
  have hp := product_perturb E (program n) g (fun _ => isometry_run _) f _ hS
  have hl : (fun ci : γ × Label n =>
      (V ci).enter ((Product.origin W (beltP P m)).prod (both T hx a (2*t-a) n)).x) =
      fun ci => g ci.1 (f ci.2) := by
    funext ci
    rw [hV, enter_eq]
    change run _ (b ⊠ (both T hx a (2*t-a) n).x) = _
    rw [pad_point, run_templateGate]
  have hr : E.value (fun c => g c (b ⊠ (T.ghz X a t ⊠ amp o n))) =
      run assocG (E.value (fun c => (U c).enter (b ⊠ T.ghz X a t)) ⊠ amp o n) := by
    refine carry E ((isometry_run assocG).comp (isometry_pack_right (amp o n))) _ _ ?_
    intro c
    simp only [g, Function.comp_apply, enter_eq]
    rw [run_seq, run_seq, run_inv_assoc, run_par, run_id]
  rw [hl, ← hr]
  exact hp

include hx in
/-- The rate of the common product, from `ArchProducts.full_rate`: the two heated slots
of widths `a` and `2t-a` cost at most `d + e ≤ R C`. -/
theorem template_rate {a t d e R C : ℝ} (hd : 0 < d) (he : 0 < e)
    (ha : X.rate * a ^ 2 ≤ d ^ 2) (ht : X.rate * (2*t-a) ^ 2 ≤ e ^ 2) (hC : d + e ≤ R * C)
    (n : ℕ) : ArchDecay.Rate (both T hx a (2*t-a) n) (R * C) := by
  have k := full_rate T hx a (2*t-a) hd he ha ht n
  have hp : 0 < d + e := add_pos hd he
  refine ⟨hp.trans_le hC, fun q hq => ?_, fun q hq => ?_⟩
  · exact (k.inward q hq).trans (ArchDecay.widen hq hp.le hC)
  · exact (k.outward q hq).trans (ArchDecay.widen hq hp.le hC)

end
end SectionConjecture.LogBound.ArchProducts
