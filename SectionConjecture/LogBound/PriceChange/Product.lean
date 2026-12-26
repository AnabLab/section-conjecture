import SectionConjecture.LogBound.PriceChange.Cell
import SectionConjecture.LogBound.ArchProducts.Input

/-!
# The common wire bank under a change of prices

Proof-TemplateProducts §§4–5. Changing prices away from the ultrafilter
leaves the generators and both directed call bounds unchanged. In particular
a bank built with a supported GHZ system can be used in the original cells
at the same rate. The first factor at width zero costs nothing.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence.Schanuel
open Presentation Circuit ShiftedLattice
open ScanReading (Product)
open ArchDecay (Rate)
open WireDecay (Bound)

variable {ι : Type} {W : Env ι} {p' : ∀ i, ThermalPrice.Thermal (W.t i)}
    (he : ∀ᶠ i in W.U, W.price i = p' i) [Sound] {X : ThermalReg W.thermalScale}

/-- Playing a generator is determined by the lattice of its song. -/
theorem cell_play (x : Cell W X) (g : ∀ i, Gen (X i)) :
    (cell he x).Play g ↔ x.Play g := by
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨hr, ?_⟩
    change lat he (Rep.song W X g hr).lat = lat he x.val at h
    exact le_antisymm ((lat_le he _ _).mp h.le) ((lat_le he _ _).mp h.ge)
  · rintro ⟨hr, h⟩
    exact ⟨hr, congrArg (lat he) h⟩

theorem cell_bound (x y : Cell W X) (d : ℝ) :
    Bound d (cell he x) (cell he y) ↔ Bound d x y := by
  simp only [Bound, cell_call]

/-- Change the price of a product, keeping every wire. -/
def product (F : Product W X) : Product (modify W p') X where
  wire := F.wire
  x := cell he F.x
  play := (cell_play he F.x _).mpr F.play

theorem product_rate (F : Product W X) (d : ℝ) :
    Rate (product he F) d ↔ Rate F d := by
  have hi := cell_bound he F.x (cellO W X) d
  have ho := cell_bound he (cellO W X) F.x d
  rw [cell_origin] at hi ho
  exact ⟨fun h => ⟨h.positive, hi.mp h.inward, ho.mp h.outward⟩,
    fun h => ⟨h.positive, hi.mpr h.inward, ho.mpr h.outward⟩⟩

/-- Use a product from the auxiliary price system in the original compiler. -/
def pullProduct (G : Product (modify W p') X) : Product W X where
  wire := G.wire
  x := (equiv he X).symm G.x
  play := by
    apply (cell_play he _ _).mp
    change ((equiv he X) ((equiv he X).symm G.x)).Play _
    rw [IsometryEquiv.apply_symm_apply]
    exact G.play

theorem cell_pullProduct (G : Product (modify W p') X) :
    cell he (pullProduct he G).x = G.x :=
  (equiv he X).apply_symm_apply G.x

theorem pullProduct_rate (G : Product (modify W p') X) (d : ℝ) :
    Rate (pullProduct he G) d ↔ Rate G d := by
  have hi := cell_bound he (pullProduct he G).x (cellO W X) d
  have ho := cell_bound he (cellO W X) (pullProduct he G).x d
  rw [cell_origin, cell_pullProduct] at hi ho
  exact ⟨fun h => ⟨h.positive, hi.mpr h.inward, ho.mpr h.outward⟩,
    fun h => ⟨h.positive, hi.mp h.inward, ho.mp h.outward⟩⟩

variable [HasCellAction] [HasInterchange]

/-- For the common input of the placed trees the width-zero factor is
passive. Only the wire of width `τ` enters the bound. -/
theorem pull_both_rate (G : GHZ.System (modify W p')) (hx : X.Warm)
    {τ d : ℝ} (hd : 0 < d) (ht : X.rate * τ ^ 2 ≤ d ^ 2) (n : ℕ) :
    Rate (pullProduct he (ArchProducts.both G hx 0 τ n)) d := by
  apply (pullProduct_rate he _ d).mpr
  have h := (ArchProducts.first_rate G hx τ hd ht n).passive X
  have e : (ArchProducts.both G hx 0 τ n).x =
      ((Product.origin (modify W p') X).prod (ArchProducts.bank G hx τ n)).x :=
    congrArg (fun x => x ⊠ (ArchProducts.bank G hx τ n).x) (G.ghz_zero X)
  refine ⟨hd, ?_, ?_⟩
  · rw [e]
    exact h.inward
  · rw [e]
    exact h.outward

end
end SectionConjecture.LogBound.PriceChange
