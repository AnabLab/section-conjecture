import SectionConjecture.LogBound.TapWindows.Rename
import SectionConjecture.LogBound.WindowReindex.Gate
import SectionConjecture.LogBound.WireDecay.Gates

/-!
# Gates, products and rates carried along a bijection of the ports

Lemma 22.1 (`lem:compile5`) at the receiver: the port bijection of
`blueprint/Proof-TemplateProducts.md` §5 (line 105). One bijection from the padded register to
the physical register is fixed before the receiver tuple and used for the wire rows, the
endpoint permutations and the last gates; it "preserves the origin, products and both directed
calls against the origin by simultaneous relabeling", so `Plays` and the rate transfer. This is
the identification of equally sized outputs by a permutation among the last gates (trmean.tex
74–81 and 86–88; Addendum, lines 1217 and 1221).

For a bijection `π i : R i ≃ T i` of the ports at each index:
* `ValuedAction.Gate.reindex`: both matrices of a gate conjugated by `π` (`reindex_mat`), with
  the same local bounds (`WireDecay.Within.reindex`). It carries permutation gates to the
  conjugate permutations (`reindex_perm`) and commutes with a passive factor (`reindex_passive`).
* `ValuedReading.Product.reindex`: the rows of each wire reordered by `π` (`Scored.Wire.reindex`),
  with the same port layouts, hence the same radii.
* At the receiver, `SmallSpaces.reindex` intertwines the actions (`ValuedAction.Gate.act_reindex`,
  from `WindowReindex.move`), fixes the origin (`SmallSpaces.reindex_origin`) and keeps the
  directed calls (`SmallSpaces.call_reindex`). It carries the point of a product to the point of
  the reindexed product (`ValuedReading.Product.point_reindex`, `repeatOn_reindex`), so `Plays`
  and `WireDecay.Rate` transfer (`plays_reindex`, `plays_of_reindex`, `WireDecay.Rate.reindex`).
-/

namespace SectionConjecture.LogBound

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open OAI.Analysis Schanuel.ShiftedLattice
open Matrix Filter
open scoped Classical Kronecker ValuedScan
open PeriodBounds Schanuel.Circuit

section General

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {R T : Reg ι}

/-- Two gates with the same matrices are equal. -/
theorem ValuedAction.Gate.ext {D G : ValuedAction.Gate W R} (h : ∀ i, D.mat i = G.mat i) :
    D = G := by
  obtain ⟨d, _⟩ := D
  obtain ⟨g, _⟩ := G
  congr
  funext i
  exact Units.ext (h i)

/-- **A gate carried along a bijection of the ports** (Proof-TemplateProducts §5, line 105:
the bijection is used for "all endpoint permutations and the final gates"; trmean.tex 78–79).
Both matrices are conjugated by `π i`, so the local bounds are those of the gate
(`MatrixHeight.LocalBound.submatrix`, as in `ValuedAction.Gate.perm_bound`). -/
def ValuedAction.Gate.reindex (π : ∀ i, R i ≃ T i) (D : ValuedAction.Gate W R) :
    ValuedAction.Gate W T where
  matrix i := ⟨(D.matrix i).val.submatrix (π i).symm (π i).symm,
    (D.matrix i).inv.submatrix (π i).symm (π i).symm,
    by rw [submatrix_mul_equiv, (D.matrix i).val_inv, submatrix_one_equiv],
    by rw [submatrix_mul_equiv, (D.matrix i).inv_val, submatrix_one_equiv]⟩
  bounds := by
    obtain ⟨c, h, k⟩ := D.bounds
    exact ⟨c, h.mono fun i hi => hi.submatrix (π i).symm.injective (π i).symm.injective,
      k.mono fun i hi => hi.submatrix (π i).symm.injective (π i).symm.injective⟩

/-- The entries of the carried gate at the relabelled ports. -/
theorem ValuedAction.Gate.reindex_mat (π : ∀ i, R i ≃ T i) (D : ValuedAction.Gate W R) (i : ι)
    (x y : R i) : (D.reindex π).mat i (π i x) (π i y) = D.mat i x y := by
  change (D.matrix i).val ((π i).symm (π i x)) ((π i).symm (π i y)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- **A permutation gate is carried to the conjugate permutation** (trmean.tex 76–79: the
permutations are absorbed in the gates, and the identification of outputs is a permutation
among the last gates). -/
theorem ValuedAction.Gate.reindex_perm (π : ∀ i, R i ≃ T i) (f : ∀ i, Equiv.Perm (R i)) :
    (ValuedAction.Gate.perm W R f).reindex π =
      ValuedAction.Gate.perm W T fun i => (π i).permCongr (f i) := by
  refine ValuedAction.Gate.ext fun i => ?_
  ext x y
  change PermutationMatrix.pmat ℂ (f i) ((π i).symm x) ((π i).symm y) =
    PermutationMatrix.pmat ℂ ((π i).permCongr (f i)) x y
  simp only [PermutationMatrix.pmat_apply', Equiv.permCongr_apply, Equiv.symm_apply_eq]
  exact if_congr Iff.rfl rfl rfl

/-- **The bijection is tensored by the identity on a passive factor** (Proof-TemplateProducts
§5, line 105: "tensoring by the identity on the belt"). -/
theorem ValuedAction.Gate.reindex_passive (π : ∀ i, R i ≃ T i) (S : Reg ι)
    (D : ValuedAction.Gate W R) :
    (D.passive S).reindex (fun i => (Equiv.refl (S i)).prodCongr (π i)) =
      (D.reindex π).passive S :=
  ValuedAction.Gate.ext fun _ => by
    ext ⟨a, x⟩ ⟨c, y⟩
    rfl

/-- **The bounds of a gate survive the relabeling** (Proof-TemplateProducts §5, line 94: "Each
direction of the gate estimate is unchanged by composition with a permutation"). -/
theorem WireDecay.Within.reindex {D : ValuedAction.Gate W R} {d : ℝ} (h : WireDecay.Within D d)
    (π : ∀ i, R i ≃ T i) : WireDecay.Within (D.reindex π) d :=
  ⟨h.1.mono fun i hi => hi.submatrix (π i).symm.injective (π i).symm.injective,
    h.2.mono fun i hi => hi.submatrix (π i).symm.injective (π i).symm.injective⟩

/-- **The product carried along a bijection of the ports** (Proof-TemplateProducts §5, line 105:
the bijection is used "for the wire rows" and "leaves the port layout in the original order").
The rows of each wire are reordered (`Scored.Wire.reindex`); the port layouts, hence the radii,
are unchanged. -/
def ValuedReading.Product.reindex (F : ValuedReading.Product W R) (π : ∀ i, R i ≃ T i) :
    ValuedReading.Product W T where
  wire i := (F.wire i).reindex (π i).symm
  rad := F.rad

/-- Reindexing the second factor of a tensor product is reindexing the product with the identity
on the first factor. -/
theorem ValuedReading.Product.prod_reindex {S : Reg ι} (E : ValuedReading.Product W S)
    (F : ValuedReading.Product W R) (π : ∀ i, R i ≃ T i) :
    E.prod (F.reindex π) = (E.prod F).reindex fun i => (Equiv.refl (S i)).prodCongr (π i) :=
  rfl

/-- The presentation of the reindexed product is the reindexed presentation, at the bulk of the
new register. -/
theorem ValuedReading.Product.lat_reindex [ValuedLatticeLaws] (F : ValuedReading.Product W R)
    (π : ∀ i, R i ≃ T i) (d : W.Fits R.bulk T.bulk) :
    (F.reindex π).native.lat = (F.native.lat.reindex T.toFrame π).rescale d := by
  rw [← ValuedPresentation.reindex_lat, ← ValuedPresentation.rescale_lat]
  unfold ValuedReading.Product.native ValuedReading.Product.reindex Scored.Wire.reindex
  dsimp only [ValuedPresentation.ofGen, ValuedPresentation.reindex, ValuedPresentation.rescale]
  congr 2
  funext i
  exact (TapWindows.rows _ _).symm

end General

section Receiver

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i)) {R T : Reg ι}

local notation "W" => b.envₚ s p

/-- **The relabeling intertwines a gate with the carried gate** (Proof-TemplateProducts §5, line
105; trmean.tex 76–79): `WindowReindex.move` for the conjugate matrices. -/
theorem ValuedAction.Gate.act_reindex (π : ∀ i, R i ≃ T i) (D : ValuedAction.Gate W R)
    (z : ValuedOriginComponent W R) :
    SmallSpaces.reindex s p R T π (D.act z) =
      (D.reindex π).act (SmallSpaces.reindex s p R T π z) :=
  WindowReindex.move s p π D (D.reindex π) (.of_forall fun i x y => (D.reindex_mat π i x y).symm) z

/-- The inverse relabeling. -/
theorem SmallSpaces.reindex_symm (π : ∀ i, R i ≃ T i) :
    (SmallSpaces.reindex s p R T π).symm = SmallSpaces.reindex s p T R fun i => (π i).symm :=
  rfl

/-- A gate pulled back along the relabeling acts through it: conjugation by the relabeling. -/
theorem ValuedAction.Gate.reindex_symm_act (π : ∀ i, R i ≃ T i) (G : ValuedAction.Gate W T)
    (z : ValuedOriginComponent W R) :
    (G.reindex fun i => (π i).symm).act z =
      (SmallSpaces.reindex s p R T π).symm (G.act (SmallSpaces.reindex s p R T π z)) := by
  rw [SmallSpaces.reindex_symm, ValuedAction.Gate.act_reindex, ← SmallSpaces.reindex_symm,
    IsometryEquiv.symm_apply_apply]

/-- **The relabeling fixes the origin** (Proof-TemplateProducts §5, line 105: "The identification
preserves the origin"): a permutation twist fixes the origin (`DisplacementLaws.fixes`). -/
theorem SmallSpaces.reindex_origin (π : ∀ i, R i ≃ T i) :
    SmallSpaces.reindex s p R T π (valuedComponentOrigin W R) = valuedComponentOrigin W T := by
  apply Component.ext
  rw [SmallSpaces.val_reindex]
  exact (DisplacementTheory.ok _).fixes (Twist.perm (X := R.safe _) (Y := T.safe _) π)
    (.of_on (.of_forall fun _ => .perm _)) (.of_on (.of_forall fun _ => .perm _))

/-- **The relabeling keeps the directed calls** (Proof-TemplateProducts §5, line 105: "both
directed calls against the origin by simultaneous relabeling"; `Twist.call_enter`). -/
theorem SmallSpaces.call_reindex (π : ∀ i, R i ≃ T i) (x y : ValuedOriginComponent W R) (q : ℝ) :
    call (SmallSpaces.reindex s p R T π x) (SmallSpaces.reindex s p R T π y) q = call x y q :=
  congrFun (Twist.call_enter (PriceSystem.frost b .full s p)
    (Twist.perm (X := R.safe _) (Y := T.safe _) π) ((AdmissibleGate.perm π).active _) x y) q

/-- The lattice of the reindexed product is the relabeled lattice. -/
theorem ValuedReading.Product.lat_reindex_move (F : ValuedReading.Product W R)
    (π : ∀ i, R i ≃ T i) :
    (F.reindex π).native.lat = (Twist.perm (X := R.safe _) (Y := T.safe _) π).move
      (PriceSystem.frost b .full s p) F.native.lat := by
  rw [ValuedReading.Product.lat_reindex F π
    (Pace.fits_of_eq (Twist.perm (X := R.safe (b.frost .full)) (Y := T.safe _) π).bulk_eq)]
  unfold Twist.move
  dsimp only [AmbientLattice.rescale, AmbientLattice.push, PriceSystem.split, ValuedScale.split]
  erw [← ValuedLattice.rescale_push]
  rfl

/-- **`Plays` transfers along the port bijection** (Proof-TemplateProducts §5, line 105: "Thus
both `Plays` and the rate transfer"). -/
theorem ValuedReading.Product.plays_reindex (π : ∀ i, R i ≃ T i) {F : ValuedReading.Product W R}
    (h : F.Plays) : (F.reindex π).Plays := by
  have k := (SmallSpaces.reindex s p R T π (F.point h)).same
  rw [SmallSpaces.val_reindex] at k
  unfold ValuedReading.Product.Plays
  rw [ValuedReading.Product.lat_reindex_move]
  exact k

/-- Conversely, `Plays` transfers back: the relabeling fixes the origin
(`SmallSpaces.reindex_origin`) and a twist keeps `Same` (`Twist.same_move`). -/
theorem ValuedReading.Product.plays_of_reindex (π : ∀ i, R i ≃ T i)
    {F : ValuedReading.Product W R} (h : (F.reindex π).Plays) : F.Plays := by
  unfold ValuedReading.Product.Plays at h ⊢
  rw [ValuedReading.Product.lat_reindex_move] at h
  have e := congrArg (fun z : ValuedOriginComponent W T => z.val)
    (SmallSpaces.reindex_origin s p π)
  rw [SmallSpaces.val_reindex, val_valuedComponentOrigin, val_valuedComponentOrigin] at e
  rw [← e] at h
  exact (Twist.same_move _ _ _ _).mp h

/-- **The point of the reindexed product is the relabeled point** (Proof-TemplateProducts §5,
line 105). -/
theorem ValuedReading.Product.point_reindex (π : ∀ i, R i ≃ T i) {F : ValuedReading.Product W R}
    (h : F.Plays) :
    (F.reindex π).point (ValuedReading.Product.plays_reindex s p π h) =
      SmallSpaces.reindex s p R T π (F.point h) :=
  Component.ext (ValuedReading.Product.lat_reindex_move s p F π)

/-- **The repeated input of the reindexed product is the relabeled repeated input**, with the
identity on the passive register (Proof-TemplateProducts §5, line 105: "tensoring by the identity
on the belt"; trmean.tex 76–77: origin registers appended). -/
theorem ValuedReading.Product.repeatOn_reindex (S : Reg ι) (π : ∀ i, R i ≃ T i)
    {F : ValuedReading.Product W R} (h : F.Plays) :
    ValuedReading.Product.repeatOn S (ValuedReading.Product.plays_reindex s p π h) =
      SmallSpaces.reindex s p (S.prod R) (S.prod T) (fun i => (Equiv.refl (S i)).prodCongr (π i))
        (ValuedReading.Product.repeatOn S h) := by
  apply Component.ext
  rw [SmallSpaces.val_reindex]
  change ((ValuedReading.Product.origin W S).prod (F.reindex π)).native.lat = _
  rw [ValuedReading.Product.prod_reindex, ValuedReading.Product.lat_reindex_move]
  rfl

/-- A one-sided exponential majorant survives the relabeling. -/
theorem WireDecay.Bound.reindex {d : ℝ} {x y : ValuedOriginComponent W R}
    (h : WireDecay.Bound d x y) (π : ∀ i, R i ≃ T i) :
    WireDecay.Bound d (SmallSpaces.reindex s p R T π x) (SmallSpaces.reindex s p R T π y) :=
  fun q hq => by
    rw [SmallSpaces.call_reindex]
    exact h q hq

/-- **The rate transfers along the port bijection** (Proof-TemplateProducts §5, line 105: "Thus
both `Plays` and the rate transfer"; the identification preserves the origin and both directed
calls against it). -/
theorem WireDecay.Rate.reindex {F : ValuedReading.Product W R} {d : ℝ} (h : WireDecay.Rate F d)
    (π : ∀ i, R i ≃ T i) : WireDecay.Rate (F.reindex π) d := by
  refine ⟨h.pos, ValuedReading.Product.plays_reindex s p π h.plays, ?_, ?_⟩
  · rw [ValuedReading.Product.point_reindex, ← SmallSpaces.reindex_origin s p π]
    exact h.outward.reindex s p π
  · rw [ValuedReading.Product.point_reindex, ← SmallSpaces.reindex_origin s p π]
    exact h.inward.reindex s p π

end Receiver

end
end SectionConjecture.LogBound
