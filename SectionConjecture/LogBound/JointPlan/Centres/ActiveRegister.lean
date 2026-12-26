import SectionConjecture.LogBound.JointPlan.Centres.ProbePairing
import SectionConjecture.LogBound.MarkedWires.Diagonal

/-!
# The active register as a moving page and a scalar page

`Proof-ProbeGrids` §5, trmark 7–31, trrank 58–95; piece 2 of the joint family on #2098 (the
active register, `Link.e`). The relabeled product `ProbePairing.product` lives on the doubled
character register of the long and the short list. Undo the paired character relabelings and
regroup the columns, in both real copies, into

* the moving page: the columns `Z.moving` of the marked systems;
* the scalar page: `Z.duplicate`, the equations and both copies of the shared columns. The
  first copy of the shared columns and the duplicate and equation columns come from the long
  list, the second copy of the shared columns from the short list.

This happens before any restriction to the diagonal.

* `ActiveRegister.split`: the regrouping of the column labels.
* `ActiveRegister.stitchGate`, `ActiveRegister.reindexGate`: the character changes run by
  `Band.stitch` and mirroring `Band.reindex` (`reindexGate_mirrors`), with their transposes.
* `ActiveRegister.regroup`: the transposed regrouping of the two band registers;
  `regroup_apply`: it is the inverse regrouping of the column tags.
* `ActiveRegister.activeEquiv`: the additive identification of the doubled character register
  with the product of the moving and the scalar page (the field `e` of `Link`).
* `ActiveRegister.run_activeEquiv_product`: the relabeled product read through `activeEquiv` is
  the regrouped pair of the two band points (the tensor identity).
* `ActiveRegister.product_shift`, `ActiveRegister.run_activeEquiv_shift`: the shift commutes with
  the relabeled product and with `activeEquiv` (the shift identities).
* `ActiveRegister.longPerm` (`π`), `ActiveRegister.stitchedLong` (`long* = π (stitch (m ⊠ a₁))`),
  `ActiveRegister.stitchedScalar` (`stitch (a₁ ⊠ a₂)`), `run_regroup_stitchedLong` and
  `run_activeEquiv_shift_product`: for arbitrary unshifted band states `m`, `a₁`, `a₂`, the
  shifted relabeled product of `long*` and `a₂` read through `activeEquiv` is the shifted `m`
  next to the stitched shifted scalar states.
-/

set_option autoImplicit false

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid
open scoped Alphabet OAI.NumberTheory.Transcendence.Schanuel.Circuit

namespace SectionConjecture.LogBound.JointPlan.ActiveRegister

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open ScalarCopy Shear ProbePairing MarkedWires

variable (Z : Systems)

/-- The scalar labels: the duplicate columns, the equations and both copies of the shared
columns of `Z.shape`. -/
abbrev scalar : FI :=
  FI.of (((Z.duplicate.α ⊕ Z.equations.α) ⊕ Z.shape.shared.α) ⊕ Z.shape.shared.α)

/-- **The regrouping of the column labels** (trmark 7–31): the labels of the long list
followed by the labels of the short list are the moving labels followed by the scalar labels. -/
def split :
    (Z.shape.extra.α ⊕ Z.shape.shared.α) ⊕ Z.shape.shared.α ≃ Z.moving.α ⊕ (scalar Z).α where
  toFun
    | .inl (.inl (.inl (.inl a))) => .inl a
    | .inl (.inl (.inl (.inr a))) => .inr (.inl (.inl (.inl a)))
    | .inl (.inl (.inr a)) => .inr (.inl (.inl (.inr a)))
    | .inl (.inr a) => .inr (.inl (.inr a))
    | .inr a => .inr (.inr a)
  invFun
    | .inl a => .inl (.inl (.inl (.inl a)))
    | .inr (.inl (.inl (.inl a))) => .inl (.inl (.inl (.inr a)))
    | .inr (.inl (.inl (.inr a))) => .inl (.inl (.inr a))
    | .inr (.inl (.inr a)) => .inl (.inr a)
    | .inr (.inr a) => .inr a
  left_inv := by rintro ((((_ | _) | _) | _) | _) <;> rfl
  right_inv := by rintro (_ | ((_ | _) | _) | _) <;> rfl

variable (K : Region)

/-- **The stitch gate**: two column tags side by side are one column tag on the sum of the
labels. `Band.stitch` runs exactly this gate (`Grid/Band/Exchange.lean`). -/
def stitchGate (I J : Type) : CTag I K × CTag J K ≃+ CTag (I ⊕ J) K :=
  (K.sumCLabels I J).symm

/-- **The reindexing gate**: relabel the columns of a column tag along `σ`, in both real copies.
It mirrors `Band.reindex σ` (`reindexGate_mirrors`). -/
def reindexGate {I J : Type} (σ : I ≃ J) : CTag I K ≃+ CTag J K where
  toFun x a := x (σ.symm a.1, a.2)
  invFun y a := y (σ a.1, a.2)
  left_inv x := funext fun a => by simp
  right_inv y := funext fun a => by simp
  map_add' _ _ := rfl

/-- `reindexGate σ` mirrors `Band.reindex σ = K.zMap (basisMap σ)`: the transpose of the integer
matrix map of `σ` is the inverse of the reindexing gate (the standard form of
`Relabel.Mirrors (K.reindex σ)`). -/
theorem reindexGate_mirrors {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (σ : I ≃ J) :
    PairedData.tr (PairedData.stereo I K) (PairedData.stereo J K)
      (copZ K (MatrixApprox.basisMap ℤ σ)) = (reindexGate K σ).symm.toAddMonoidHom := by
  rw [PairedData.tr_copZ]
  refine AddMonoidHom.ext fun x => funext fun ⟨i, b⟩ => ?_
  change copZ K _ x (i, b) = x (σ i, b)
  rw [copZ_apply, mv_dbl]
  simp [OAI.NumberTheory.Transcendence.mv_apply, MatrixApprox.basisMap_apply]

/-- The transpose of the reindexing gate is its inverse. -/
theorem tr_reindexGate {I J : Type} [Fintype I] [Fintype J] (σ : I ≃ J) :
    PairedData.tr (PairedData.stereo I K) (PairedData.stereo J K)
      (reindexGate K σ).toAddMonoidHom = (reindexGate K σ).symm.toAddMonoidHom := by
  refine (PairedData.tr_eq_iff ..).mpr fun x w => ?_
  rw [PairedData.char_pi, PairedData.char_pi,
    ← Equiv.sum_comp (σ.prodCongr (Equiv.refl Bool))]
  refine Finset.sum_congr rfl fun ⟨i, b⟩ _ => ?_
  change _ = (PairedData.wordSigned b K).char (x (σ i, b)) (w (σ.symm (σ i), b))
  rw [Equiv.symm_apply_apply]
  rfl

/-- The transpose of the stitch gate is its inverse. -/
theorem tr_stitchGate (I J : Type) [Fintype I] [Fintype J] :
    PairedData.tr ((PairedData.stereo I K).prod (PairedData.stereo J K))
      (PairedData.stereo (I ⊕ J) K) (stitchGate K I J).toAddMonoidHom =
      (stitchGate K I J).symm.toAddMonoidHom := by
  refine (PairedData.tr_eq_iff ..).mpr fun x w => ?_
  rw [PairedData.char_prod, PairedData.char_pi, PairedData.char_pi, PairedData.char_pi,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
  rfl

/-- The transpose of the inverse stitch gate is the stitch gate. -/
theorem tr_stitchGate_symm (I J : Type) [Fintype I] [Fintype J] :
    PairedData.tr (PairedData.stereo (I ⊕ J) K)
      ((PairedData.stereo I K).prod (PairedData.stereo J K))
      (stitchGate K I J).symm.toAddMonoidHom = (stitchGate K I J).toAddMonoidHom := by
  refine (PairedData.tr_eq_iff ..).mpr fun x w => ?_
  rw [PairedData.char_prod, PairedData.char_pi, PairedData.char_pi, PairedData.char_pi,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
  rfl

/-- The regrouping of the two band wires: the moving and the scalar tags are the tags of the
long and the short list. -/
def regroupW :
    ((Band.regionWire K Z.moving).prod (Band.regionWire K (scalar Z))).W ≃+
      ((Band.regionWire K (FI.of (Z.shape.extra.α ⊕ Z.shape.shared.α))).prod
        (Band.regionWire K Z.shape.shared)).W :=
  ((stitchGate K Z.moving.α (scalar Z).α).trans (reindexGate K (split Z).symm)).trans
    (stitchGate K (Z.shape.extra.α ⊕ Z.shape.shared.α) Z.shape.shared.α).symm

/-- **The transposed regrouping** of the two band registers: a pair of band points of the long
and of the short list is a pair of points of the moving and of the scalar page. -/
def regroup :
    ((Band.regionWire K (FI.of (Z.shape.extra.α ⊕ Z.shape.shared.α))).prod
        (Band.regionWire K Z.shape.shared)).X ≃+
      ((Band.regionWire K Z.moving).prod (Band.regionWire K (scalar Z))).X :=
  PairedData.trIso _ _ (regroupW Z K)

/-- The transposed regrouping is the inverse of the regrouping of the wires: in both real
copies the pairing of the band registers is the coordinatewise one. -/
theorem regroup_apply
    (x : ((Band.regionWire K (FI.of (Z.shape.extra.α ⊕ Z.shape.shared.α))).prod
        (Band.regionWire K Z.shape.shared)).X) :
    regroup Z K x = (regroupW Z K).symm x := by
  have h₁ := (PairedData.tr_eq_iff _ _ _ _).mp (tr_stitchGate K Z.moving.α (scalar Z).α)
  have h₂ := (PairedData.tr_eq_iff _ _ _ _).mp (tr_reindexGate K (split Z).symm)
  have h₃ := (PairedData.tr_eq_iff _ _ _ _).mp
    (tr_stitchGate_symm K (Z.shape.extra.α ⊕ Z.shape.shared.α) Z.shape.shared.α)
  have key : PairedData.tr _ _ (regroupW Z K).toAddMonoidHom =
      (regroupW Z K).symm.toAddMonoidHom :=
    (PairedData.tr_eq_iff _ _ _ _).mpr fun x w => ((h₁ _ w).trans (h₂ _ _)).trans (h₃ x _)
  exact DFunLike.congr_fun key x

/-- The scalar labels of the long list: the duplicate columns, the equations and the first copy
of the shared columns (`A₁`). -/
abbrev longScalar : FI :=
  FI.of ((Z.duplicate.α ⊕ Z.equations.α) ⊕ Z.shape.shared.α)

/-- **The rebracketing `π`** of the long labels: the moving labels followed by the scalar labels
of the long list are the labels `Z.shape.extra ⊕ Z.shape.shared` of the long list. -/
def longPerm : Z.moving.α ⊕ (longScalar Z).α ≃ Z.shape.extra.α ⊕ Z.shape.shared.α where
  toFun
    | .inl a => .inl (.inl (.inl a))
    | .inr (.inl (.inl a)) => .inl (.inl (.inr a))
    | .inr (.inl (.inr a)) => .inl (.inr a)
    | .inr (.inr a) => .inr a
  invFun
    | .inl (.inl (.inl a)) => .inl a
    | .inl (.inl (.inr a)) => .inr (.inl (.inl a))
    | .inl (.inr a) => .inr (.inl (.inr a))
    | .inr a => .inr (.inr a)
  left_inv := by rintro (_ | ((_ | _) | _)) <;> rfl
  right_inv := by rintro (((_ | _) | _) | _) <;> rfl

/-- **The regrouping of a stitched long point** at the level of column tags: stitch a moving and
a long scalar tag, rebracket along `π`, put the short tag next to it and regroup; the result is
the moving tag and the stitched scalar tags. -/
theorem regroup_stitch (u : CTag Z.moving.α K) (v : CTag (longScalar Z).α K)
    (w : CTag Z.shape.shared.α K) :
    regroup Z K (reindexGate K (longPerm Z) (stitchGate K _ _ (u, v)), w) =
      (u, stitchGate K (longScalar Z).α Z.shape.shared.α (v, w)) := by
  rw [regroup_apply]
  refine Prod.ext (funext fun ⟨a, b⟩ => rfl) (funext fun ⟨a, b⟩ => ?_)
  rcases a with (((_ | _) | _) | _) <;> rfl

section Points

variable {c : Arena}

/-- **The long point** `long* = rebracket π (stitch (m ⊠ a₁))` of a moving band state `m` and a
long scalar band state `a₁`: the stitch is the gate of `Band.stitch`, the rebracketing the gate
mirroring `Band.reindex π`. -/
def stitchedLong (m : c (Band.regionWire K Z.moving).X)
    (a₁ : c (Band.regionWire K (longScalar Z)).X) :
    c (Band.regionWire K (FI.of (Z.shape.extra.α ⊕ Z.shape.shared.α))).X :=
  Schanuel.Circuit.run (reindexGate K (longPerm Z)).toEquiv
    (Schanuel.Circuit.run (stitchGate K Z.moving.α (longScalar Z).α).toEquiv (m ⊠ a₁))

/-- **The scalar point**: the long scalar band state `a₁` stitched with the short band state
`a₂`, a state of the scalar page. -/
def stitchedScalar (a₁ : c (Band.regionWire K (longScalar Z)).X)
    (a₂ : c (Band.regionWire K Z.shape.shared).X) : c (Band.regionWire K (scalar Z)).X :=
  Schanuel.Circuit.run (stitchGate K (longScalar Z).α Z.shape.shared.α).toEquiv (a₁ ⊠ a₂)

/-- **The regrouping of the long point**: the regrouped pair of the long point and a short band
state is the moving band state next to the scalar point. -/
theorem run_regroup_stitchedLong (m : c (Band.regionWire K Z.moving).X)
    (a₁ : c (Band.regionWire K (longScalar Z)).X) (a₂ : c (Band.regionWire K Z.shape.shared).X) :
    Schanuel.Circuit.run (regroup Z K).toEquiv (stitchedLong Z K m a₁ ⊠ a₂) =
      m ⊠ stitchedScalar Z K a₁ a₂ := by
  have h : ((((stitchGate K Z.moving.α (longScalar Z).α).toEquiv.trans
      (reindexGate K (longPerm Z)).toEquiv).prodCongr
        (Equiv.refl (CTag Z.shape.shared.α K))).trans (regroup Z K).toEquiv) =
      (Equiv.prodAssoc _ _ _).trans ((Equiv.refl (CTag Z.moving.α K)).prodCongr
        (stitchGate K (longScalar Z).α Z.shape.shared.α).toEquiv) :=
    Equiv.ext fun ⟨⟨u, v⟩, w⟩ => regroup_stitch Z K u v w
  calc Schanuel.Circuit.run (regroup Z K).toEquiv (stitchedLong Z K m a₁ ⊠ a₂)
      = Schanuel.Circuit.run ((((stitchGate K Z.moving.α (longScalar Z).α).toEquiv ⨟
          (reindexGate K (longPerm Z)).toEquiv) ⨷ Schanuel.Circuit.GateSystem.idG) ⨟
            (regroup Z K).toEquiv) ((m ⊠ a₁) ⊠ a₂) := by
        rw [Schanuel.Circuit.run_seq, Schanuel.Circuit.run_par, Schanuel.Circuit.run_seq,
          Schanuel.Circuit.run_id, stitchedLong]
    _ = Schanuel.Circuit.run (Schanuel.Circuit.GateSystem.assocG ⨟
          (Schanuel.Circuit.GateSystem.idG ⨷
            (stitchGate K (longScalar Z).α Z.shape.shared.α).toEquiv)) ((m ⊠ a₁) ⊠ a₂) :=
        congrArg (fun g => Schanuel.Circuit.run g ((m ⊠ a₁) ⊠ a₂)) h
    _ = m ⊠ stitchedScalar Z K a₁ a₂ := by
        rw [Schanuel.Circuit.run_seq, Schanuel.Circuit.run_assoc, Schanuel.Circuit.run_par,
          Schanuel.Circuit.run_id, stitchedScalar]

/-- The long point commutes with the shift. -/
theorem stitchedLong_shift (m : c (Band.regionWire K Z.moving).X)
    (a₁ : c (Band.regionWire K (longScalar Z)).X) (t : ℝ) :
    stitchedLong Z K (c.shift m t) (c.shift a₁ t) = c.shift (stitchedLong Z K m a₁) t := by
  rw [stitchedLong, stitchedLong, ← c.shift_pack, c.run_shift, c.run_shift]

end Points

section Labels

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
  [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)] {f : ∀ j, B j →+ A j}
  (p : Labels f Z.shape.extra Z.shape.shared) (i : ℕ)

/-- **The active register** (`Link.e`; `Proof-ProbeGrids` §5, trrank 58–95): undo the paired
character relabelings of `ProbePairing.product` and regroup the columns into the moving and the
scalar page, in both real copies. -/
def activeEquiv :
    (PairedData.ofW (whole A B i)).X ≃+
      (Band.regionWire (p.region i) Z.moving).X × (Band.regionWire (p.region i) (scalar Z)).X :=
  ((back (groupEquiv A B i)).symm.trans
    ((back (firstEquiv p i)).symm.prodCongr (back (secondEquiv p i)).symm)).trans
      (regroup Z (p.region i))

/-- **The tensor identity**: the relabeled product of a band point `x` of the long list and a
band point `y` of the short list, read through `activeEquiv`, is the regrouped pair `x ⊠ y`. -/
theorem run_activeEquiv_product {c : Arena}
    (x : c (Band.regionWire (p.region i) (FI.of (Z.shape.extra.α ⊕ Z.shape.shared.α))).X)
    (y : c (Band.regionWire (p.region i) Z.shape.shared).X) :
    Schanuel.Circuit.run (activeEquiv Z p i).toEquiv (product p i x y) =
      Schanuel.Circuit.run (regroup Z (p.region i)).toEquiv (x ⊠ y) := by
  show Schanuel.Circuit.run
      ((Schanuel.Circuit.GateSystem.invG (back (groupEquiv A B i)).toEquiv ⨟
        (Schanuel.Circuit.GateSystem.invG (back (firstEquiv p i)).toEquiv ⨷
          Schanuel.Circuit.GateSystem.invG (back (secondEquiv p i)).toEquiv)) ⨟
        (regroup Z (p.region i)).toEquiv)
      (Schanuel.Circuit.run (back (groupEquiv A B i)).toEquiv
        (Schanuel.Circuit.run (back (firstEquiv p i)).toEquiv x ⊠
          Schanuel.Circuit.run (back (secondEquiv p i)).toEquiv y)) = _
  rw [Schanuel.Circuit.run_seq, Schanuel.Circuit.run_seq, Schanuel.Circuit.run_inv,
    Schanuel.Circuit.run_par, Schanuel.Circuit.run_inv, Schanuel.Circuit.run_inv]

/-- **The shift identity for the product**: shifting both band points shifts their relabeled
product. -/
theorem product_shift {c : Arena}
    (x : c (Band.regionWire (p.region i) (FI.of (Z.shape.extra.α ⊕ Z.shape.shared.α))).X)
    (y : c (Band.regionWire (p.region i) Z.shape.shared).X) (t : ℝ) :
    product p i (c.shift x t) (c.shift y t) = c.shift (product p i x y) t := by
  rw [product, product, c.run_shift, c.run_shift, ← c.shift_pack, c.run_shift]

/-- **The shift identity for the active register**: `activeEquiv` commutes with the shift. -/
theorem run_activeEquiv_shift {c : Arena} (x : c (PairedData.ofW (whole A B i)).X) (t : ℝ) :
    Schanuel.Circuit.run (activeEquiv Z p i).toEquiv (c.shift x t) =
      c.shift (Schanuel.Circuit.run (activeEquiv Z p i).toEquiv x) t :=
  c.run_shift _ x t

/-- **The active register on the stitched points** (oai-miner, #2098): for unshifted band
states `m` (moving), `a₁` (long scalar) and `a₂` (short), shift the relabeled product of the long
point and `a₂`; read through `activeEquiv` it is the shifted moving state next to the stitched
shifted scalar states. -/
theorem run_activeEquiv_shift_product {c : Arena}
    (m : c (Band.regionWire (p.region i) Z.moving).X)
    (a₁ : c (Band.regionWire (p.region i) (longScalar Z)).X)
    (a₂ : c (Band.regionWire (p.region i) Z.shape.shared).X) (t : ℝ) :
    Schanuel.Circuit.run (activeEquiv Z p i).toEquiv
        (c.shift (product p i (stitchedLong Z (p.region i) m a₁) a₂) t) =
      c.shift m t ⊠ Schanuel.Circuit.run
        (stitchGate (p.region i) (longScalar Z).α Z.shape.shared.α).toEquiv
          (c.shift (a₁ ⊠ a₂) t) := by
  rw [← product_shift, run_activeEquiv_product, ← stitchedLong_shift, c.shift_pack,
    run_regroup_stitchedLong]
  rfl

/-- The same identity with the output shift applied once. -/
theorem run_activeEquiv_shift_product' {c : Arena}
    (m : c (Band.regionWire (p.region i) Z.moving).X)
    (a₁ : c (Band.regionWire (p.region i) (longScalar Z)).X)
    (a₂ : c (Band.regionWire (p.region i) Z.shape.shared).X) (t : ℝ) :
    Schanuel.Circuit.run (activeEquiv Z p i).toEquiv
        (c.shift (product p i (stitchedLong Z (p.region i) m a₁) a₂) t) =
      c.shift (m ⊠ stitchedScalar Z (p.region i) a₁ a₂) t := by
  rw [run_activeEquiv_shift_product, c.run_shift, c.shift_pack]
  rfl

end Labels

end
end SectionConjecture.LogBound.JointPlan.ActiveRegister
