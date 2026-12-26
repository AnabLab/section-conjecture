import SectionConjecture.LogBound.ScalarCopy.Full

/-!
# The relabeled product of the two measured lists

`Proof-ProbeGrids` §5, item 4 (blueprint, #2349): relabel the representatives of the two measured
lists by the actual labels and take their product. The measured product of a grid
(`Shear.Two.combined` of `ScalarCopy.Labels.two`) pulls the measurements of the two lists back
along the ordinary bijections `ScalarCopy.stereo` of the labels and then pulls their product back
along the ordinary regrouping `Shear.separate`. A pull-back along a bijection is the push-forward
along its inverse, which `RegisterModel.Rep.play` represents by the relabeling transposed to the
inverse; the product is represented by `RegisterModel.Rep.pack`.

* `ProbePairing.back`: the ordinary relabeling that represents the pull-back along an ordinary
  bijection;
* `ProbePairing.first_mirrors`, `ProbePairing.second_mirrors`, `ProbePairing.group_mirrors`: the
  transfers of `back` for the labels and for the regrouping are transposed to the inverses of
  `ScalarCopy.Labels.first`, `ScalarCopy.Labels.second` and `Shear.group`;
* `ProbePairing.product`: the ordinary product of two band points, relabeled by the labels;
* `ProbePairing.rep_product`, `ProbePairing.rep_product_cast`: its transfer represents the measured
  product as soon as the transfers of the two band points represent the measurements of the two
  lists.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet OAI.NumberTheory.Transcendence.Schanuel.Circuit

namespace SectionConjecture.LogBound.JointPlan.ProbePairing

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open ScalarCopy Shear
open Register (wire)

/-! ### Pull-backs along bijections -/

section Internal

variable [M : World] [Arith M] [RelabelKit M] {ρ : ★ ℝ} {a : ★ Arena} {t : Temp}
variable {b : RegisterModel ρ a t} {A B : Wire}

/-- The pull-back along a map with a two-sided inverse is the push-forward along the inverse. -/
theorem pull_eq_push {f : Hom A B} {g : Hom B A} (h₁ : g.comp f = .id A) (h₂ : f.comp g = .id B)
    (X : b.Obj B) : pull f X = push g X := by
  refine eq_of_forall_ge_iff fun Y => ?_
  rw [push_le, ← le_pull]
  constructor
  · intro hY
    calc X = pull g (pull f X) := by rw [← pull_comp, h₂, pull_id]
      _ ≤ pull g Y := pull_mono _ hY
  · intro hY
    calc pull f X ≤ pull f (pull g Y) := pull_mono _ hY
      _ = Y := by rw [← pull_comp, h₁, pull_id]

/-- A relabeling transposed to the inverse of `f` represents the pull-back along `f`. -/
theorem rep_pull_of_mirrors {f : Hom A B} {g : Hom B A} {e : Relabel B A} (hm : e.Mirrors g)
    (h₁ : g.comp f = .id A) (h₂ : f.comp g = .id B) {x : B.Register a} {X : b.Obj B}
    (hx : b.Rep x X) : b.Rep (e.play x) (pull f X) := by
  rw [pull_eq_push h₁ h₂]
  exact hx.play hm

end Internal

/-! ### Ordinary relabelings -/

/-- The ordinary relabeling transposed to the inverse of the ordinary bijection `φ`: it represents
the pull-back along `φ` (`rep_pull_of_mirrors`, `first_mirrors`). -/
def back {A B : DigitWindows.PairedData} (φ : A.W ≃+ B.W) : B.X ≃+ A.X :=
  (DigitWindows.PairedData.trIso B A φ.symm).symm

/-! ### The relabeled product -/

section Product

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]
variable {f : ∀ j, B j →+ A j} {I J : FI}

/-- `Shear.separate` as an ordinary bijection: it regroups the two copies of the combined label
into the two copies of each list. -/
def separateEquiv (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    (A × B) × (A × B) ≃+ (A × A) × (B × B) where
  toFun := separate A B
  invFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := (separate A B).map_add

/-- The regrouping of `Shear.group` as an ordinary bijection of the paired coordinates. -/
def groupEquiv (A B : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
    [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)] (i : ℕ) :
    (DigitWindows.PairedData.ofW (whole A B i)).W ≃+
      ((DigitWindows.PairedData.ofW (twice A i)).prod
        (DigitWindows.PairedData.ofW (twice B i))).W :=
  separateEquiv (A i) (B i)

/-- The first labels `ScalarCopy.Labels.first` as an ordinary bijection. -/
def firstEquiv (p : Labels f I J) (i : ℕ) :
    (DigitWindows.PairedData.ofW (twice A i)).W ≃+
      (Band.regionWire (p.region i) (FI.of (I.α ⊕ J.α))).W :=
  AddEquiv.ofBijective (stereo (p.left i).toAddMonoidHom) (stereo_bij (p.left i))

/-- The second labels `ScalarCopy.Labels.second` as an ordinary bijection. -/
def secondEquiv (p : Labels f I J) (i : ℕ) :
    (DigitWindows.PairedData.ofW (twice B i)).W ≃+ (Band.regionWire (p.region i) J).W :=
  AddEquiv.ofBijective (stereo (p.right i).toAddMonoidHom) (stereo_bij (p.right i))

omit [∀ j, Alphabet (B j)] in
/-- The transfer of `back` for the first labels is transposed to the inverse of
`ScalarCopy.Labels.first`. -/
theorem first_mirrors (p : Labels f I J) :
    ∀ᵂ M, ∀ i : ★ ℕ, ∃ e : Relabel ((p.band i).wire ((Labels.columns I).sum (Labels.columns J)))
      (wire (twice A) i), ☆(e = back (firstEquiv p i)) ∧
      ∃ g : Hom ((p.band i).wire ((Labels.columns I).sum (Labels.columns J))) (wire (twice A) i),
        e.Mirrors g ∧ g.comp (p.first i) = .id _ ∧ (p.first i).comp g = .id _ := by
  eventually M =>
  intro i
  unfold Labels.first Relabel.Mirrors Hom.comp Hom.id wire Band.wire Labels.columns Ix.sum
    Labels.band
  transfer +merge
  exact ⟨_, rfl, (firstEquiv p i).symm.toAddMonoidHom, AddMonoidHom.ext fun _ => rfl,
    AddMonoidHom.ext fun x => (firstEquiv p i).symm_apply_apply x,
    AddMonoidHom.ext fun x => (firstEquiv p i).apply_symm_apply x⟩

omit [∀ j, Alphabet (A j)] in
/-- The transfer of `back` for the second labels is transposed to the inverse of
`ScalarCopy.Labels.second`. -/
theorem second_mirrors (p : Labels f I J) :
    ∀ᵂ M, ∀ i : ★ ℕ, ∃ e : Relabel ((p.band i).wire (Labels.columns J)) (wire (twice B) i),
      ☆(e = back (secondEquiv p i)) ∧
      ∃ g : Hom ((p.band i).wire (Labels.columns J)) (wire (twice B) i),
        e.Mirrors g ∧ g.comp (p.second i) = .id _ ∧ (p.second i).comp g = .id _ := by
  eventually M =>
  intro i
  unfold Labels.second Relabel.Mirrors Hom.comp Hom.id wire Band.wire Labels.columns Labels.band
  transfer +merge
  exact ⟨_, rfl, (secondEquiv p i).symm.toAddMonoidHom, AddMonoidHom.ext fun _ => rfl,
    AddMonoidHom.ext fun x => (secondEquiv p i).symm_apply_apply x,
    AddMonoidHom.ext fun x => (secondEquiv p i).apply_symm_apply x⟩

/-- The transfer of `back` for the regrouping is transposed to the inverse of `Shear.group`. -/
theorem group_mirrors (A B : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
    [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)] :
    ∀ᵂ M, ∀ i : ★ ℕ, ∃ e : Relabel ((wire (twice A) i).prod (wire (twice B) i))
      (wire (whole A B) i), ☆(e = back (groupEquiv A B i)) ∧
      ∃ g : Hom ((wire (twice A) i).prod (wire (twice B) i)) (wire (whole A B) i),
        e.Mirrors g ∧ g.comp (group A B i) = .id _ ∧ (group A B i).comp g = .id _ := by
  eventually M =>
  intro i
  unfold group Relabel.Mirrors Hom.comp Hom.id wire Wire.prod
  transfer +merge
  exact ⟨_, rfl, (groupEquiv A B i).symm.toAddMonoidHom, AddMonoidHom.ext fun _ => rfl,
    AddMonoidHom.ext fun x => (groupEquiv A B i).symm_apply_apply x,
    AddMonoidHom.ext fun x => (groupEquiv A B i).apply_symm_apply x⟩

/-- `Proof-ProbeGrids` §5, item 4: the ordinary product of a band point `x` of the full list and a
band point `y` of the scalar sublist, relabeled by the labels `p`. -/
def product (p : Labels f I J) (i : ℕ) {c : Arena}
    (x : c (Band.regionWire (p.region i) (FI.of (I.α ⊕ J.α))).X)
    (y : c (Band.regionWire (p.region i) J).X) : c (DigitWindows.PairedData.ofW (whole A B i)).X :=
  Schanuel.Circuit.run (back (groupEquiv A B i)).toEquiv
    (Schanuel.Circuit.run (back (firstEquiv p i)).toEquiv x ⊠
      Schanuel.Circuit.run (back (secondEquiv p i)).toEquiv y)

/-- `Proof-ProbeGrids` §5, item 4: if the transfers of the ordinary band points `x` and `y`
represent objects `X` of the full band wire and `Y` of the band wire of the scalar sublist, then
the transfer of their relabeled product represents the product of `X` and `Y` pulled back along
the labels and regrouped, as in `Shear.Two.combined` of `ScalarCopy.Labels.two`. -/
theorem rep_product (p : Labels f I J) (E : ℕ → Engine)
    (x : ∀ i, (E i).arena (Band.regionWire (p.region i) (FI.of (I.α ⊕ J.α))).X)
    (y : ∀ i, (E i).arena (Band.regionWire (p.region i) J).X) :
    ∀ᵂ M, ∀ [Arith M] [RelabelKit M] [PackKit M] (i : ★ ℕ) {ρ : ★ ℝ} {t : Temp}
      {b : RegisterModel ρ (engineArena ☆(E i)) t}
      {X : b.Obj ((p.band i).wire ((Labels.columns I).sum (Labels.columns J)))}
      {Y : b.Obj ((p.band i).wire (Labels.columns J))},
      b.Rep (☆(x i) : ((p.band i).wire ((Labels.columns I).sum (Labels.columns J))).Register
        (engineArena ☆(E i))) X →
      b.Rep (☆(y i) : ((p.band i).wire (Labels.columns J)).Register (engineArena ☆(E i))) Y →
      b.Rep (☆(product p i (x i) (y i)) : (wire (whole A B) i).Register (engineArena ☆(E i)))
        (pull (group A B i) (prod (pull (p.first i) X) (pull (p.second i) Y))) := by
  eventually M =>
  intro _ _ _ i ρ t b X Y hX hY
  obtain ⟨e₁, he₁, _, m₁, l₁, r₁⟩ := ‡(first_mirrors p) i
  obtain ⟨e₂, he₂, _, m₂, l₂, r₂⟩ := ‡(second_mirrors p) i
  obtain ⟨e₃, he₃, _, m₃, l₃, r₃⟩ := ‡(group_mirrors A B) i
  have r := rep_pull_of_mirrors m₃ l₃ r₃
    ((rep_pull_of_mirrors m₁ l₁ r₁ hX).pack (rep_pull_of_mirrors m₂ l₂ r₂ hY))
  have hp : (☆(product p i (x i) (y i)) : (wire (whole A B) i).Register (engineArena ☆(E i))) =
      e₃.play ((e₁.play (☆(x i) : ((p.band i).wire
        ((Labels.columns I).sum (Labels.columns J))).Register (engineArena ☆(E i)))).pack
        (e₂.play (☆(y i) : ((p.band i).wire (Labels.columns J)).Register
          (engineArena ☆(E i))))) := by
    unfold product Relabel.play Wire.Register.pack
    transfer +merge [he₁, he₂, he₃]
    subst he₁ he₂ he₃
    rfl
  rw [hp]
  exact r

/-- `rep_product` along an equality of arenas, as in `ProbeProducts.Reps`. -/
theorem rep_product_cast (p : Labels f I J) (E : ℕ → Engine)
    (x : ∀ i, (E i).arena (Band.regionWire (p.region i) (FI.of (I.α ⊕ J.α))).X)
    (y : ∀ i, (E i).arena (Band.regionWire (p.region i) J).X) :
    ∀ᵂ M, ∀ [Arith M] [RelabelKit M] [PackKit M] (i : ★ ℕ) {a : ★ Arena}
      (e : engineArena ☆(E i) = a)
      {ρ : ★ ℝ} {t : Temp} {b : RegisterModel ρ a t}
      {X : b.Obj ((p.band i).wire ((Labels.columns I).sum (Labels.columns J)))}
      {Y : b.Obj ((p.band i).wire (Labels.columns J))},
      b.Rep (cast (congrArg (fun a => ((p.band i).wire
        ((Labels.columns I).sum (Labels.columns J))).Register a) e) ☆(x i)) X →
      b.Rep (cast (congrArg (fun a => ((p.band i).wire (Labels.columns J)).Register a) e)
        ☆(y i)) Y →
      b.Rep (cast (congrArg (fun a => (wire (whole A B) i).Register a) e)
          ☆(product p i (x i) (y i)))
        (pull (group A B i) (prod (pull (p.first i) X) (pull (p.second i) Y))) := by
  eventually M =>
  intro _ _ _ i a e
  subst e
  exact ‡(rep_product p E x y) i

end Product

end

end SectionConjecture.LogBound.JointPlan.ProbePairing
