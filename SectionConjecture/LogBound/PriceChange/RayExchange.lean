import SectionConjecture.LogBound.PriceChange.UniformInputs
import SectionConjecture.LogBound.PriceChange.DigitRead
import SectionConjecture.LogBound.PriceChange.UniformJoint

/-!
# A common reference before the final permutation

Trmark 306–325 and trmean 190–202. Keep the marked instruction on the
same registers and use one permutation of the entire reference for the
change of marking. It is computed from the two relative changes on
the prepared alphabets before the prescribed ray or price system.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation HodgeBounds
open LeafTemplates PassiveWindows AdmissibleGate.PermTrace
open scoped Alphabet

open LeafLinks RecoveryOrders
open OAI.AlgebraicGeometry.ZilberPink
open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)
open scoped Grid

section Arithmetic

variable {ι : Type} (l : ι → ℕ)
    {X Y Z : Type} [PeriodBounds.Alphabet X] [PeriodBounds.Alphabet Y] [PeriodBounds.Alphabet Z]
    (U V : Type) [PeriodBounds.Alphabet U] [PeriodBounds.Alphabet V]
    (A B T : Reg ι)

/-- Place the ray and both ancillary pages into the two reference
registers. All mode factors stay at the origin. -/
def rayPorts (E : Z ≃ X × Y) (i : ι) :
    ((rowReg l Z i × (rowReg l U i × rowReg l V i)) × (A i × B i)) × T i ≃
      (rowReg l (X × U) i × A i) × T i × (rowReg l (Y × V) i × B i) :=
  let p := (rowMap l E i).trans (rowZip l X Y i).symm
  let f := ((p.prodCongr (Equiv.refl (rowReg l U i × rowReg l V i))).trans
    (Equiv.prodProdProdComm ..)).trans ((rowZip l X U i).prodCongr (rowZip l Y V i))
  let g := (f.prodCongr (Equiv.refl (A i × B i))).trans (Equiv.prodProdProdComm ..)
  ((g.prodCongr (Equiv.refl (T i))).trans (Equiv.prodAssoc ..)).trans
    ((Equiv.refl _).prodCongr (Equiv.prodComm ..))

/-- Change the active identification at each slot. The only inputs are
the arithmetic registers and the two active identifications. -/
def rayPermutation (E E' : Z ≃ X × Y) (i : ι) :=
  (rayPorts l U V A B T E i).symm.trans (rayPorts l U V A B T E' i)

/-- Common changes of names on the source cancel exactly. -/
theorem rayPermutation_precompose {Z' : Type} [PeriodBounds.Alphabet Z']
    (E E' : Z ≃ X × Y) (f : Z' ≃ Z) (i : ι) :
    rayPermutation l U V A B T (f.trans E) (f.trans E') i =
      rayPermutation l U V A B T E E' i := by
  let g := (((rowMap l f i).prodCongr (Equiv.refl (rowReg l U i × rowReg l V i))).prodCongr
    (Equiv.refl (A i × B i))).prodCongr (Equiv.refl (T i))
  have eq (e : Z ≃ X × Y) : rayPorts l U V A B T (f.trans e) i =
      g.trans (rayPorts l U V A B T e i) := rfl
  unfold rayPermutation
  rw [eq, eq]
  apply Equiv.ext
  intro v
  simp

/-- An issued pair of changes on the prepared alphabets determines
the whole arithmetic permutation. Only at the comparison do we need
the common original labelling and the absolute chart of either page. -/
theorem rayPermutation_pair {I J : Type} [PeriodBounds.Alphabet I] [PeriodBounds.Alphabet J]
    (active : Z ≃ I × J) (a a' : I ≃ X) (b b' : J ≃ Y)
    (p : Equiv.Perm X) (r : Equiv.Perm Y)
    (ha : a.trans p = a') (hb : b.trans r = b') (i : ι) :
    rayPermutation l U V A B T (active.trans (a.prodCongr b))
        (active.trans (a'.prodCongr b')) i =
      rayPermutation l U V A B T (Equiv.refl (X × Y)) (p.prodCongr r) i := by
  subst a' b'
  exact rayPermutation_precompose l U V A B T (Equiv.refl (X × Y)) (p.prodCongr r)
    (active.trans (a.prodCongr b)) i

end Arithmetic

section Action

variable [OperatorBounds] {ι : Type} {X Y V : Reg ι}

private theorem movePair (x : UniformPoint X) (e : ∀ i, X i ≃ Y i)
    (z : UniformPoint V) :
    (x.permute (Y := Y) e).pair z =
    (x.pair z).permute (Y := Y.prod V) fun i => (e i).prodCongr (Equiv.refl _) := by
  funext C
  unfold UniformPoint.permute UniformPoint.pair
  conv_lhs => rw [← run_id (z C)]
  rw [← run_par, perm_idG, perm_par]

private theorem moveTwice (x : UniformPoint X) (e : ∀ i, X i ≃ Y i)
    (f : ∀ i, Y i ≃ V i) :
    (x.permute (Y := Y) e).permute (Y := V) f =
    x.permute (Y := V) fun i => (e i).trans (f i) := by
  funext C
  unfold UniformPoint.permute
  rw [← run_seq, perm_seq]

private theorem moveWeave {U : Reg ι} (x : UniformPoint ((X.prod Y).prod (V.prod U))) :
    x.weave = x.permute (Y := (X.prod V).prod (Y.prod U)) fun _ => Equiv.prodProdProdComm .. := by
  funext C
  simp only [UniformPoint.weave, UniformPoint.permute, weaveG, wakeG, perm_idG,
    perm_assocG, perm_swapG, perm_par, perm_seq, perm_invG]
  rfl

private theorem moveInsert (x : UniformPoint (X.prod Y)) (T : Reg ι) :
    UniformPoint.insert T x =
    (x.pair (UniformPoint.origin T)).permute (Y := X.prod (T.prod Y)) fun _ =>
      (Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (Equiv.prodComm ..)) := by
  funext C
  simp only [UniformPoint.insert, interposeHall, UniformPoint.pair, UniformPoint.origin,
    UniformPoint.permute, perm_idG, perm_assocG, perm_swapG, perm_par, perm_seq]

end Action

section Ray

variable [OperatorBounds] {X Y : Type} [PeriodBounds.Alphabet X] [PeriodBounds.Alphabet Y]
    {P Q : SeedTable} {ι : Type} (k : ℝ) (l : ι → ℕ) (M M' T : Reg ι)
    (d : SeedPreparation P X) (e : SeedPreparation Q Y)
    {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z] (E E' : Z ≃ X × Y)
    (q : FlagMetric.RayCharts Z) (J : ℝ) (t : ℕ)

local notation "K₀" => ArithmeticPlans.mk k l M
local notation "K₁" => ArithmeticPlans.mk k l M'
local notation "A₀" => ArithmeticPlans.modes (K₀) d.pile
local notation "B₀" => ArithmeticPlans.modes (K₁) e.pile
local notation "X₀" => ArithmeticPlans.table (K₀) (X × d.W) d.pile
local notation "Y₀" => ArithmeticPlans.table (K₁) (Y × e.W) e.pile

private def unplaced :=
  let z : UniformPoint ((K₀).row Z) := fun C => (K₀).warm C (q.expr J (t * ScaleCap.width))
  let a : UniformPoint ((K₀).row d.W) := fun C => (K₀).warm C d.anc
  let b : UniformPoint ((K₁).row e.W) := fun C => (K₁).warm C e.anc
  ((z.pair (a.pair b)).pair ((UniformPoint.origin (A₀)).pair
    (UniformPoint.origin (B₀)))).pair (UniformPoint.origin T)

private theorem rayPorts_apply (C : PriceSystem ι) :
    UniformPoint.insert T (rayReference k l M M' d e E q J t) C =
    ((unplaced k l M M' T d e q J t).permute (Y := (X₀).prod (T.prod (Y₀)))
      (rayPorts l d.W e.W (A₀) (B₀) T E)) C := by
  have step : (show UniformPoint ((K₀).row (X × Y)) from fun C =>
      (K₀).warm C (.perm E (q.expr J (t * ScaleCap.width)))) =
      (show UniformPoint ((K₀).row Z) from fun C =>
        (K₀).warm C (q.expr J (t * ScaleCap.width))).permute
        (Y := (K₀).row (X × Y)) (rowMap l E) := by
    funext c
    exact (K₀).warm_perm c E _
  simp only [rayReference, jointReference, step, moveInsert, moveWeave, movePair, moveTwice]
  unfold UniformPoint.permute
  rw [← run_seq, perm_seq]
  rfl

/-- The actual change of order at every price, for any reference chart. -/
theorem rayPermutation_apply (C : PriceSystem ι) :
    (UniformPoint.insert T (rayReference k l M M' d e E q J t)).permute
        (Y := (X₀).prod (T.prod (Y₀)))
        (rayPermutation l d.W e.W (A₀) (B₀) T E E') C =
      UniformPoint.insert T (rayReference k l M M' d e E' q J t) C := by
  unfold UniformPoint.permute
  rw [rayPorts_apply, rayPorts_apply]
  unfold UniformPoint.permute
  rw [← run_seq, perm_seq]
  simp only [rayPermutation, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

end Ray

open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts JointPlan ProductDisks LeafLinks
open SurfaceEnergy.JetCost

local instance exchangeSky : InterpolationSystem := recovery.sky
local instance exchangeLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {k α ε : ℝ} {w : Regime} {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}
    {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
    {x z : c.fuel.A Z} (l : Link s x ε) {t : ℕ}
    (q : FlagMetric.RayCharts Z) (hq : q.ray c.fuel.A ScaleCap.l (t * ScaleCap.width) = z)
    (E : Z ≃ s.Y × s.Y') (n : ℕ) (T : Safe c.fuel.C.mood)

local notation "X₀" => ArithmeticPlans.table (RecoveryOrders.K (fest I M) n)
  (s.Y × s.d.W) s.d.pile
local notation "Y₀" => ArithmeticPlans.table (RecoveryOrders.K (fest I s.M') n)
  (s.Y' × s.d'.W) s.d'.pile
local notation "A₀" => Safe.post (Reg.safe (X₀) c.fuel.C.mood)
local notation "B₀" => Safe.post (Reg.safe (Y₀) c.fuel.C.mood)

/-- At the paid cast, the same permutation takes the fixed reference
to the exact prescribed test of this link. -/
theorem rayPermutation_testAt
    {ref : Hall c.fuel.C (((X₀).prod (Y₀)).safe c.fuel.C.mood)}
    (href : ref = JointCast.warm (fest I M) (fest I s.M') s.d s.d' n (l.testAt q hq).expr) :
    run (MatrixIso.perm (X := (A₀) ◇ T.post ◇ (B₀)) (Y := (A₀) ◇ T.post ◇ (B₀))
        (rayPermutation (pageLen c.fuel.B n) s.d.W s.d'.W
          ((RecoveryOrders.K (fest I M) n).modes s.d.pile)
          ((RecoveryOrders.K (fest I s.M') n).modes s.d'.pile) T.toReg E l.e.toEquiv))
      (interpose (W := c.pod.W) (X := (A₀)) (Y := (B₀)) T.post
        (rayReference k (pageLen c.fuel.B n) (M n) (s.M' n) s.d s.d' E q s.J t c.fuel.C).toCell) =
    interpose (W := c.pod.W) (X := (A₀)) (Y := (B₀)) T.post ref.toCell := by
  rw [href, ← rayReference_testAt l q hq n]
  have h := rayPermutation_apply k (pageLen c.fuel.B n) (M n) (s.M' n) T.toReg
    s.d s.d' E l.e.toEquiv q s.J t c.fuel.C
  have he := congrArg (fun z => z.toCell) h
  unfold UniformPoint.permute UniformPoint.insert at he
  rw [Zone.toCell_run, interposeHall_toCell, interposeHall_toCell] at he
  exact he

open LeafPlacement

local notation "K₀" => RecoveryOrders.K (fest I M) n
local notation "K₁" => RecoveryOrders.K (fest I s.M') n

/-- Both point slots and the installed reference use the original digits.
Only the reference operand sees the final permutation. -/
theorem DigitLayout.Represents.rayAt {R : Type} {m m' : Menu} {u : R → List ℝ} {pick : R}
    (hm : s.d.meal.menu = m) (hm' : s.d'.meal.menu = m')
    {a : DigitLayout (X₀) T.toReg (Y₀) (pairSites k m m') u}
    (h : a.Represents (menuPair (K₀) (K₁) s.d.meal s.d'.meal hm hm') pick
      (rayReference k (pageLen c.fuel.B n) (M n) (s.M' n) s.d s.d' E q s.J t))
    {ref : Hall c.fuel.C (((X₀).prod (Y₀)).safe c.fuel.C.mood)}
    (href : ref = JointCast.warm (fest I M) (fest I s.M') s.d s.d' n (l.testAt q hq).expr) :
    a.Matches
      (fun i => before (K₀) c.fuel.C (atSlot s.d.meal (same s.d.meal hm) i))
      (fun j => before (K₁) c.fuel.C (atSlot s.d'.meal (same s.d'.meal hm') j))
      pick (a.y pick c.fuel.C) ∧
    run (MatrixIso.perm (X := (A₀) ◇ T.post ◇ (B₀)) (Y := (A₀) ◇ T.post ◇ (B₀))
        (rayPermutation (pageLen c.fuel.B n) s.d.W s.d'.W
          ((RecoveryOrders.K (fest I M) n).modes s.d.pile)
          ((RecoveryOrders.K (fest I s.M') n).modes s.d'.pile) T.toReg E l.e.toEquiv))
      (interpose (W := c.pod.W) (X := (A₀)) (Y := (B₀)) T.post
        (a.y pick c.fuel.C).toCell) =
    interpose (W := c.pod.W) (X := (A₀)) (Y := (B₀)) T.post ref.toCell := by
  have he := congrFun h.1 c.fuel.C
  refine ⟨h.matchesAt (inferInstance : Fact (FlagTests.FlagTemplateLaws c.fuel.C)).out
    (fun _ _ => rfl) he.symm, ?_⟩
  rw [he]
  exact rayPermutation_testAt l q hq E n T href

end
end SectionConjecture.LogBound.PriceChange
