import SectionConjecture.LogBound.PlaneAnchor.CuspVariation
import SectionConjecture.LogBound.SeedEstimates.FullScalar
import SectionConjecture.LogBound.SeedEstimates.ScalarTop

/-!
# The full scalar page at the integral cusp

Fxstart 10–44, trmark 7–64 and trcal 104–138. Place a full symmetric
power at each position and issue the split projection at the chosen
markings. The ordered register carries one line per position. Reading
its labels on the source and changing markings both use the same map.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Groups DigitWindows Grid
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter MarkedWires JointPlan
open SeedEstimates SeedEstimates.CuspRoute
open scoped Grid Alphabet

namespace SeedEstimates.ScalarTop

variable {D : FI} {r : Region} (A : D.α → PairedData)

/-- Collect the paired quotient maps directly in the given scalar order. -/
def collect (π : ∀ j, (A j).W →+ (PairedData.stereo Unit r).W) :
    (PairedData.pi A).W →+ (Band.regionWire r D).W :=
  AddMonoidHom.mk' (fun w z => π z.1 (w z.1) ((), z.2)) (by
    intro w w'
    funext z
    exact congrFun (map_add (π z.1) (w z.1) (w' z.1)) ((), z.2))

/-- Both parts of each coordinate belong to the same input block. -/
def part (y : (Band.regionWire r D).W) (j : D.α) :
    (PairedData.stereo Unit r).W := fun z => y (j, z.2)

/-- Assemble the given sections of the individual quotient maps. -/
def expand (σ : ∀ j, (PairedData.stereo Unit r).W →+ (A j).W) :
    (Band.regionWire r D).W →+ (PairedData.pi A).W :=
  AddMonoidHom.mk' (fun y j => σ j (part y j)) (by
    intro y y'
    funext j
    exact map_add (σ j) (part y j) (part y' j))

theorem collect_expand (π : ∀ j, (A j).W →+ (PairedData.stereo Unit r).W)
    (σ : ∀ j, (PairedData.stereo Unit r).W →+ (A j).W)
    (split : ∀ j, (π j).comp (σ j) = AddMonoidHom.id _) :
    (collect A π).comp (expand A σ) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro y
  funext ⟨j, b⟩
  exact congrFun (DFunLike.congr_fun (split j) (part y j)) ((), b)

/-- Transposing the whole quotient gives the actual block injections.
The two real copies keep their signs in both pairings. -/
theorem tr_collect (π : ∀ j, (A j).W →+ (PairedData.stereo Unit r).W)
    (y : (Band.regionWire r D).X) (j : D.α) :
    (PairedData.pi A).tr (Band.regionWire r D) (collect A π) y j =
      (A j).tr (PairedData.stereo Unit r) (π j) (part y j) := by
  suffices (PairedData.pi A).tr (Band.regionWire r D) (collect A π) y =
      fun i => (A i).tr (PairedData.stereo Unit r) (π i) (part y i) from congrFun this j
  apply PairedData.ext_X
  intro w
  rw [PairedData.tr_char, PairedData.char_pi, PairedData.char_pi, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PairedData.tr_char, PairedData.char_pi, Fintype.sum_prod_type,
    Fintype.univ_unit, Finset.sum_singleton]
  rfl

end SeedEstimates.ScalarTop

namespace SeedEstimates.ScalarColumns

variable {Z : Systems}

local notation "Long" => (Z.duplicate.α ⊕ Z.equations.α) ⊕ Z.shape.shared.α
local notation "D₀" => ActiveRegister.scalar Z

/-- Read both occurrences of every shared label from the same full
seed, including its actual band, grade and frame coordinates. -/
def fullSeeds (a : Long → ℕ) (W : Long → Region)
    {C : (D₀).α → ℕ → Type} (grade : ∀ j, C (.inl j) (W j).len) :
    ∀ j : (D₀).α, SamplePages.Block
      (fun i => (fullBlock (repeated (Z := Z) a i)).α) C
      (fullBlock (repeated (Z := Z) a j)).α (repeated (Z := Z) W j)
  | .inl j => .seed (.inl j) (grade j) (.refl _)
  | .inr u => .seed (.inl (.inr u)) (grade (.inr u)) (.refl _)

theorem fullSeeds_shared (a : Long → ℕ) (W : Long → Region)
    {C : (D₀).α → ℕ → Type} (grade : ∀ j, C (.inl j) (W j).len) (u : Z.shape.shared.α) :
    (fullSeeds (Z := Z) a W grade (.inr u)).feed =
      (fullSeeds (Z := Z) a W grade (.inl (.inr u))).feed := rfl

end SeedEstimates.ScalarColumns

namespace PlaneAnchor.PlaneChart.Cubic.IntegralCusp

open Matrix MarkedSystems Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily
open ScalarTop
open scoped Matrix

variable [Current] {D U : Hall} {x : D.Pt} {e : Edge D.A U.A}
    {P : Corrected e Ix x} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Coeff (line E).H Ix} (spec : LegendreFamily.Spec V) (f : Pass U (line E).H)
    (S : IntegralCusp P (spec.good.integral.pull f))
    {J : FI} (a : J.α → ℕ) {K : J.α → Region} {r : Region}
    (len : ∀ j, (K j).len = r.len) {s t : J.α → U.Mark}
    (l : ∀ j, U.loc P.mark = U.loc (s j)) (h : ∀ j, U.loc P.mark = U.loc (t j))

/-- The paired source in the booked order, before any quotient. -/
abbrev family (K : J.α → Region) (j : J.α) :=
  PairedData.stereo (ScalarColumns.fullBlock (a j)).α (K j)

local notation "A" => PairedData.pi (family a K)
local notation "B" => Band.regionWire r J

private abbrev reduction (W : Region) : ℤ_[2] →+* Word W := PadicInt.toZModPow W.len

/-- Read on the prescribed preimage bands, relabelling to the common band. -/
def project : (A).W →+ (B).W :=
  collect (family a K) fun j =>
    TateRow.read (len j) (2*a j) (TateRow.row (reduction (K j)) S.q (marking spec f (l j)))

/-- A simultaneous section, using the one primitive vector on the cusp. -/
def restore : (B).W →+ (A).W :=
  expand (family a K) fun j =>
    TateRow.lift (len j) (2*a j) (TateRow.vector (reduction (K j)) S.v (marking spec f (l j)))

theorem project_restore :
    (project spec f S a len l).comp (restore spec f S a len l) = AddMonoidHom.id _ := by
  unfold project restore
  apply collect_expand
  intro j
  exact S.split (len j) (2*a j) (marking spec f (l j))

theorem project_onto : Function.Surjective (project spec f S a len l) :=
  fun y => ⟨restore spec f S a len l y, DFunLike.congr_fun (project_restore spec f S a len l) y⟩

/-- Apply the actual integral higher system to both copies at every seat. -/
def move (s t : J.α → U.Mark)
    (p : ∀ j, U.Route (U.loc (s j)) (U.loc (t j))) (w : (A).W) : (A).W :=
  fun j => copP (K j) ((powerIntegral spec f (a j)).trZ _ _ (p j)).val (w j)

/-- On changing the whole list of markings, both the projection and the
chosen simultaneous section use the original dock transports. -/
theorem project_dock :
    let T := move spec f a (K := K) s t (fun j => U.dock ((l j).symm.trans (h j)))
    (∀ w, project spec f S a len h (T w) = project spec f S a len l w) ∧
      ∀ y, T (restore spec f S a len l y) = restore spec f S a len h y := by
  intro T
  have shift (j) := power_shift spec f (len j) (a j) (l j) (h j) S.q S.v
  constructor
  · intro w
    funext ⟨j, b⟩
    exact congrFun (DFunLike.congr_fun (shift j).1 (w j)) ((), b)
  · intro y
    funext j
    exact DFunLike.congr_fun (shift j).2 (part y j)

/-- The inertia comparison is simultaneous even on bands where the
unipotent operator becomes the identity. -/
theorem project_turn (w : (A).W) :
    project spec f S a len h
      (move spec f a s t (fun j => between (l j) (h j) P.a.inertia) w) =
      project spec f S a len l w := by
  funext ⟨j, b⟩
  have eq := power_inertia spec f (len j) S (a j) (l j) (h j)
  exact congrFun (DFunLike.congr_fun eq (w j)) ((), b)

/-- Character of the ordered monomials, at the output length. -/
def weights (z : ℤ_[2]) (y : (B).X) : (B).X := fun k =>
  PadicInt.toZModPow r.len z ^ a k.1 * y k

set_option maxHeartbeats 400000 in
/-- Every lifted route acts on the one issued projection, by the inverse
powers on the output and by the positive powers on the included labels. -/
theorem project_up (p : D.Route x x) :
    let u := fun j => between (l j) (h j) (P.a.up P.a p)
    let T := fun j => (powerIntegral spec f (a j)).trZ (s j) (t j) (u j)
    let inc := (A).tr (B)
    (∀ w, project spec f S a len h (move spec f a s t u w) =
      weights a ((D.chi 2 p)⁻¹).val (project spec f S a len l w)) ∧
    ∀ y j, ccontra (Word (K j)) (GeneralLinearGroup.map (reduction (K j)) (T j))
        (inc (project spec f S a len l) y j) =
      inc (project spec f S a len h) (weights a (D.chi 2 p).val y) j := by
  intro u T inc
  have eq (j) := power_action spec f (len j) S (a j) p (l j) (h j)
  constructor
  · intro w
    funext ⟨j, b⟩
    have ew := congrFun (DFunLike.congr_fun (eq j).1 (w j)) ((), b)
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, TateRow.scale_apply] at ew
    exact ew
  · intro y j
    have hy : part (weights a (D.chi 2 p).val y) j =
        TateRow.scale (PadicInt.toZModPow r.len (D.chi 2 p).val ^ a j) (part y j) := by
      funext ⟨⟨⟩, b⟩
      rw [TateRow.scale_apply]
      rfl
    unfold inc project
    rw [tr_collect, tr_collect, hy]
    exact (eq j).2 (part y j)

open CircleSeed Construction PassiveWindows ProductDisks PriceBounds TorusLevels M5

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {v : TourFormats} {n d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc}
    {R : v.Reservation n d b hδ hB L} {I : Type} [Finite I] {Z : Systems}

local notation "J₀" => ActiveRegister.scalar Z

/-- Book the full inputs before choosing the markings of the issued
pattern. Each chart presents the concrete product quotient above. -/
theorem issued (power : (J₀).α → ℕ)
    (p : TourFormats.ScalarBills R (ScalarColumns.fullFormats I Z power))
    (z : I) {k : ℝ} (hk : 1 ≤ k) {W : (J₀).α → Region}
    (length : ∀ j, ((W j).len : ℝ) ≤ L * Real.log k)
    {C : (J₀).α → ℕ → Type} (empty : ∀ i, Nonempty (C i 0))
    (blocks : ∀ i, SamplePages.Block (fun j => (ScalarColumns.fullBlock (power j)).α) C
      (ScalarColumns.fullBlock (power i)).α (W i)) :
    ∃ plan : Plan C R.count, ∀ (r : Region) (len : ∀ j, (W j).len = r.len)
      (s : (J₀).α → U.Mark) (l : ∀ j, U.loc P.mark = U.loc (s j)),
    let source := PairedData.pi (family power W)
    let target := Band.regionWire r J₀
    let π := project spec f S power len l
    ∃ φ : DigitWindows.Pattern source.X target.X,
      IssuedCharts.Presents source target target π (AddMonoidHom.id _) φ ∧
      let m := SamplePages.sample blocks φ
      Ready k m plan ∧
      ((p.bill z).invoice.order k m plan).recipe = (p.bill z).invoice.recipe ∧
      width (target.X × ((p.bill z).invoice.order k m plan).W) ≤
        (p.bill z).invoice.budget * Real.log k := by
  obtain ⟨plan, all⟩ := p.seats z k hk length empty blocks
  refine ⟨plan, ?_⟩
  intro r len s l source target π
  obtain ⟨φ, hφ⟩ := IssuedCharts.issue source target target π (AddMonoidHom.id _)
    (project_onto spec f S power len l) (fun _ _ eq => eq)
  have ready := (all φ).1
  obtain ⟨recipe, bound⟩ := (p.bill z).issued.sign _ _ _ ready
  exact ⟨φ, hφ, ready, recipe, bound⟩

end PlaneAnchor.PlaneChart.Cubic.IntegralCusp

end SectionConjecture.LogBound
