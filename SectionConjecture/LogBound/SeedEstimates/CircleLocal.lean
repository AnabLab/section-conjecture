import SectionConjecture.LogBound.SeedEstimates.CircleMoving

/-!
# Local phase comparison on a small disc

Addendum, the moving system, D2 and M4, and the remark on
nonalgebraic centres. Compare the moving flag and its frozen
value at zero before feeding the case to the measurement.
Only the analytic sizes of the two changes of frame and the
control of the moving flag matter for this step.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

section
variable [M : World] [Arith M] [BandRules M]
    {k β : ★ℝ} {a : ★ Arena} {c : ℕ} (e : OrientationData k β a c)
    {p : ★ℝ → Prop} [Alcove p] {i : Type} [Fintype i] [DecidableEq i]

include e in
/-- Active precision is finer than the radius of the circle.
The separation comes from the measurement exponent itself. -/
theorem active_le_circle : BoundLE (sharp k (c + 3)) (vague k β 1) := by
  have gap := e.meter.gap_end
  intro x hx cost
  refine (Transport.Scale.Good.inv_price gap.lower).of_le ?_
  rw [← one_div, le_div_iff₀ gap.lower.pos]
  exact ((gap.drop (by exact neg_neg_of_pos (by positivity) :
    -((c+3 : ℕ) : ℝ) < 0)) hx cost gap.lower.nonneg .self).le

/-- Both flags carry the same sector transformation. -/
def rotated (g : GL i (★ℂ)) (D : GL i (★ℝ)) (F G : ModuleFlag (★ℂ) i) : Case i :=
  ⟨push g.val F, push g.val G, D⟩

variable [FrameIx i] {D : GL i (★ℝ)} {x : Transport.Scale.Sm (ixOf i)}

include e in
/-- A bound only for the active flag suffices when the two flags
before rotation differ by at most the scale of the circle. -/
theorem rotated_close (sub : BoundLE p (Subpower (swell k β)))
    {g : GL i (★ℂ)} (spin : Both p g) {F G : ModuleFlag (★ℂ) i}
    (variation : NearFlags (vague k β 1) F G)
    (active : NearFlags (sharp k (c + 3)) (push g.val F) (Transport.Scale.sailFlag x)) :
    (rotated g D F G).NearCases k β (c + 3) (OrientationData.sample x D) := by
  have := e.giant
  have := e.giant'
  have : MulTo (vague k β 1) p (vague k β 1) := sub.mul_right
  have small : BoundLE (vague k β 1) p :=
    ((BoundLE.drop e.meter.gap.upper (by norm_num : (-1 : ℝ) < 0)).trans sub.mist).trans
      Mist.cheaper
  exact ⟨active, ⟨1, one_pos, (variation.act spin).symm.trans
    (active.relax (active_le_circle e)) small⟩, .refl _⟩

include e in
omit [FrameIx i] in
/-- The local variation bound from a disc of the same type as in
the interpolation theorem. No number field or height bound on
the centre occurs in the statement. -/
theorem variation {K : Type} [Field K] [CharZero K] {σ : K →+* ★ℂ} (l : SmallDisc p σ)
    {F : ModuleFlag K⸨X⸩ i} (good : F.Good) (reel : l.d.DescendsToFractionField F)
    {u : GL i (★ℂ)} (frame : Both p u) (sub : BoundLE p (Subpower (swell k β)))
    {z : ★ℂ} (radius : cnorm z = sExp (-(k ^ β))) :
    ∃ hz : InSmallDisc p z, NearFlags (vague k β 1)
      (push u.val (l.view F hz)) (push u.val (l.view F (wet_zero p))) := by
  have := e.giant'
  have : MulTo (vague k β 1) p (vague k β 1) := sub.mul_right
  have cost : Holds (vague k β 1) z := by
    change Cost (swell k β) (-1) (cnorm z)
    rw [radius, RealAPI.exp_neg]
    exact Transport.Scale.Good.inv_price e.meter.gap.upper
  have wet : InSmallDisc p z :=
    ((BoundLE.drop e.meter.gap.upper (by norm_num : (-1 : ℝ) < 0)).trans sub.mist)
      (ComplexAPI.cnorm_nonneg _) cost
  exact ⟨wet, (l.view_near reel good wet cost).act frame⟩

end

/-- A single emitted seed from a comparison of the active flag
and a bound on the local variation. The scale enters through its
size and the polarized frame at that size. Neither the centre nor
the matrix comparing the frames has to be a member of its field. -/
theorem local_seed : ∀ᵂ M, ∀ [BandRules M] {S : Transport.Scale} {β a c}
    (e : OrientationData S.k β a c) {i : Type} [FrameIx i] [DecidableEq i] [Fintype i]
    {x : Transport.Scale.Sm (ixOf i)} {D : GL i (★ℝ)} {P : ℕ}
    {p : ★ℝ → Prop} [Alcove p] {u : GL i (★ℂ)} {F G : ModuleFlag (★ℂ) i}
    {g : GL i (★ℚ_[2])} {K : Band} {t : Temp} (width : rig.width = t.width),
    t.lo = 0 → OrientationData.ComesFromEngine a → ☆x.Regular →
    S.PolarizedFrame x 0 D → Transport.Scale.pairHeight x ≤ P →
    Both (Cost S.k P) D → Wide S.k (OrientationData.margin P) K →
    BoundLE p (Subpower (swell S.k β)) → Both p u →
    NearFlags (vague S.k β 1) F G →
    NearFlags (sharp S.k (c + 3)) (push u.val F) (Transport.Scale.sailFlag x) →
    g = Transport.Scale.sailMove x →
    (rotated u D F G).Costs S.k P ∧ Both Limited g ∧
      (e.toRegisterModel.recast t width).Rep (readout e.W K x)
        (untwist g (e.meter.run K (rotated u D F G))) := by
  eventually M =>
  intro _ S β a c e i _ _ _ x D P p _ u F G g K t width lo warm reg polar ht cost wide
    sub spin near active mark
  have := e.giant
  have := e.giant'
  have cmp := rotated_close e (D := D) sub spin near active
  have back : (OrientationData.sample x D).NearCases S.k β (c + 3) (rotated u D F G) := by
    obtain ⟨ε, pos, h⟩ := cmp.dormant
    exact ⟨cmp.active.symm, ⟨ε, pos, h.symm⟩, .refl _⟩
  have budget := (‡OrientationData.cast_sample (I := i) e warm polar ht cost).1.of_haze back
  refine ⟨budget, mark.symm ▸ (‡Transport.Scale.sailMove_regular i x reg).2, ?_⟩
  rw [‡recentered]
  exact ‡seed e width lo warm reg polar ht cost wide budget.good cmp mark

/-- At all the prescribed points on a single disc one comparison of
the moving flag suffices per lift. The simultaneous output includes
the costs and dyadic bounds needed by the two subquotient rules. -/
theorem disc_leaf : ∀ᵂ M, ∀ [BandRules M] {S : Transport.Scale} {β a c}
    (e : OrientationData S.k β a c) {i : Type} [FrameIx i] [DecidableEq i] [Fintype i]
    {D : GL i (★ℝ)} {P : ℕ} {p : ★ℝ → Prop} [Alcove p]
    {B : Type} [Field B] [CharZero B] {σ : B →+* ★ℂ} (l : SmallDisc p σ)
    {F : ModuleFlag B⸨X⸩ i} {u : GL i (★ℂ)} (A : ★ℂ → ModuleFlag (★ℂ) i)
    {L : Type} (z : L → ★ℂ) (spin : L → GL i (★ℂ)) (g : L → GL i (★ℚ_[2]))
    (x : L → Transport.Scale.Sm (ixOf i))
    {K : Band} {t : Temp} (width : rig.width = t.width),
    t.lo = 0 → OrientationData.ComesFromEngine a → Both (Cost S.k P) D →
    Wide S.k (OrientationData.margin P) K →
    BoundLE p (Subpower (swell S.k β)) → Both p u →
    F.Good → l.d.DescendsToFractionField F →
    (∀ y (h : InSmallDisc p y), A y = push u.val (l.view F h)) →
    (∀ j, cnorm (z j) = S.rs β) → (∀ j, Both p (spin j)) →
    (∀ j, ☆((⬡(x j)).Regular)) → (∀ j, S.PolarizedFrame (x j) 0 D) →
    (∀ j, Transport.Scale.pairHeight (x j) ≤ P) →
    (∀ j, NearFlags (sharp S.k (c + 3)) (push (spin j).val (A (z j)))
      (Transport.Scale.sailFlag (x j))) → (∀ j, g j = Transport.Scale.sailMove (x j)) →
    let Y j := rotated (spin j) D (A (z j)) (A 0)
    (∀ j, (Y j).Costs S.k P) ∧ (∀ j, Both Limited (g j)) ∧
      Reads (e.toRegisterModel.recast t width) (fun j => readout e.W K (x j))
        (fun j => untwist (g j) (e.meter.run K (Y j))) := by
  eventually M =>
  intro _ S β a c e i _ _ _ D P p _ B _ _ σ l F u A L z spin g x K t width lo warm
    cost wide sub frame good reel view radius bound reg polar ht active mark Y
  have near (j) : NearFlags (vague S.k β 1) (A (z j)) (A 0) := by
    obtain ⟨wet, close⟩ := variation e l good reel frame sub (radius j)
    rw [view _ wet, view _ (wet_zero _)]
    exact close
  have h (j) := ‡local_seed e width lo warm (reg j) (polar j) (ht j) cost wide
    sub (bound j) (near j) (active j) (mark j)
  exact ⟨fun j => (h j).1, fun j => (h j).2.1, Reads.single fun j => (h j).2.2⟩

open Schanuel Circuit HodgeBounds Wire MarkedWires ValuedLattice
open scoped Alphabet

variable {B J : Type} [Finite J] {I : B → Type} {R : B → ℕ → Type}
    {W : J → Type} [∀ j, Finite (W j)]

/-- The end of the comparison for an arbitrary family of labels on
a local disc. Fix the pattern before assigning a label to each point
and allowed argument. The shifted case has the same active flag.
The input to this step already uses the final fixed marking. -/
theorem local_circle : ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ} {a c}
    (d : OrientationData k β a c) {t : Temp} (width : rig.width = t.width)
    {A : Wire} {K : ★(J → Region)}
    (v : ★(∀ j, SamplePages.Block I R (W j) (K j)))
    (e : ★((∀ j, panel (W j) (K j)) ≃+ A.X))
    (b : ★ CentralBand) (w : ★ℕ) {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {L : Type} (z : L → ★ℂ) (song : L → ★(BlockStates I R a))
    (g : GL i (★ℚ_[2])) (X : Case i) (Y : ★ℂ → ModuleFlag (★ℂ) i),
    Valid k ☆(b.band w) → Limited (level (sLog k) ☆(-b.move (w ^ 2))) →
    (∀ j, Case.Good k {X with F := Y (z j)}) →
    Reads (d.toRegisterModel.recast t width) (fun j => inputs v e t.width (song j))
      (fun j => untwist g (d.meter.run ☆(b.preimage w) {X with F := Y (z j)})) →
    ∃ f : Grid.Pattern A (before b w (ixOf i)),
      let page j := displayed v e t.width b w (ixOf i) f (song j)
      let value s := untwist g
        (d.meter.run ☆(b.band w) {X.shift ☆(-b.move (w ^ 2)) with F := Y s})
      (∀ j, (d.toRegisterModel.recast t width).Rep (page j) (value (z j))) ∧
      ∀ {Θ : Type} (sample : ★ℂ → Θ → (after b w (ixOf i)).Register a),
        (∀ s, cnorm s = sExp (-(k ^ β)) → ∀ θ,
          ∃ j, z j = s ∧ Near (sLog k) (page j) (sample s θ)) →
        ∀ s, cnorm s = sExp (-(k ^ β)) → ∀ θ, ∃ y,
          (d.toRegisterModel.recast t width).Rep y (value s) ∧ Near (sLog k) y (sample s θ) := by
  eventually M =>
  intro _ k β a c d t width A K v e b w i _ _ _ L z song g X Y valid bound good reads
  obtain ⟨f, spec⟩ := reads.pattern
  refine ⟨f, ?_⟩
  intro page value
  have rep (j) : (d.toRegisterModel.recast t width).Rep (page j) (value (z j)) :=
    ‡(moving_measure (I := I) (R := R) (W := W)) (r := d.toRegisterModel.recast t width)
      d.meter v e t.width b w f (song j) g valid (good j) bound (spec j)
  refine ⟨rep, ?_⟩
  intro Θ sample lifts s hs θ
  obtain ⟨j, rfl, near⟩ := lifts s hs θ
  exact ⟨_, rep j, near⟩

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed
