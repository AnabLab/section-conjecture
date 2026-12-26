import SectionConjecture.LogBound.SeedEstimates.CircleFamily
import SectionConjecture.LogBound.SeedEstimates.CirclePattern
import SectionConjecture.LogBound.SeedEstimates.CentralPages

/-!
# Evaluation on the issued moving page

Apply one subquotient to the ordered source registers, then restore
the common digit shift. This second operation does not change any
of the represented inputs or the placement of the selected grades.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups PeriodBounds Schanuel Circuit HodgeBounds
open Nonstandard Grid Wire MarkedWires
open scoped Alphabet

section

variable [M : World] (b : ★ CentralBand) (w : ★ℕ) (D : Ix)

/-- The actual wire before the common digit shift. -/
abbrev before : Wire := (show Band from ☆(b.preimage w)).wire D

/-- The displayed moving page. -/
abbrev after : Wire := (show Band from ☆(b.band w)).wire D

/-- This finite permutation is the one prescribed by the common shift. -/
def Restores (e : Relabel (before b w D) (after b w D)) : Prop :=
  ☆(e = SamplePages.restore b w D)

end

open DigitWindows in
private theorem restore_fall (b : CentralBand) (w : ℕ) (D : Groups.FI) :
    fall (D.α × Bool) (b.band w) (b.preimage w) =
      (SamplePages.restore b w D).symm.toAddMonoidHom := by
  refine AddMonoidHom.ext fun x => funext fun i => ZMod.val_injective _ ?_
  have h := SamplePages.restore_val b w D ((SamplePages.restore b w D).symm x) i
  rw [AddEquiv.apply_symm_apply] at h
  refine Eq.trans ?_ h
  rw [fall, down_apply, wordDown_eq (b.len_preimage w).le]
  apply ZMod.val_cast_eq_val_of_lt
  simpa only [b.len_preimage] using ZMod.val_lt (x i)

/-- Restore by the inverse of the map used in the measurement's
shift axiom. This includes the action on characters. -/
theorem mirrors : ∀ᵂ M, ∀ (b : ★ CentralBand) (w : ★ℕ) (D : Ix),
    ∃ e, Restores b w D e ∧
      e.Mirrors (Band.rise D ☆(b.preimage w) ☆(b.band w)) := by
  eventually M =>
  intro b w D
  unfold Restores
  transfer +merge
  exact ⟨_, rfl, (DigitWindows.PairedData.tr_crise ..).trans (restore_fall b w D)⟩

variable {B J : Type} [Finite J] {I : B → Type} {R : B → ℕ → Type}
    {W : J → Type} [∀ j, Finite (W j)]

section
variable [M : World] {a : ★ Arena} {A : Wire} {K : ★(J → Region)}
    (v : ★(∀ j, SamplePages.Block I R (W j) (K j)))
    (e : ★((∀ j, panel (W j) (K j)) ≃+ A.X)) (T : ★ℝ)

/-- The product in the order of the diagram, including the anchors. -/
def inputs (song : ★(BlockStates I R a)) : A.Register a :=
  ☆(run e.toEquiv ((SamplePages.sources v).emit T song))

/-- The program sample on the displayed page, with the source
reordering included in the pattern of the sample. -/
def displayed (b : ★ CentralBand) (w : ★ℕ) (D : Ix)
    (p : Grid.Pattern A (before b w D)) (song : ★(BlockStates I R a)) :
    (after b w D).Register a :=
  ☆((SamplePages.moving b w D v (p.pre e)).sample T song)

end

/-- First apply the preimage pattern and then restore the output digits. -/
theorem displayed_eq : ∀ᵂ M, ∀ {a : ★ Arena} {A : Wire} {K : ★(J → Region)}
    (v : ★(∀ j, SamplePages.Block I R (W j) (K j)))
    (e : ★((∀ j, panel (W j) (K j)) ≃+ A.X)) (T : ★ℝ) (b : ★ CentralBand)
    (w : ★ℕ) (D : Ix) (p : Grid.Pattern A (before b w D)) (song : ★(BlockStates I R a)),
    ∀ g, Restores b w D g → displayed v e T b w D p song =
      g.play (p.eval (inputs v e T song)) := by
  eventually M =>
  intro a A K v e T b w D p song g hg
  unfold displayed inputs
  unfold Restores at hg
  transfer +merge [hg]
  subst g
  let := Arena.Facts.holds
  rw [SamplePages.moving_sample, DigitWindows.Pattern.eval_pre]

open Availability Matrix ValuedLattice

/-- The sign is the one in the preimage interval. A sector or turn
choice does not affect which wire permutation restores the digits. -/
theorem shift_measure [M : World] [Arith M] [BandRules M] {k β : ★ℝ}
    {b : ValuedLattice (sLog k)} {v : ℕ} {N : ℕ → ℕ} (d : Measure k β v N b)
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I] {K : Band}
    {X : Case I} (g : GL I (★ℚ_[2])) {n : ★ℤ} (valid : Valid k K)
    (good : X.Good k) (bound : Limited (level (sLog k) n)) {K₀ : Band}
    (eq : K₀ = K.shift n) :
    push (Band.rise (ixOf I) K₀ K) (untwist g (d.run K₀ X)) =
      untwist g (d.run K (X.shift n)) := by
  subst K₀
  have h := Band.len_shift K n
  rw [d.shift valid good bound, untwist_rise]
  conv_lhs =>
    arg 2
    rw [← push_pull (Band.rise_bij (ixOf I) h.symm).surj (untwist g (d.run (K.shift n) X))]
  rw [← push_comp, Band.rise_comp _ h.ge h.le, Band.rise_self, push_id]

/-- Transport the representative itself to the shifted case. The band
validity hypothesis is on the displayed interval. The input pattern
lives on the preimage interval. -/
theorem moving_measure : ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ} {a : ★ Arena} {t : Temp}
    {r : RegisterModel (sLog k) a t} {m : ℕ} {N : ℕ → ℕ}
    (d : Measure k β m N r.toValuedLattice)
    {A : Wire} {K : ★(J → Region)}
    (v : ★(∀ j, SamplePages.Block I R (W j) (K j)))
    (e : ★((∀ j, panel (W j) (K j)) ≃+ A.X)) (T : ★ℝ) (b : ★ CentralBand)
    (w : ★ℕ) {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    (p : Grid.Pattern A (before b w (ixOf i))) (song : ★(BlockStates I R a))
    {X : Case i} (g : GL i (★ℚ_[2])),
    Valid k ☆(b.band w) → X.Good k → Limited (level (sLog k) ☆(-b.move (w ^ 2))) →
    r.Rep (p.eval (inputs v e T song)) (untwist g (d.run ☆(b.preimage w) X)) →
    r.Rep (displayed v e T b w (ixOf i) p song)
      (untwist g (d.run ☆(b.band w) (X.shift ☆(-b.move (w ^ 2))))) := by
  eventually M =>
  intro _ k β a t r m N d A K v e T b w i _ _ _ p song X g valid good bound rep
  obtain ⟨z, restore, mirror⟩ := ‡mirrors b w (ixOf i)
  have eq := ‡(displayed_eq (I := I) (R := R) (W := W)) v e T b w (ixOf i) p song z restore
  rw [eq]
  have h : ☆(b.preimage w) = (show Band from ☆(b.band w)).shift ☆(-b.move (w ^ 2)) := by
    transfer +merge
    rfl
  rw [← shift_measure d g valid good bound h]
  exact rep.play mirror

open Transport MarkedSystems FormalFlags PadCalculus
open scoped LaurentSeries

/-- One pattern for the entire moving circle. The assumption on
`inputs` is the conclusion of the leaf, sum, inclusion and quotient
steps, on the preimage band. This is the only place where we ask
the comparison family to be still. -/
theorem moving_circle : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {S : Transport.Scale} (h : S.Good) (p : S.Pick) (l : S.Pool p)
    {β : ★ℝ} (window : β ∈ Set.Icc S.b₀ S.b₁)
    {a c} (d : OrientationData S.k β a c) {t : Temp} (width : rig.width = t.width)
    {A : Wire} {K : ★(J → Region)}
    (v : ★(∀ j, SamplePages.Block I R (W j) (K j)))
    (e : ★((∀ j, panel (W j) (K j)) ≃+ A.X))
    (b : ★ CentralBand) (w : ★ℕ) {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {X : ComparisonFamily S.diagram i} {F : ModuleFlag S.K⸨X⸩ i}
    {D : S.Pick → GL i (★ℝ)} {Y : ★ℂ → ModuleFlag (★ℂ) i}
    (song : S.Phase β → ★(BlockStates I R a)),
    X.Still → (∀ z (hz : InSmallDisc S.Soft z),
      Y z = FlagInterpolation.push (X.P p).val (l.view F hz)) →
    Valid S.k ☆(b.band w) → Limited (level (sLog S.k) ☆(-b.move (w ^ 2))) →
    (∀ u : S.Phase β, Case.Good S.k ⟨Y u.s, quiescent (X.H p), D p⟩) →
    Reads (d.toRegisterModel.recast t width) (fun u => inputs v e t.width (song u))
      (fun u => untwist (X.move p u.turn)
        (d.meter.run ☆(b.preimage w) (sectorCase X F D h ⟨p, β, window, u⟩ l))) →
    ∃ f : Grid.Pattern A (before b w (ixOf i)), ∀ u : S.Phase β,
      (d.toRegisterModel.recast t width).Rep (displayed v e t.width b w (ixOf i) f (song u))
        (untwist (X.move p 0) (d.meter.run ☆(b.band w)
          ((⟨Y u.s, quiescent (X.H p), D p⟩ : Case i).shift ☆(-b.move (w ^ 2))))) := by
  eventually M =>
  intro _ _ S h p l β window a c d t width A K v e b w i _ _ _ X F D Y song
    still view valid bound good reads
  obtain ⟨f, spec⟩ := reads.still still view
  refine ⟨f, fun u => ?_⟩
  exact ‡(moving_measure (I := I) (R := R) (W := W)) (r := d.toRegisterModel.recast t width)
    d.meter v e t.width b w f (song u) (X.move p 0) valid (good u) bound (spec u)

/-- Let each allowed marking choose a lift of the same point after
the pattern has been fixed. Small errors in this assignment give
the representative and distance conclusions on the circle. -/
theorem near_circle [M : World] [Arith M] [BandRules M]
    {S : Transport.Scale} {β : ★ℝ} {a : ★ Arena} {t : Temp} {A : Wire}
    {r : RegisterModel (sLog S.k) a t} {X : ★ℂ → r.Obj A}
    {x : S.Phase β → A.Register a} (rep : ∀ u, r.Rep (x u) (X u.s))
    {Θ : Type} {sample : ★ℂ → Θ → A.Register a}
    (lifts : ∀ z, cnorm z = S.rs β → ∀ θ,
      ∃ u : S.Phase β, u.s = z ∧ Near (sLog S.k) (x u) (sample z θ)) :
    ∀ z, cnorm z = S.rs β → ∀ θ,
      ∃ y, r.Rep y (X z) ∧ Near (sLog S.k) y (sample z θ) := by
  intro z hz θ
  obtain ⟨u, rfl, near⟩ := lifts z hz θ
  exact ⟨_, rep u, near⟩

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed
