import SectionConjecture.LogBound.JointPlan.Centres.RawBlocks
import SectionConjecture.LogBound.JointPlan.Centres.RestrictedWires

/-!
# Calculating the paired displays in adapted ordinary bases

Trmark 7–63, trperiod 1160–1210 and trrank 74–99 and 323–339. Work with the
actual four block bases at a lift. Restrict the moving flag first,
then impose the scalar equations on the graph of the D coordinate.
Equality of the two kernel heights can be checked before imposing
the scalar equations. The final bases can be changed independently
to exhibit the kernel and preliminary subspaces.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags Matrix
open scoped Alphabet

namespace WireSide

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
    (c a : WireSide W h d R b) (w : ℕ)

/-- Coordinates of the long scalar list. D is independent of the
moving coordinates until we evaluate on the diagonal. -/
def scalarVector (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ)
    (x n : X.α → ℂ) (o : O.α → ℂ) : LongScalar (systems W h d R I X O) → ℂ :=
  Sum.elim (Sum.elim D i) (Sum.elim (fun _ => t) (Sum.elim x (Sum.elim n o)))

/-- Only the D columns of the integral graph are copied. This
identity keeps the entire forgotten variable z. -/
theorem vector_eq (z : c.source.forgotten.α → ℂ) (P : Request h d → ℂ)
    (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ)
    (x n : X.α → ℂ) (o : O.α → ℂ) :
    (c.presentation I X O w).vector z P D i t x n o =
      Sum.elim (c.basis.movingVector z P D) (scalarVector (W := W) D i t x n o) ∘
        (listOrder (systems W h d R I X O)).symm := by
  funext j
  rcases j with (((j | j) | j) | j | j | j | j)
  · rfl
  · exact (c.presentation I X O w).duplicate_apply z P D i t x n o j
  all_goals rfl

/-- The inverse-basis test on a full adapted display reads the two
original independent tapes in the order of the graph. -/
theorem passes {U : FlagMatrix (systems W h d R I X O).shape}
    {B : BlockFrame W.α} {L : BlockFrame (LongScalar (systems W h d R I X O))}
    (hu : U.tape = (blockMatrix (systems W h d R I X O) B L).tape)
    (r : ℤ) (z : c.source.forgotten.α → ℂ) (P : Request h d → ℂ)
    (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ)
    (x n : X.α → ℂ) (o : O.α → ℂ) :
    U.passes r ((c.presentation I X O w).vector z P D i t x n o) ↔
      c.basis.movingVector z P D ∈ B.tape r ∧ scalarVector (W := W) D i t x n o ∈ L.tape r := by
  rw [← U.mem_iff, hu, FlagMatrix.mem_iff, vector_eq, blockMatrix_passes]
  rfl

/-- The moving restriction on the integral basis, using the same
change of coordinates at every level. -/
def pulled (B : BlockFrame W.α) : Tape ℂ (Source c.source.forgotten h d R) :=
  fun r => (B.tape r).comap (c.basis.moving.map (Int.cast : ℤ → ℂ)).mulVecLin

theorem mem_pulled (B : BlockFrame W.α) (r : ℤ)
    (z : c.source.forgotten.α → ℂ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    Sum.elim z (Sum.elim P D) ∈ c.pulled B r ↔ c.basis.movingVector z P D ∈ B.tape r :=
  Iff.rfl

variable {H : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape H}
    {arc : Bool} {p : Location A arc} (E : Extension p)

namespace BlockBases

variable (Q : BlockBases (systems W h d R I X O))

/-- The separate block calculations on the given lift. For the
active list the scalar test is only used after a moving lift exists.
In particular no scalar test is required on an arbitrary P. -/
structure Readings : Prop where
  active : ∀ r P D, (∃ z, c.basis.movingVector z P D ∈ Q.moving.tape r) ↔ E.movingActive r P D
  dormant : ∀ r P D, (∃ z, c.basis.movingVector z P D ∈ Q.dormantMoving.tape r) ↔
    E.movingDormant r P D
  activeScalar : ∀ r P D i t x n o, E.movingActive r P D →
    (scalarVector (W := W) D i t x n o ∈ Q.scalar.tape r ↔ E.scalarActive r P D i t x n o)
  dormantScalar : ∀ r D i t x n o,
    scalarVector (W := W) D i t x n o ∈ Q.dormantScalar.tape r ↔ E.scalarDormant r D i t x n o

variable {c a E Q} {M : Matrices W I X O h d R}

theorem tests (q : Q.Readings c E) (u : Q.Presents M) :
    BlockTests (c.presentation I X O w) E M.first M.second
      (c.pulled Q.moving) (c.pulled Q.dormantMoving) := by
  refine ⟨q.active, q.dormant, ?_, ?_⟩
  · intro r z P D i t x n o
    have hu := (FlagMatrix.tape_eq_iff M.first Q.first).mpr ⟨u.activeTo, u.activeFrom⟩
    rw [c.passes w hu, mem_pulled]
    exact and_congr_right fun hz => q.activeScalar _ _ _ _ _ _ _ _ ((q.active r P D).mp ⟨z, hz⟩)
  · intro r z P D i t x n o
    have hv := (FlagMatrix.tape_eq_iff M.second Q.second).mpr ⟨u.dormantTo, u.dormantFrom⟩
    rw [c.passes w hv, mem_pulled, q.dormantScalar]

/-- Assemble the flags at this lift with the very bases that
exhibit the required subspaces. -/
theorem blocks (q : Q.Readings c E) (u : Q.Presents M)
    (cuts : c.basis.MovingCuts M.moving c.forgotten)
    (hu : M.first.Exhibits (c.presentation I X O w) arc)
    (hv : M.second.Exhibits (c.presentation I X O w) arc) :
    c.Blocks E w M :=
  ⟨cuts, ⟨_, _, tests w q u⟩, hu, hv⟩

end BlockBases

/-- Only the moving coordinates enter the two kernel tests.
All the duplicate and scalar slots are zero on this subspace. -/
def forgottenTape (B : BlockFrame W.α) : Tape ℂ c.source.forgotten.α :=
  let ι : (c.source.forgotten.α → ℂ) →ₗ[ℂ] (Source c.source.forgotten h d R → ℂ) :=
    { toFun := fun z => Sum.elim z (Sum.elim 0 0)
      map_add' := by intro x y; ext (j | j | j) <;> simp
      map_smul' := by intro r x; ext (j | j | j) <;> simp }
  fun r => (c.pulled B r).comap ι

namespace BlockBases

variable {c a E} {Q Q' : BlockBases (systems W h d R I X O)} {M N : Matrices W I X O h d R}

theorem active_kernel (q : Q.Readings c E) (u : Q.Presents M) :
    (c.presentation I X O w).kernel M.first.tape = c.forgottenTape Q.moving := by
  funext r
  exact Submodule.ext ((tests w q u).active_kernel r)

theorem dormant_kernel (q : Q.Readings c E) (u : Q.Presents M) :
    (c.presentation I X O w).kernel M.second.tape = c.forgottenTape Q.dormantMoving := by
  funext r
  exact Submodule.ext ((tests w q u).dormant_kernel r)

/-- Match the two kernels on the original blocks, before adapting
the bases and before adjoining scalar equations. -/
theorem sameKernel {A' : HodgeData (systems W h d R I X O).shape H}
    {arc' : Bool} {p' : Location A' arc'}
    {E' : Extension p'} (q : Q.Readings c E) (q' : Q'.Readings a E')
    (u : Q.Presents M) (u' : Q'.Presents N)
    (e : c.source.forgotten.α ≃ a.source.forgotten.α)
    (hm : ∀ j, c.forgotten j = a.forgotten (e j))
    (hf : ∀ r, Module.finrank ℂ (c.forgottenTape Q.moving r) =
      Module.finrank ℂ (a.forgottenTape Q'.moving r))
    (hg : ∀ r, Module.finrank ℂ (c.forgottenTape Q.dormantMoving r) =
      Module.finrank ℂ (a.forgottenTape Q'.dormantMoving r)) :
    c.sameKernel a w M N := by
  apply sameKernel_of_ranks c a w M N e hm
  · unfold KernelRanks
    rwa [active_kernel w q u, active_kernel w q' u']
  · unfold KernelRanks
    rwa [dormant_kernel w q u, dormant_kernel w q' u']

end BlockBases

end WireSide

namespace FlagMatrix

variable {S : Shape} {k P n : ℕ} {s C B : ℝ} {μ ν : ListIndex S → ℝ}
  {U V : FlagMatrix S}

/-- Uniform estimates in ordinary coordinates suffice for the
moving ones. Pay for a change of coordinates at each end. -/
theorem moving_of_cost (hk : 2 ≤ k) (hu : U.cost ≤ B)
    (hμ : ∀ j, |μ j| ≤ P) (hν : ∀ j, |ν j| ≤ P) :
    U.MovingBound k μ ν ((k : ℝ) ^ (2 * (P + 1)) * B) := by
  have hh {x y : ℝ} (hx : |x| ≤ P) (hy : |y| ≤ P) {z : ℂ} (hz : ‖z‖ ≤ B) :
      ‖(dyadic k x)⁻¹ * z * dyadic k y‖ ≤ (k : ℝ) ^ (2 * (P + 1)) * B := by
    rw [norm_mul, norm_mul, two_mul, pow_add, mul_right_comm ((k : ℝ) ^ (P + 1))]
    have hB := (norm_nonneg _).trans hz
    gcongr
    · exact (dyadic_bound hk hx).2
    · exact (dyadic_bound hk hy).1
  intro i j
  obtain ⟨h, h'⟩ := (U.cost_le_iff _).mp hu i j
  rw [moving_inv]
  simp only [moving, Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply]
  exact ⟨hh (hμ i) (hν j) h, hh (hν i) (hμ j) h'⟩

/-- The cost of changing coordinates affects only the uniform
constant and the fixed dormant exponent. The active exponent is
the one selected on this lift. -/
theorem estimates_of_cost (hk : 2 ≤ k) (hs : 1 / 2 ≤ s)
    (hm : ∀ j, |μ j| ≤ P) (hf : InScale P U.degree) (hg : InScale P V.degree)
    (hu : U.cost ≤ Real.exp (C * (k : ℝ) ^ s)) (hv : V.cost ≤ (k : ℝ) ^ n)
    (hb : B ≤ Real.exp (C * (k : ℝ) ^ s)) :
    U.Estimates V μ B P k s (C + 2 * (↑(2 * (P + 1) : ℕ) : ℝ)) (2 * (P + 1) + n) := by
  refine ⟨hm, hf, hg, ⟨μ, hm, ?_⟩, ⟨μ, hm, ?_⟩, hb.trans ?_⟩
  · intro i j
    exact (moving_of_cost hk hu hm hm i j).imp (fun h => h.trans (pay_power hk hs _))
      (fun h => h.trans (pay_power hk hs _))
  · rw [pow_add]
    exact moving_of_cost hk hv hm hm
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

end FlagMatrix

namespace WireSide

open OAI.NumberTheory.PadicHodge

/-- Pick an ordinary basis on one component, including the case
of an empty list. No entry estimate is needed on this auxiliary
basis if the simultaneous frames themselves are bounded. -/
theorem exists_block {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Tape ℂ ι} (h : FiniteFiltration F) :
    ∃ B : BlockFrame ι, B.tape = F := by
  obtain ⟨d, M, hM⟩ := exists_shows h
  exact ⟨⟨d, M, hM.unit⟩, hM.eq⟩

/-- Fix all four block bases on the original lists, prior to the
restriction and the identification of the duplicate coefficients. -/
theorem exists_bases {Z : Systems}
    {U V : Tape ℂ Z.moving.α} {G J : Tape ℂ (LongScalar Z)}
    (hu : FiniteFiltration U) (hv : FiniteFiltration V)
    (hg : FiniteFiltration G) (hj : FiniteFiltration J) :
    ∃ Q : BlockBases Z, Q.moving.tape = U ∧ Q.dormantMoving.tape = V ∧
      Q.scalar.tape = G ∧ Q.dormantScalar.tape = J := by
  obtain ⟨u, h₁⟩ := exists_block hu
  obtain ⟨v, h₂⟩ := exists_block hv
  obtain ⟨g, h₃⟩ := exists_block hg
  obtain ⟨j, h₄⟩ := exists_block hj
  exact ⟨⟨u, g, v, j⟩, h₁, h₂, h₃, h₄⟩

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
    {c : WireSide W h d R b} {w : ℕ} {arc : Bool}

/-- Read the adapted basis and entry bound from the simultaneous
frame for one ordinary flag. Its degree ordering can change. -/
theorem exists_matrix {U : FlagMatrix (systems W h d R I X O).shape} {B : ℝ}
    (hU : Simultaneous (c.presentation I X O w) arc U.tape B) :
    ∃ M : FlagMatrix (systems W h d R I X O).shape, M.tape = U.tape ∧ M.cost ≤ B ∧
      M.Exhibits (c.presentation I X O w) arc := by
  obtain ⟨deg, M, showM, bound, ker, rows⟩ := hU
  let V : FlagMatrix (systems W h d R I X O).shape := ⟨deg, M, showM.unit⟩
  exact ⟨V, showM.eq, (V.cost_le_iff B).mpr bound, ker, rows⟩

namespace BlockBases

variable {H : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape H}
    {p : Location A arc} {E : Extension p} {Q : BlockBases (systems W h d R I X O)}
    {P n k : ℕ} {C s : ℝ}

/-- Select both matrices from the simultaneous frame criterion
on the raw direct sums. The displayed flags and their cost bounds
then hold for this same selection of matrices. -/
theorem select (q : Q.Readings c E) (moving : W.α → ℝ) (energy allowance : ℝ)
    (cuts : c.basis.MovingCuts moving c.forgotten)
    (hk : 2 ≤ k) (hs : 1 / 2 ≤ s) (hm : ∀ j, |Basis.listMarker A energy moving j| ≤ P)
    (h₁ : Fits P Q.first.tape) (h₂ : Fits P Q.second.tape)
    (ha : allowance ≤ Real.exp (C * (k : ℝ) ^ s))
    (hu : Simultaneous (c.presentation I X O w) arc Q.first.tape (Real.exp (C * (k : ℝ) ^ s)))
    (hv : Simultaneous (c.presentation I X O w) arc Q.second.tape ((k : ℝ) ^ n)) :
    ∃ M : Matrices W I X O h d R,
      M.moving = moving ∧ M.allowance = allowance ∧ Q.Presents M ∧ c.Blocks E w M ∧
      M.Bounded A energy k s (C + 2 * (↑(2 * (P + 1) : ℕ) : ℝ)) (2 * (P + 1) + n) P := by
  obtain ⟨U, he, hU, hu'⟩ := exists_matrix hu
  obtain ⟨V, hf, hV, hv'⟩ := exists_matrix hv
  let M : Matrices W I X O h d R := ⟨moving, U, V, allowance⟩
  obtain ⟨e₁, e₂⟩ := (FlagMatrix.tape_eq_iff _ _).mp he
  obtain ⟨e₃, e₄⟩ := (FlagMatrix.tape_eq_iff _ _).mp hf
  have hM : Q.Presents M := ⟨e₁, e₂, e₃, e₄⟩
  refine ⟨M, rfl, rfl, hM, blocks w q hM cuts hu' hv', ?_⟩
  rw [← he] at h₁
  rw [← hf] at h₂
  exact FlagMatrix.estimates_of_cost hk hs hm ((U.fits_iff P).mp h₁)
    ((V.fits_iff P).mp h₂) hU hV ha

end BlockBases

end WireSide

namespace WireSide.BlockBases

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
  {H : Ranks.Hodge h d R} {k n w : ℕ} {s C energy : ℝ}

variable {A : HodgeData (systems W h d R I X O).shape H} {p : Location A false} {p' : Location A true}
  {F : Extension p} {G : Extension p'} {Q Q' : BlockBases (systems W h d R I X O)}
  {c a : WireSide W h d R b}

/-- The two applications of the simultaneous frame criterion at
one centre, in ordinary coordinates. The allowance for conversion
is recorded before the final basis is selected. -/
structure Frames (c : WireSide W h d R b) (w : ℕ) (A : HodgeData (systems W h d R I X O).shape H)
    (arc : Bool) (Q : BlockBases (systems W h d R I X O)) (moving : W.α → ℝ) (energy allowance : ℝ)
    (k : ℕ) (s C : ℝ) (n : ℕ) : Prop where
  cuts : c.basis.MovingCuts moving c.forgotten
  marker : ∀ j, |Basis.listMarker A energy moving j| ≤ b.radius
  active : Fits b.radius Q.first.tape
  dormant : Fits b.radius Q.second.tape
  conversion : allowance ≤ Real.exp (C * (k : ℝ) ^ s)
  first : Simultaneous (c.presentation I X O w) arc Q.first.tape (Real.exp (C * (k : ℝ) ^ s))
  second : Simultaneous (c.presentation I X O w) arc Q.second.tape ((k : ℝ) ^ n)

/-- Choose both displays on a single identified lift. The constants are common to
all lifts at the retained pair. Retain the two raw block witnesses
and allowances for the later centre and conversion tests. -/
theorem paired {μ ν : W.α → ℝ} {B D : ℝ} (hk : 2 ≤ k) (hs : 1 / 2 ≤ s)
    (q : Q.Readings c F) (q' : Q'.Readings a G)
    (t : Q.Frames c w A false μ energy B k s C n)
    (t' : Q'.Frames a w A true ν energy D k s C n)
    (e : c.source.forgotten.α ≃ a.source.forgotten.α)
    (hm : ∀ j, c.forgotten j = a.forgotten (e j))
    (hf : ∀ r, Module.finrank ℂ (c.forgottenTape Q.moving r) =
      Module.finrank ℂ (a.forgottenTape Q'.moving r))
    (hg : ∀ r, Module.finrank ℂ (c.forgottenTape Q.dormantMoving r) =
      Module.finrank ℂ (a.forgottenTape Q'.dormantMoving r)) :
    ∃ M N : Matrices W I X O h d R,
      Q.Presents M ∧ Q'.Presents N ∧
      M.moving = μ ∧ N.moving = ν ∧ M.allowance = B ∧ N.allowance = D ∧
      c.Blocks F w M ∧ a.Blocks G w N ∧ c.sameKernel a w M N ∧
      (LiftMatrices.mk H A M N).Valid c a energy w k s
        (C + 2 * (↑(2 * (b.radius + 1) : ℕ) : ℝ)) (2 * (b.radius + 1) + n) := by
  obtain ⟨M, mu, mb, m, mc, mh⟩ := select q μ energy B t.cuts hk hs t.marker
    t.active t.dormant t.conversion t.first t.second
  obtain ⟨N, nu, nd, l, lc, lh⟩ := select q' ν energy D t'.cuts hk hs t'.marker
    t'.active t'.dormant t'.conversion t'.first t'.second
  have hs' := sameKernel w q q' m l e hm hf hg
  exact ⟨M, N, m, l, mu, nu, mb, nd, mc, lc, hs', mh, lh,
    WireSide.sameKernel.raw c a energy w A M N hs'⟩

end WireSide.BlockBases

namespace FlagMatrix

variable {S : Shape} {U : FlagMatrix S} {B D : ℝ}

/-- Multiply the two ordinary changes. This form also bounds the
reversed product on the inverse basis. -/
private theorem product {ι : Type} [Fintype ι] {X Y : Matrix ι ι ℂ}
    (hx : ∀ i j, ‖X i j‖ ≤ B) (hy : ∀ i j, ‖Y i j‖ ≤ D) (i j : ι) :
    ‖(X * Y) i j‖ ≤ Fintype.card ι * (B * D) := by
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : ι, B * D := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hx i l) (hy l j) (norm_nonneg _) ((norm_nonneg _).trans (hx i l))
    _ = _ := by simp

/-- The cost of the adapted full basis includes a single factor
for the number of list columns. -/
theorem adapt_cost (h : U.cost ≤ B)
    {T : Matrix (ListIndex S) (ListIndex S) ℂ} (hu : IsUnit T)
    (ht : ∀ i j, ‖T i j‖ ≤ D ∧ ‖T⁻¹ i j‖ ≤ D) :
    (U.adapt T hu).cost ≤ Fintype.card (ListIndex S) * (B * D) := by
  apply (cost_le_iff _ _).mpr
  have hh := (U.cost_le_iff _).mp h
  intro i j
  change ‖(U.mat * T) i j‖ ≤ _ ∧ ‖(U.mat * T)⁻¹ i j‖ ≤ _
  rw [Matrix.mul_inv_rev]
  refine ⟨product (X := U.mat) (Y := T) (fun x y => (hh x y).1) (fun x y => (ht x y).1) i j, ?_⟩
  rw [mul_comm B D]
  exact product (X := T⁻¹) (Y := U.mat⁻¹) (fun x y => (ht x y).2) (fun x y => (hh x y).2) i j

variable {k n : ℕ} {C s : ℝ}

/-- The active and dormant block changes and the two adaptations
can all use a common pair of bounds. -/
theorem active_price (hk : 2 ≤ k) (hs : 1 / 2 ≤ s)
    (hd : Fintype.card (ListIndex S) ≤ k) :
    (Fintype.card (ListIndex S) : ℝ) *
      (Real.exp (C * (k : ℝ) ^ s) * Real.exp (C * (k : ℝ) ^ s)) ≤
      Real.exp ((C + C + 2) * (k : ℝ) ^ s) := by
  rw [← Real.exp_add, ← add_mul]
  have h := pay_power (C := C + C) hk hs 1
  rw [pow_one, Nat.cast_one, mul_one] at h
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Real.exp_pos _).le) h

theorem dormant_price (hd : Fintype.card (ListIndex S) ≤ k) :
    (Fintype.card (ListIndex S) : ℝ) * ((k : ℝ) ^ n * (k : ℝ) ^ n) ≤
      (k : ℝ) ^ (1 + (n + n)) := by
  rw [pow_add, pow_one, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)

end FlagMatrix

namespace WireSide.BlockBases

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
  {P k n : ℕ} {C s : ℝ}

/-- Two changes that respect the degree orders of the original
four bases. The matrices and their inverses are in ordinary
coordinates. -/
structure Changes (Q : BlockBases (systems W h d R I X O)) where
  active : Matrix (ListIndex (systems W h d R I X O).shape) (ListIndex (systems W h d R I X O).shape) ℂ
  dormant : Matrix (ListIndex (systems W h d R I X O).shape) (ListIndex (systems W h d R I X O).shape) ℂ
  hu : IsUnit active
  hv : IsUnit dormant
  first : ShiftGE Q.first.degree Q.first.degree 0 active
  second : ShiftGE Q.second.degree Q.second.degree 0 dormant

namespace Changes

variable {Q : BlockBases (systems W h d R I X O)} (T : Changes Q) (moving : W.α → ℝ) (allowance : ℝ)

/-- Use exactly the two adapted matrices in both the display
and the retained lift. -/
def matrices : Matrices W I X O h d R :=
  Q.adapt moving allowance T.hu T.hv

theorem presents : Q.Presents (T.matrices moving allowance) :=
  presents_of_degrees rfl rfl (Q.first.adapt_respects T.hu T.first)
    (Q.second.adapt_respects T.hv T.second)

/-- Bounds on each independent block and on the adapting matrices,
before passing to moving coordinates. -/
structure Costs (B D : ℝ) : Prop where
  moving : Q.moving.Bounded B
  scalar : Q.scalar.Bounded B
  dormantMoving : Q.dormantMoving.Bounded D
  dormantScalar : Q.dormantScalar.Bounded D
  active : ∀ i j, ‖T.active i j‖ ≤ B ∧ ‖T.active⁻¹ i j‖ ≤ B
  dormant : ∀ i j, ‖T.dormant i j‖ ≤ D ∧ ‖T.dormant⁻¹ i j‖ ≤ D

/-- The new constants work for every lift satisfying the ordinary
entry bounds. They depend only on the old constants and the
common radius. -/
theorem bounded (A : HodgeData (systems W h d R I X O).shape H) (energy : ℝ)
    (hk : 2 ≤ k) (hs : 1 / 2 ≤ s)
    (hd : Fintype.card (ListIndex (systems W h d R I X O).shape) ≤ k) (hc : 0 ≤ C)
    (hm : ∀ j, |Basis.listMarker A energy moving j| ≤ P)
    (h₁ : Fits P Q.first.tape) (h₂ : Fits P Q.second.tape)
    (ha : allowance ≤ Real.exp (C * (k : ℝ) ^ s))
    (cost : T.Costs (Real.exp (C * (k : ℝ) ^ s)) ((k : ℝ) ^ n)) :
    (T.matrices moving allowance).Bounded A energy k s
      (C + C + 2 + 2 * (↑(2 * (P + 1) : ℕ) : ℝ)) (2 * (P + 1) + (1 + (n + n))) P := by
  have hF : Q.first.cost ≤ Real.exp (C * (k : ℝ) ^ s) :=
    blockMatrix_cost _ _ _ (by positivity) cost.moving cost.scalar
  have hG : Q.second.cost ≤ (k : ℝ) ^ n :=
    blockMatrix_cost _ _ _ (by positivity) cost.dormantMoving cost.dormantScalar
  apply FlagMatrix.estimates_of_cost hk hs hm
  · exact (Q.first.fits_iff P).mp h₁
  · exact (Q.second.fits_iff P).mp h₂
  · exact (FlagMatrix.adapt_cost hF T.hu cost.active).trans (FlagMatrix.active_price hk hs hd)
  · exact (FlagMatrix.adapt_cost hG T.hv cost.dormant).trans (FlagMatrix.dormant_price hd)
  exact ha.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

end Changes

end WireSide.BlockBases

end

end SectionConjecture.LogBound.JointPlan.Centres
