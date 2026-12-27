import SectionConjecture.LogBound.SeedEstimates.SelectsNote

/-!
# Read a family of geometric notes on a single circle

For #2721, doubt 3 of #3672. The cost bound uses all phases before the grid is
chosen. Once the grid is fixed we read all the labels at the prescribed pick by
one column on the hot and seed registers. The given rational chart in `NoteAt`
is the identity for the specified symbol on its small disc.

An independent finite marking acts on the arithmetic page. The final permutation
of the whole band and the prepared-sample identity needed by `MarkedFibre.spec_run`
are separate from this geometric comparison (trwindow 92–116).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows
open scoped LaurentSeries Alphabet

universe u w z

/-- The flag heights and the gauge in one comparison already bound the reference
case. The dyadic bound uses the exact move at this phase. Neither bound needs
a choice of measurement or band. -/
theorem NoteAt.control : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, S.Good →
    ∀ {Ctr : Type z} {Tag : Type} {pk : Ctr → S.Pick} {ν : FuelNode S Tag}
      {Φ : LeafFrame Ctr ν} {d q : ℕ} {c : Ctr} {β : ★ℝ} {w : β ∈ Set.Icc S.b₀ S.b₁}
      {u : S.Phase β} {y : Scale.Sm (ixOf ν.J)} {A : GL ν.J ℚ},
      Both (Cost S.k q) (ν.E (pk c)) → NoteAt pk ν Φ d q c w u y A →
      (referenceCase pk ν Φ c w u).Costs S.k q ∧ Both Limited (ν.Y.move (pk c) u.turn) := by
  eventually M =>
  intro _ _ S h Ctr Tag pk ν Φ d q c β w u y A gauge note
  have := h.giant
  have : Giant (swell S.k β) := ⟨(h.puff_gap w).upper⟩
  obtain ⟨reg, polar, ht, move, active, ε, pos, dormant⟩ := note
  let U := referenceCase pk ν Φ c w u
  let g := GeneralLinearGroup.map (Rat.castHom (★ℝ)) A
  let V := U.changeBy g
  have cheap : Both (Subpower S.k) g := both_rat _
  have fits := (‡Scale.PolarizedFrame.fits polar ht).1
  have cost : (OrientationData.sample y V.D).Costs S.k q := ⟨fits, fits, cheap.mul gauge⟩
  have back : (OrientationData.sample y V.D).NearCases S.k β (d + 3) V :=
    ⟨active.symm, ⟨ε, pos, dormant.symm⟩, .refl _⟩
  constructor
  · have co := (cost.of_haze back).changeBy cheap.inv
    rw [show V.changeBy g⁻¹ = U from Case.change_back U g] at co
    exact co
  · let a := GeneralLinearGroup.map (Rat.castHom (★ℚ_[2])) A
    have lim : Both Limited a := both_rat _
    have eq : a * ν.Y.move (pk c) u.turn = Scale.sailMove y := Units.ext move
    rw [← inv_mul_cancel_left a (ν.Y.move (pk c) u.turn), eq]
    exact lim.inv.mul (‡Scale.sailMove_regular ν.J y reg).2

/-- Even a phase omitted by the grid has the same cost bound. -/
theorem NoteBounds.costs : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, S.Good →
    ∀ {Ctr : Type z} {Tag : Type} {pk : Ctr → S.Pick} {ν : FuelNode S Tag}
      {Φ : LeafFrame Ctr ν} {allowed : Notes Ctr ν} {d q m : ℕ},
      NoteBounds pk ν Φ allowed d q → q ≤ m → LeafCosts pk ν Φ m := by
  eventually M =>
  intro _ _ S h Ctr Tag pk ν Φ allowed d q m bounds hm c β w u
  obtain ⟨y, hy⟩ := bounds.cover c w u
  obtain ⟨A, hA⟩ := bounds.phase c w u y hy
  exact (‡NoteAt.control h (bounds.gauge c) hA).1.mono hm

/-- Read only the selected labels, using the gap of the issued meter.
When there are labels, the move square at any one of them bounds the same
turn-zero reset. A turn-zero sample need not be among the labels. -/
theorem NoteAt.reads_selected : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale},
    ∀ {Ctr : Type z} {Tag : Type} {pk : Ctr → S.Pick} {ν : FuelNode S Tag}
      {Φ : LeafFrame Ctr ν} {d q m : ℕ},
      q ≤ m →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} (o : OrientationData S.k β a d)
        (width : rig.width = t.width) {K : Band}, t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin m) K →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (x : L → Scale.Sm (ixOf ν.J)),
      (∀ j, ∃ A, NoteAt pk ν Φ d q c w (ph j) (x j) A) →
      (∀ j, (referenceCase pk ν Φ c w (ph j)).Costs S.k m) →
      (∀ j, Both Limited (ν.Y.across (pk c) (ph j).turn (pk c) 0)) →
      Reads (o.toRegisterModel.recast t width)
        (fun j => (hot a t (K.line ν.J)).pack (readout o.W K (x j)))
        (fun j => untwist (ν.Y.across (pk c) (ph j).turn (pk c) 0)
          (o.meter.run K (referenceCase pk ν Φ c w (ph j)))) := by
  eventually M =>
  intro _ _ S Ctr Tag pk ν Φ d q m hm a t β o width K lo warm wide c w L ph x notes costU moves
  have := o.giant
  have := o.giant'
  choose A note using notes
  let U j := referenceCase pk ν Φ c w (ph j)
  let g j := GeneralLinearGroup.map (Rat.castHom (★ℝ)) (A j)
  let V j := (U j).changeBy (g j)
  have cheap (j) : Both (Subpower S.k) (g j) := both_rat _
  have costV (j) : (V j).Costs S.k m := (costU j).changeBy (cheap j)
  have lim (j) := (‡Scale.sailMove_regular ν.J (x j) (note j).1).2
  let f := fun j => (A j).val.map (Rat.castHom (★ℚ_[2]))
  let G := fun j => ν.Y.across (pk c) (ph j).turn (pk c) 0
  let H := fun j => Scale.sailMove (x j)
  obtain ⟨r, hr, sq⟩ : ∃ r : Matrix ν.J ν.J (★ℚ_[2]), MaxEntry Limited r ∧
      ∀ j, f j * (G j).val = (H j).val * r := by
    rcases isEmpty_or_nonempty L with hempty | nonempty
    · exact ⟨1, MaxEntry.one, fun j => isEmptyElim j⟩
    let i := Classical.choice nonempty
    have square (j) : f j * (G j).val = (H j).val * (ν.Y.move (pk c) 0)⁻¹.val := by
      unfold G f H
      rw [ComparisonFamily.across, Units.val_mul]
      erw [← Matrix.mul_assoc, (note j).2.2.2.1]
    refine ⟨_, ?_, square⟩
    have val : MaxEntry Limited (f i) := max_rat _
    have bound := (lim i).back.mul (val.mul (moves i).val)
    change MaxEntry Limited ((H i)⁻¹.val * (f i * (G i).val)) at bound
    rwa [square, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at bound
  refine Reads.into (b := o.toRegisterModel.recast t width) (d := o.meter) (K := K)
    (U := U) (V := V) (y := fun j => readout o.W K (x j))
    (G := G) (H := H) (f := fun j => (A j).val) (r := r) wide costU costV moves lim hr sq
    (fun j => (U j).into_change o.meter.gap (cheap j)) (Reads.single fun j => ?_)
  obtain ⟨reg, polar, ht, _, act, dorm⟩ := note j
  have near : (V j).NearCases S.k β (d + 3) (OrientationData.sample (x j) (V j).D) :=
    ⟨act, dorm, .refl _⟩
  rw [‡recentered]
  exact ‡seed o width lo warm reg polar (ht.trans (Nat.cast_le.mpr hm)) (costV j).gauge
    wide (costV j).good near rfl

/-- All the selected notes at one centre, with one hot register and one reset
at turn zero for the entire label set. The geometric note can vary with the label. -/
theorem NoteBounds.reads : ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, S.Good →
    ∀ {Ctr : Type z} {Tag : Type} {pk : Ctr → S.Pick} {ν : FuelNode S Tag}
      {Φ : LeafFrame Ctr ν} {allowed : Notes Ctr ν} {d q m : ℕ},
      NoteBounds pk ν Φ allowed d q → q ≤ m →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} (o : OrientationData S.k β a d)
        (width : rig.width = t.width) {K : Band}, t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin m) K →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (x : L → Scale.Sm (ixOf ν.J)), (∀ j, x j ∈ allowed c w (ph j)) →
      Reads (o.toRegisterModel.recast t width)
        (fun j => (hot a t (K.line ν.J)).pack (readout o.W K (x j)))
        (fun j => untwist (ν.Y.across (pk c) (ph j).turn (pk c) 0)
          (o.meter.run K (referenceCase pk ν Φ c w (ph j)))) := by
  eventually M =>
  intro _ _ S h Ctr Tag pk ν Φ allowed d q m bounds hm a t β o width K lo warm wide c w L ph x hx
  -- The reset uses the same pick even when the labels omit turn zero.
  obtain ⟨u, hu⟩ := ‡Scale.Phase.exists_turn S β 0
  obtain ⟨y, hy⟩ := bounds.cover c w u
  obtain ⟨A₀, note₀⟩ := bounds.phase c w u y hy
  have zero := (‡NoteAt.control h (bounds.gauge c) note₀).2
  rw [hu] at zero
  choose A note using fun j => bounds.phase c w (ph j) (x j) (hx j)
  have co (j) := ‡NoteAt.control h (bounds.gauge c) (note j)
  exact ‡NoteAt.reads_selected hm o width lo warm wide c w ph x (fun j => ⟨A j, note j⟩)
    (fun j => (co j).1.mono hm) (fun j => (co j).2.mul zero.inv)

/-- On the small discs, the note is the specified symbol value itself. The chart
change is the identity, and the height and gauge bounds precede the choice of depth. -/
theorem pool_notes [Tangent.Current] : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {S : Transport.Scale}, S.Good → ∀ {Tag : Type} (ν : FuelNode S Tag)
      (x : S.PhaseSection (ixOf ν.J)), S.Symbol ν.Y ν.G ν.E 0 x → S.Powered x →
      ∃ q : ℕ, ∀ m, q ≤ m → (∀ c : Pools S, Both (Cost S.k m) (ν.E (poolPick S c))) ∧
        ∀ d, 8 * (d + 3 : ℕ) ≤ S.C → ∀ (c : Pools S) {β : ★ℝ}
          (w : β ∈ Set.Icc S.b₀ S.b₁) (u : S.Phase β),
          NoteAt (poolPick S) ν (fun c => poolFrames S c ν.Y ν.G ν.E)
            d m c w u (x ⟨c.1, β, w, u⟩) 1 := by
  eventually M =>
  intro _ _ S h Tag ν x sym pow
  obtain ⟨q, height, gauge, _⟩ := budget h sym
  refine ⟨q, fun m hm => ⟨fun c => (gauge c.1).relax (.cost (Nat.cast_le.mpr hm)), ?_⟩⟩
  intro d depth c β w u
  let v : S.Visitor := ⟨c.1, β, w, u⟩
  have near := close h v c.2 (‡Scale.Phase.normal h u) sym depth
  have one (U : Case ν.J) : U.changeBy (1 : GL ν.J (★ℝ)) = U := by
    simp only [Case.changeBy, map_one, Units.val_one, push_one, one_mul]
  simp only [NoteAt, referenceCase, pool_bettiCase h, map_one, one, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  exact ⟨‡Scale.regular_powered pow v, sym.gloss v, (height v).trans (Nat.cast_le.mpr hm),
    congrArg Units.val (sym.move v), near.active, near.dormant⟩

open LeafSeat

variable {B : Type} {I : B → FI} {R : B → ℕ → Type} {P : Type w} [Core.Fits.{w}]
  {band : P → Region} {n : FI} {System : Type u} {T : OrdinaryTree System}

/-- Change the source index using the actual equality at this occurrence.
The measured output is left untouched. -/
private theorem read_placed [M : World] [Arith M] [BandRules M]
    {a : ★ Arena} {t : Temp} {ρ : ★ℝ} {b : RegisterModel ρ a t}
    {L : Type} {C : Wire} {Z : L → b.Obj C} {i : Ix} (index : i = ☆n)
    (s : LeafSeat I R band n) (π : ★ P) (W : Sheet a) (f : L → ★(HodgeState.Flags (cols I) R))
    (x : L → Scale.Sm i) (at_seat : ∀ j, placed index s π (f j) = x j)
    (sel : ∀ j, s.seedSource π t.width (song W (f j)) = readout W (cut band π) (s.smooth π (f j)))
    (r : Reads b (fun j => (hot a t ((cut band π).wire i)).pack
      (readout W (cut band π) (x j))) Z) :
    Reads b (fun j => s.source π t (song W (f j))) Z := by
  subst i
  change ∀ j, s.smooth π (f j) = x j at at_seat
  simp only [LeafSeat.source, sel, at_seat]
  exact r

/-- Read a selected label family on the ordinary page with its exact seat order. -/
theorem LeafSeat.transfer_reads (s : LeafSeat I R band n) :
    ∀ᵂ M, ∀ [BandRules M] {a : ★ Arena} {t : Temp} {ρ : ★ℝ} {b : RegisterModel ρ a t}
      {L : Type} {C : Wire} {Z : L → b.Obj C} {i : Ix} (index : i = ☆n)
      (π : ★ P) (W : Sheet a) (f : L → ★(HodgeState.Flags (cols I) R)),
    Reads b (fun j => (hot a t ((cut band π).wire i)).pack
      (readout W (cut band π) (placed index s π (f j)))) Z →
    Reads b (fun j => s.source π t (song W (f j))) Z := by
  have hs := s.selectsNote
  unfold SelectsNote at hs
  eventually M =>
  intro _ a t ρ b L C Z i index π W f reads
  exact read_placed index s π W f _ (fun _ => rfl)
    (fun j => ‡hs π W (f j) t.width) reads

/-- Combine the two ordinary page lemmas with the geometric comparisons.
Only the indicated occurrences are used, including any repeated system. -/
theorem readings_of_pages (seats : Allocation T I R band)
    (emits : ∀ i, (seats i).EmitsSource) (selects : ∀ i, (seats i).SelectsNote) :
    prescribed_leaf_readings.{u,w,z} seats := by
  unfold prescribed_leaf_readings
  unfold EmitsSource at emits
  unfold SelectsNote at selects
  have allE := Filter.eventually_all.mpr emits
  have allS := Filter.eventually_all.mpr selects
  eventually M =>
  intro _ _ S h Ctr pk node index Φ allowed d q tag bounds m hm
  refine ⟨fun i => ‡NoteBounds.costs h (bounds i) hm, ?_⟩
  intro a t β o width π lo warm wide c w L ph f x placed_at member
  have he := ‡allE
  have hs := ‡allS
  constructor
  · apply (T.recipe_all_iff _).mpr
    intro i
    dsimp only
    rw [tag i]
    exact he i π t lo
  · apply (T.recipe_all_iff _).mpr
    intro i
    dsimp only
    rw [tag i]
    exact read_placed (index i) (seats i) π o.W f (x i) (placed_at i)
      (fun j => hs i π o.W (f j) t.width)
      (‡NoteBounds.reads h (bounds i) hm o width lo warm wide c w ph (x i) (member i))

/-- One height bound on all the specified symbols, chosen before the depth and
uniform over the picks and their small discs. -/
theorem pool_readings_of_pages [Tangent.Current] (seats : Allocation T I R band)
    (emits : ∀ i, (seats i).EmitsSource) (selects : ∀ i, (seats i).SelectsNote) :
    prescribed_pool_readings seats := by
  unfold prescribed_pool_readings
  have read := readings_of_pages.{u,w,1} seats emits selects
  unfold prescribed_leaf_readings at read
  eventually M =>
  intro _ _ S h node index x tag symbol
  choose q control using fun i => ‡pool_notes h (node i) (x i) (symbol i).1 (symbol i).2
  obtain ⟨m, hm⟩ := (Set.finite_range q).bddAbove
  refine ⟨m, fun d depth => ?_⟩
  refine ‡read h (poolPick S) node index _ _ d m tag ?_
  intro i
  obtain ⟨gauge, note⟩ := control i m (hm (Set.mem_range_self i))
  refine ⟨gauge, fun _ _ _ _ => Set.singleton_nonempty _, ?_⟩
  rintro c β w u y (rfl : y = x i ⟨c.1, β, w, u⟩)
  exact ⟨1, note d depth c w u⟩

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
