import SectionConjecture.LogBound.PriceChange.Action
import SectionConjecture.LogBound.PriceChange.MarkedAllowance
import SectionConjecture.LogBound.ScalarSteps.MarkedTransport
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.TailDecay

/-!
# Scalar jets at the original prices

Section 23.8 and addendum Supplement 4. We import the finite GHZ
states from a supported sample agreeing with the issued prices on
the cloud. The interpolation, the loops and the strip estimates
belong to the original chart. The two-temperature estimate concerns
only finite states, so it descends along the same cell isometry.

The motor and buffer adapt `Schanuel/GHZ/CoreStates.lean` and
`Schanuel/GHZ/TailBounds.lean` in `lean/OAI/NumberTheory/Transcendence`
of `openai/math` (Apache-2.0), revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`. The changes allow the
template states and the interpolation to come from different prices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit ShiftedLattice CAT
open PeriodBounds HodgeBounds.FourierGates SurfaceEnergy.JetCost

variable {ι : Type} {W : Env ι} {p' : ∀ i, ThermalPrice.Thermal (W.t i)}
    (he : ∀ᶠ i in W.U, W.price i = p' i)
    [InterpolationSystem] (G : GHZ.System (modify W p'))
    {X Y : ThermalReg W.thermalScale}

/-- The supported template as a finite cell at the original prices. -/
def rawGhz (X : ThermalReg W.thermalScale) (b t : ℝ) : Cell W X :=
  (equiv he X).symm (G.ghz X b t)

/-- Returning to the supported prices gives the specified template. -/
theorem cell_rawGhz (X : ThermalReg W.thermalScale) (b t : ℝ) :
    cell he (rawGhz he G X b t) = G.ghz X b t := (equiv he X).apply_symm_apply _

private theorem balanced_rawGhz (X : ThermalReg W.thermalScale) (b t : ℝ) :
    Balanced (cellO W X) (rawGhz he G X b t) := by
  rw [Circuit.Balanced, ← cell_dist he, ← cell_dist he (cellO W X), cell_pack, cell_pack,
    cell_origin, cell_rawGhz]
  exact G.balanced_ghz X b t

/-- The pulled-back state is balanced already at the original prices. -/
def rawCore (X : ThermalReg W.thermalScale) (b t : ℝ) : CoreState (Stable (Cell W)) X :=
  ⟨Stable.pure (rawGhz he G X b t), by
    rw [← Stable.pure_basePt, Stable.balanced_pure]
    exact balanced_rawGhz he G X b t⟩

private theorem val_rawCore (X : ThermalReg W.thermalScale) (b t : ℝ) :
    (rawCore he G X b t).val = Stable.pure (rawGhz he G X b t) := rfl

open CoreState

/-- The original disk structure with the supported finite templates. -/
def rawMotor : ThermalSystem W.thermalScale where
  state := CoreState (Stable (Cell W))
  run_congr h x := val_injective (MatrixIso.run_congr _ _ h x.val)
  perm_small e h x := val_injective (MatrixIso.perm_small e h x.val)
  ghz := rawCore he G
  cold := origin _
  pack_cold X Y := (origin_pair X Y).symm
  run_cold e := val_injective (MatrixIso.run_perm_base (Stable (Cell W)) e)
  cold_unit := origin_unit
  ghz_zero X := by
    apply CoreState.ext
    rw [val_rawCore, val_origin, ← Stable.pure_basePt]
    apply congrArg Stable.pure
    apply (cell_isometry he _).injective
    rw [cell_rawGhz, G.ghz_zero]
    exact (cell_origin he X).symm
  ghz_unit h := by
    apply CoreState.ext
    rw [val_rawCore, val_vac, ← Stable.pure_vac]
    apply congrArg Stable.pure
    apply (cell_isometry he _).injective
    rw [cell_rawGhz, G.ghz_unit h]
    exact (cell_origin he _).symm
  pack_ghz hX hY _ _ h := by
    apply CoreState.ext
    simp only [val_pack, val_rawCore, ← Stable.pure_pack]
    apply congrArg Stable.pure
    apply (cell_isometry he _).injective
    simp only [cell_pack, cell_rawGhz, G.pack_ghz hX hY h]
  dist_ghz_sq hX _ _ _ _ h h' := by
    rw [← dist_val, val_rawCore, val_rawCore, Stable.dist_pure, ← cell_dist he,
      cell_rawGhz, cell_rawGhz]
    exact G.dist_ghz_sq hX h h'
  run_ghz e hX _ _ h := by
    apply CoreState.ext
    rw [val_run, val_rawCore, val_rawCore, ← Stable.pure_run]
    apply congrArg Stable.pure
    apply (cell_isometry he _).injective
    rw [cell_run, cell_rawGhz, cell_rawGhz]
    exact G.run_ghz e hX h
  ghz_ctrl e he₀ hX hY _ _ _ _ ha hb hc := by
    apply CoreState.ext
    simp only [val_run, val_pack, val_rawCore, ← Stable.pure_pack, ← Stable.pure_run]
    apply congrArg Stable.pure
    apply (cell_isometry he _).injective
    simp only [cell_run, cell_pack, cell_rawGhz]
    exact G.ghz_ctrl e he₀ hX hY ha hb hc
  ghz_unitary g hg hX b := by
    apply CoreState.ext
    rw [val_run, val_rawCore, ← Stable.pure_run]
    apply congrArg Stable.pure
    apply (cell_isometry he _).injective
    rw [cell_run, cell_rawGhz]
    exact G.ghz_unitary g hg hX b

/-- The raw call bound follows directly from the identical calls at
the supported prices. -/
theorem raw_decay (hX : X.Warm) {a b c d : ℝ} (h : a ≤ b) (h' : c ≤ d)
    {s : ℝ} (hs : 0 ≤ s) :
    call (rawGhz he G X a b) (rawGhz he G X c d) s ≤
      let r := dist (rawGhz he G X a b) (rawGhz he G X c d)
      2 * r * Real.exp (-s / r) := by
  rw [← cell_call he, ← cell_dist he, cell_rawGhz, cell_rawGhz]
  exact G.call_decay hX h h' hs

/-- The buffer uses the original strip projections. -/
@[instance_reducible] def rawBuffered : (rawMotor he G).Buffered where
  tail A := CoreState.coreFee (X := Stable (Cell W)) (A := A)
  wTail A := CoreState.wFee (X := Stable (Cell W)) (A := A)
  massTail := CoreState.massFee (X := Stable (Cell W))
  tailNorm_ghz {X} hw {b t b' t'} h h' s := by
    let x := Stable.pure (rawGhz he G X b t)
    let y := Stable.pure (rawGhz he G X b' t')
    change s * dist x (clip x y (max s 0)) ≤ 100 * dist x y ^ 2
    refine le_trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
      (decay_clip ?_ ?_ _)
    · unfold x y
      rw [Stable.call_pure, Stable.dist_pure]
      exact raw_decay he G hw h h'
    · unfold x y
      rw [Stable.call_pure, Stable.dist_pure]
      exact raw_decay he G hw h' h
  dist_run_close d _ hs h x := CoreState.dist_run_close d hs h x

private theorem raw_unitCtrl : (rawMotor he G).UnitCtrl := by
  intro X Y hX hY a b c ha hb g hu hz
  change run g (rawCore he G X a c ⊠ rawCore he G Y b b) =
    rawCore he G X a c ⊠ rawCore he G Y b b
  apply CoreState.ext
  simp only [val_run, val_pack, val_rawCore, ← Stable.pure_pack, ← Stable.pure_run]
  apply congrArg Stable.pure
  apply (cell_isometry he _).injective
  simp only [cell_run, cell_pack, cell_rawGhz]
  exact G.unit_ctrl hX hY ha hb g hu hz

private theorem pair_charge [Disk.AtHeat (modify W p')] (u v : ℝ) (g : X ◇ Y ⇝ X ◇ Y) :
    let A := (rawMotor he G).ghz X u u ⊠ (rawMotor he G).ghz Y v v
    let B := (ScalarSteps.motor G).ghz X u u ⊠ (ScalarSteps.motor G).ghz Y v v
    dist (run g A) A = dist (run g B) B := by
  change dist (run g (rawCore he G X u u ⊠ rawCore he G Y v v))
    (rawCore he G X u u ⊠ rawCore he G Y v v) =
      dist (run g (G.coreGHZ X u u ⊠ G.coreGHZ Y v v)) (G.coreGHZ X u u ⊠ G.coreGHZ Y v v)
  simp only [← CoreState.dist_val, val_run, val_pack, val_rawCore, G.val_coreGHZ,
    ← Stable.pure_pack, ← Stable.pure_run, Stable.dist_pure]
  rw [← cell_dist he, cell_run, cell_pack, cell_rawGhz, cell_rawGhz]

/-- The two-temperature bound is a finite displacement of two wires.
Only the supported motor uses the sampling witness. -/
theorem raw_flame : (rawMotor he G).TwoTempBound ThermalSystem.peak where
  one_le := ThermalSystem.one_le_peak
  bound := by
    intro te P u v hu hv a ha p q i j hp hi d h g x hg
    have : Disk.AtHeat (modify W p') := ⟨te⟩
    exact (congrArg (fun r => r * √(Real.log P.k))
      (pair_charge he G (P.k * u) (P.k * v) d)).trans_le
      ((ScalarSteps.equipment G).flame.bound te P hu hv ha hp hi d hg)

/-- All the scalar transport inputs for the motor on original cells. -/
@[instance_reducible] def rawEquipment : (rawMotor he G).Kit :=
  letI : (rawMotor he G).Buffered := rawBuffered he G
  let p := CoreState.rowMapFee (X := Stable (Cell W))
  { gauge := inferInstanceAs (Disk.Gauge (CoreState (Stable (Cell W))))
    tightFix := ⟨fun g h _ => CoreState.val_injective
      (MatrixIso.run_base_of_tight (Stable (Cell W)) g h)⟩
    unitCtrl := raw_unitCtrl he G
    dialLaw := MatrixIso.dialLaw_core (Stable (Cell W))
    flame := raw_flame he G
    pal := p.choose
    tailed := p.choose_spec }

section Chart

variable {F : Pod ι} {S : PeriodBounds.Mask (Safe F.C.mood)} [S.Full] {A : Safe F.C.mood}
    {p : ∀ i, ThermalPrice.Thermal (F.W.t i)}
    (h : ∀ᶠ i in F.W.U, F.W.price i = p i) (U : GHZ.System (modify F.W p))

private def present (x : Dome F.C S A) : CoreState (Stable (Cell F.W)) A.post :=
  ⟨x.val.cell, by
    rw [← ScalarSteps.origin_cell (S := S), AuxiliaryCompletion.balanced_cell]
    exact x.balanced⟩

omit [S.Full] in
private theorem isometry_present : Isometry (present (F := F) (S := S) (A := A)) :=
  Isometry.of_dist_eq fun _ _ => rfl

private theorem wMap_present : WMap (present (F := F) (S := S) (A := A)) where
  continuous := isometry_present.continuous
  map a b e := CoreState.val_injective
    (Dome.hosted.wMap.map a (CoreState.loopVal (X := Stable (Cell F.W)) b)
      fun z => congrArg CoreState.val (e z))

private def modelPoint (x : Dome F.C S A) : rawMotor h U A.post := present x

private def read (x : Dome F.C S A) : StateLimit (rawMotor h U) A.post :=
  StateLimit.pure (rawMotor h U) (modelPoint h U x)

private theorem loop (x y : Dome F.C S A) (f : C(Circle, Dome F.C S A))
    (p : Circle → (A.post ⇝ A.post)) (good : Set Circle) {ε r : ℝ}
    (hc : dist (wCenter f) y ≤ ε) (hr : ∀ z, dist (f z) x ≤ r)
    (hb : ∀ z ∈ good, dist (f z).val.cell (run (p z) x.val.cell) ≤ ε) :
    ∃ v : C(Circle, StateLimit (rawMotor h U) A.post), dist (wCenter v) (read h U y) ≤ ε ∧
      (∀ z, dist (v z) (read h U x) ≤ r) ∧ ∀ z ∈ good,
        dist (v z) (run (R := ThermalReg F.W.thermalScale) (p z) (read h U x)) ≤ ε := by
  have hi : Isometry (read h U (S := S) (A := A)) :=
    (StateLimit.isometry_pure _).comp isometry_present
  have hw : WMap (read h U (S := S) (A := A)) :=
    (StateLimit.wMap_pure _).comp wMap_present
  let v : C(Circle, StateLimit (rawMotor h U) A.post) := ⟨_, hi.continuous.comp f.continuous⟩
  refine ⟨v, ?_, fun z => (hi.dist_eq (f z) x).trans_le (hr z), ?_⟩
  · rw [← hw.map f v (fun _ => rfl), hi.dist_eq]
    exact hc
  · intro z hz
    change dist (read h U (f z)) _ ≤ _
    rw [read, read, ← StateLimit.pure_run, StateLimit.dist_pure]
    exact hb z hz

attribute [local instance] rawEquipment

omit [S.Full] in
private theorem tail_strip (x : Dome F.C S A) {z : AuxiliaryCompletion F.C S A} {s : ℝ}
    (hz : Strip z (AuxiliaryCompletion.o F.C S A) s) :
    tailNorm (StateLimit.cold (rawMotor h U) A.post) (read h U x) s ≤ dist x.val z := by
  rw [tailNorm_comm, StateLimit.cold, read]
  apply le_of_tendsto' ((StateLimit.lim_pure (rawMotor h U) (modelPoint h U x)).tailNorm
    (StateLimit.lim_pure _ ((rawMotor h U).cold A.post)) s)
  intro n
  change dist x.val.cell (clip x.val.cell (basePt A.post) (max s 0)) ≤ _
  rw [max_eq_left hz.nonneg, ← ScalarSteps.origin_cell (S := S)]
  exact clip_nearest hz x.val

end Chart

open Topology Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames FlagConstruction TorusPaths
open TorusActions TorusCovariance
open ScalarSteps (point turn marked_model_leg)

variable {F : Pod ι} {P : ∀ i, ThermalPrice.Thermal (F.W.t i)}
  {S : PeriodBounds.Mask (Safe F.C.mood)} [S.Full] {A : Safe F.C.mood}
  {s : Shape} {N : ℕ} [NeZero N] {c : s.Code} {i : s.Q} {η H t T B ζ τ : ℝ} {C K : ℕ}
  {D : ι → ℕ} [∀ j, NeZero (D j)]
  {x : Bool → ι → s.Q → ℂ} {u : Bool → s.Q → ℂ}

attribute [local instance] rawEquipment

variable (h : ∀ᶠ j in F.W.U, F.W.price j = P j)
    (U : GHZ.System (modify F.W P)) (p : Action s N A.post)
    (r : ∀ b j, Endpoint N (point (x b j)))
    (v : AbsoluteValue ℂ ℝ) (hv : ∀ z, v z = ‖z‖)
    (supply : DiskEstimates s C K τ H) (order : H ^ K ≤ (N : ℝ))
    (code : s.CodeBounds c (H ^ C)) (ends : ∀ a, s.AdmissibleEndpoint c H (u a))
    (off : ∀ a b, EqOutside i (u a) (u b))
    (drift : ∀ a, Tendsto (x a) F.W.thermalScale.U (𝓝 (u a)))
    (fixed : ∀ a b, ∀ᶠ j in F.W.thermalScale.U, EqOutside i (x a j) (x b j))
    (hH : 100 ≤ H) (tune : Tuned F.W.thermalScale D η H)
    (y : Bool → Dome F.C S A) (q : ErrorBudget η t T (B * 2) ζ τ τ)
    (z₁ z₂ : Bool → AuxiliaryCompletion F.C S A)
    (strip₁ : ∀ a, Strip (z₁ a) (AuxiliaryCompletion.o F.C S A) t)
    (strip₂ : ∀ a, Strip (z₂ a) (AuxiliaryCompletion.o F.C S A) T)
    (short : ∀ a, dist (y a).val (z₁ a) ≤ η / 2)
    (deep : ∀ a, dist (y a).val (z₂ a) ≤ ζ / 2)
    (loops : ∀ a b (l : s.Label c i N), HasHorizontalDisk τ H K (u a) (u b) l →
      ∃ f : C(Circle, Dome F.C S A), dist (wCenter f) (y b) ≤ τ / 2 ∧
        (∀ z, dist (f z) (y a) ≤ B) ∧ ∀ z ∈ l.good,
          dist (f z).val.cell
            (run (R := ThermalReg F.W.thermalScale)
              (MatrixIso.perm fun j => p j (l.jump z)) (y a).val.cell) ≤ τ / 2)

include h U p r v hv supply order code ends off drift fixed hH y in
/-- Use just the finite menus of horizontal disks chosen at the limiting
logarithms. This lets the plays for all labels be taken on one cast. -/
theorem scaled_marked_transport_of_menu {k R ρ : ℝ} {m : ℕ} (hk : 2 ≤ k)
    (hR : R = signal k (m + 3)) (tuned : Tuned F.W.thermalScale D (R * ρ) H)
    (budget : ErrorBudget ρ t T (B * 2) ζ τ τ)
    (z₁ z₂ : Bool → AuxiliaryCompletion F.C S A)
    (strip₁ : ∀ a, Strip (z₁ a) (AuxiliaryCompletion.o F.C S A) (R * t))
    (strip₂ : ∀ a, Strip (z₂ a) (AuxiliaryCompletion.o F.C S A) (R * T))
    (short : ∀ a, dist (y a).val (z₁ a) ≤ R * ρ / 2)
    (deep : ∀ a, dist (y a).val (z₂ a) ≤ R * ζ / 2)
    (menu : Bool → Bool → Finset (s.Label c i N))
    (good : ∀ a b, ReturnLabels τ H K (menu a b) (u a) (u b))
    (loops : ∀ a b, ∀ l ∈ menu a b,
      ∃ f : C(Circle, Dome F.C S A), dist (wCenter f) (y b) ≤ R * τ / 2 ∧
        (∀ z, dist (f z) (y a) ≤ R * B) ∧ ∀ z ∈ l.good,
          dist (f z).val.cell
            (run (R := ThermalReg F.W.thermalScale)
              (MatrixIso.perm fun j => p j (l.jump z)) (y a).val.cell) ≤ R * τ / 2) :
    ∃ d : JetRegister A.post D ⇝ JetRegister A.post D,
      (∀ᶠ j in F.W.thermalScale.U, EqOutside i (x false j) (x true j) ∧
        Small v c i (point (x false j)) ∧ Small v c i (point (x true j)) ∧
        ∀ a : Route N i (point (x false j)) (point (x true j)),
          evalGL j d = Route.port (p j) v c (D j) a (r false j) (r true j)) ∧
      dist (run d (basePt (mode F.W.thermalScale D) ⊠
          run (R := ThermalReg F.W.thermalScale) (turn p (x false) (r false))
            (y false).val.cell))
        (basePt (mode F.W.thermalScale D) ⊠
          run (R := ThermalReg F.W.thermalScale) (turn p (x true) (r true))
            (y true).val.cell) ≤ 3 * 10 ^ 6 * (R * ρ) ∧
      ArchDecay.Within (W := F.W) d (3 * 10 ^ 6 * (R * ρ)) := by
  have fetch (a b) : ∃ B', ∀ᶠ j in F.W.thermalScale.U,
      HasLogDisks H B' (menu a b) (x a j) (x b j) := by
    obtain ⟨B', hB⟩ := (good a b).fetch
    refine ⟨B', ?_⟩
    filter_upwards [((drift a).prodMk_nhds (drift b)).eventually hB, fixed a b]
      with j hj same
    exact hj same
  have fee_eq : 3 * 10 ^ 6 * (R * ρ) / signal k m * signal k m = 3 * 10 ^ 6 * (R * ρ) :=
    div_mul_cancel₀ _ (signal_pos (by linarith only [hk]) _).ne'
  obtain ⟨d, mat, fee⟩ := ScalarSteps.source_leg_of_menu (E := rawMotor h U) p r hk v hv
    ends drift menu (fun a b => (good a b).test) fetch hH hR tuned (fun a => read h U (y a)) budget
    (fun a => (tail_strip h U (y a) (strip₁ a)).trans (short a))
    (fun a => (tail_strip h U (y a) (strip₂ a)).trans (deep a))
    (fun a b l hl => by
      obtain ⟨f, hc, hr, hb⟩ := loops a b l hl
      exact loop h U (y a) (y b) f _ l.good hc hr hb) fee_eq.ge
  rw [fee_eq, read, read, StateLimit.cold, ← StateLimit.pure_run, ← StateLimit.pure_run,
    ← StateLimit.pure_pack, ← StateLimit.pure_pack,
    ← StateLimit.pure_run, StateLimit.dist_pure] at fee
  refine ⟨d, ?_, fee, ScalarSteps.marked_within (W := F.W) p r v hv supply order code ends off
    drift fixed hH tuned mat⟩
  obtain ⟨_, disks⟩ := fetch false true
  filter_upwards [mat, disks] with j hj hd
  exact ⟨hj.1, ScalarSteps.small_of_tube hv hd.tube_left,
    ScalarSteps.small_of_tube hv hd.tube_right, hj.2⟩

include h U p r v hv supply order code ends off drift fixed hH y in
/-- Trcal 449–495, scalar comparison in source units. Use the same
marked step on the original chart for the stable displacement and
both operator bounds in `Installation.scheduled_allowance`. The two
strips, the loops and their errors scale with the paired signal;
the exceptional measure of a horizontal disk remains `τ`. -/
theorem scaled_marked_transport {k R ρ : ℝ} {m : ℕ} (hk : 2 ≤ k)
    (hR : R = signal k (m + 3)) (tuned : Tuned F.W.thermalScale D (R * ρ) H)
    (budget : ErrorBudget ρ t T (B * 2) ζ τ τ)
    (z₁ z₂ : Bool → AuxiliaryCompletion F.C S A)
    (strip₁ : ∀ a, Strip (z₁ a) (AuxiliaryCompletion.o F.C S A) (R * t))
    (strip₂ : ∀ a, Strip (z₂ a) (AuxiliaryCompletion.o F.C S A) (R * T))
    (short : ∀ a, dist (y a).val (z₁ a) ≤ R * ρ / 2)
    (deep : ∀ a, dist (y a).val (z₂ a) ≤ R * ζ / 2)
    (loops : ∀ a b (l : s.Label c i N), HasHorizontalDisk τ H K (u a) (u b) l →
      ∃ f : C(Circle, Dome F.C S A), dist (wCenter f) (y b) ≤ R * τ / 2 ∧
        (∀ z, dist (f z) (y a) ≤ R * B) ∧ ∀ z ∈ l.good,
          dist (f z).val.cell
            (run (R := ThermalReg F.W.thermalScale)
              (MatrixIso.perm fun j => p j (l.jump z)) (y a).val.cell) ≤ R * τ / 2) :
    ∃ d : JetRegister A.post D ⇝ JetRegister A.post D,
      (∀ᶠ j in F.W.thermalScale.U, EqOutside i (x false j) (x true j) ∧
        Small v c i (point (x false j)) ∧ Small v c i (point (x true j)) ∧
        ∀ a : Route N i (point (x false j)) (point (x true j)),
          evalGL j d = Route.port (p j) v c (D j) a (r false j) (r true j)) ∧
      dist (run d (basePt (mode F.W.thermalScale D) ⊠
          run (R := ThermalReg F.W.thermalScale) (turn p (x false) (r false))
            (y false).val.cell))
        (basePt (mode F.W.thermalScale D) ⊠
          run (R := ThermalReg F.W.thermalScale) (turn p (x true) (r true))
            (y true).val.cell) ≤ 3 * 10 ^ 6 * (R * ρ) ∧
      ArchDecay.Within (W := F.W) d (3 * 10 ^ 6 * (R * ρ)) := by
  choose menu good using fun a b => supply.menu i N order code (ends a) (ends b) (off a b)
  exact scaled_marked_transport_of_menu h U p r v hv supply order code ends off drift fixed
    hH y hk hR tuned budget z₁ z₂ strip₁ strip₂ short deep menu good
    (fun a b l hl => loops a b l ((good a b).test l hl))

include h U p r v hv supply order code ends off drift fixed hH tune y q z₁ z₂
  strip₁ strip₂ short deep loops

/-- Row S8 at the two turned dome points. Compare in the stable
space directly, so both points can be used before choosing any
finite scalar representatives. -/
theorem marked_transport_stable :
    ∃ d : JetRegister A.post D ⇝ JetRegister A.post D,
      (∀ᶠ j in F.W.thermalScale.U, EqOutside i (x false j) (x true j) ∧
        ∀ R : Route N i (point (x false j)) (point (x true j)),
          evalGL j d = Route.port (p j) v c (D j) R (r false j) (r true j)) ∧
      dist (run d (basePt (mode F.W.thermalScale D) ⊠
          run (R := ThermalReg F.W.thermalScale) (turn p (x false) (r false))
            (y false).val.cell))
        (basePt (mode F.W.thermalScale D) ⊠
          run (R := ThermalReg F.W.thermalScale) (turn p (x true) (r true))
            (y true).val.cell) ≤ 3 * 10 ^ 6 * η := by
  obtain ⟨d, mat, fee⟩ := marked_model_leg (E := rawMotor h U) p r v hv supply order code ends off
    drift fixed hH tune (fun a => read h U (y a)) q
    (fun a => (tail_strip h U (y a) (strip₁ a)).trans (short a))
    (fun a => (tail_strip h U (y a) (strip₂ a)).trans (deep a))
    (fun a b l hl => by
      obtain ⟨f, hc, hr, hb⟩ := loops a b l hl
      exact loop h U (y a) (y b) f _ l.good hc hr hb)
  rw [read, read, StateLimit.cold, ← StateLimit.pure_run, ← StateLimit.pure_run,
    ← StateLimit.pure_pack, ← StateLimit.pure_pack,
    ← StateLimit.pure_run, StateLimit.dist_pure] at fee
  exact ⟨d, mat, fee⟩

/-- The companion sample supplies the template input of
`ScalarSteps.marked_transport`. Charge the distances of two
finite representatives to the turned endpoints. -/
theorem marked_transport
    (a₀ b₀ : Cell F.W (JetRegister A.post D)) :
    ∃ d : JetRegister A.post D ⇝ JetRegister A.post D,
      (∀ᶠ j in F.W.thermalScale.U, EqOutside i (x false j) (x true j) ∧
        ∀ R : Route N i (point (x false j)) (point (x true j)),
          evalGL j d = Route.port (p j) v c (D j) R (r false j) (r true j)) ∧
      dist (run d a₀) b₀ ≤
        dist (Stable.pure a₀) (basePt (mode F.W.thermalScale D) ⊠
          run (R := ThermalReg F.W.thermalScale) (turn p (x false) (r false))
            (y false).val.cell) +
        3 * 10 ^ 6 * η +
        dist (basePt (mode F.W.thermalScale D) ⊠
          run (R := ThermalReg F.W.thermalScale) (turn p (x true) (r true))
            (y true).val.cell) (Stable.pure b₀) := by
  obtain ⟨d, mat, fee⟩ := marked_transport_stable h U p r v hv supply order code ends off
    drift fixed hH tune y q z₁ z₂ strip₁ strip₂ short deep loops
  refine ⟨d, mat, ?_⟩
  let X := basePt (mode F.W.thermalScale D) ⊠
    run (R := ThermalReg F.W.thermalScale) (turn p (x false) (r false)) (y false).val.cell
  let Y := basePt (mode F.W.thermalScale D) ⊠
    run (R := ThermalReg F.W.thermalScale) (turn p (x true) (r true)) (y true).val.cell
  rw [← Stable.dist_pure (run d a₀), Stable.pure_run]
  refine (dist_triangle _ Y _).trans (add_le_add ?_ le_rfl)
  refine (dist_triangle _ (run d X) _).trans ?_
  rw [dist_run]
  exact add_le_add le_rfl fee


end
end SectionConjecture.LogBound.PriceChange
