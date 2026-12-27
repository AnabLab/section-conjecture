import SectionConjecture.LogBound.PriceChange.WireBudget
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Rate

/-!
# Storage of the private scalar leaves

Trchoice §23.1 and trwindow 209–221. The scalar mesh already supplies
field and price certificates for each gate and inverse. Its Tate paths
have no sampling exponent, so only the cusp slope is needed in the
common field. Use the calibrated pole allowance on every shot.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open FullRows LeafPlacement BoundaryCosts.Physical MovingGates
open scoped Grid Alphabet Classical Topology

local instance scalarBudgetSky : InterpolationSystem := recovery.sky

namespace LeafGates

variable [Digit] {ι : Type} {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X]
    {d : Pile} (K : ArithmeticPlans ι) (i : ι)
    {J L : Type} [Field L] (χ : L →+* qbar) (g : Tags K i P (Puiseux J L))

/-- Coefficient extension commutes with the exact register permutations. -/
theorem upU_collect (x : SeedLeaf P X d) :
    upU χ (collect K i g x) = collect K i (fun j => upU χ (g j)) x := by
  induction x with
  | known => rw [collect, collect, map_one]
  | shot => rw [collect, collect, upU_glReindex]
  | tensor _ _ hx hy => rw [collect, collect, upU_glReindex, upU_glTens, hx, hy]
  | perm _ _ hx => rw [collect, collect, upU_glReindex, hx]

end LeafGates

namespace SeedEstimates

open LeafGates

variable {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)

namespace CuspBudget

variable (p : Pool) (o : Extras) (l M D : ℕ)

/-- Retain only the slope of the private variable. -/
def ink : Ink Bool where
  s := p.w.s
  h v := CompositeHeights.fuse 0 (p.w.z v)
  h_nonneg v j := by cases j; exact p.w.z.nonneg v; exact le_rfl
  hs v j := by cases j; exact p.w.zs v; exact p.w.s.nonneg v
  lamp := p.w.lamp

/-- A single envelope is chosen before the page and tone. -/
def wage : CompositeHeights.Wage F :=
  let h := (p.fare o l).2.envelope
  mint (ink p) φ h.choose h.choose_spec.1 h.choose_spec.2.1

theorem wage_total :
    (wage φ p o l).total ≤ Arith.Emb.mean qbar p.w.s.val :=
  minted_total (w := ink p) (φ := φ)
    (nn := (p.fare o l).2.envelope.choose_spec.1)
    (sm := (p.fare o l).2.envelope.choose_spec.2.1)

def wire : GrowthBudget F (CompositeHeights.mesh p.e) :=
  paidZero (wage φ p o l) (CompositeHeights.mesh p.e) false
    (M * D + (p.fare o l).1) (fun _ => {true})

theorem wire_pit (S : Bool → ℝ) :
    (wire φ p o l M D).pit S = S false * ((M * D + (p.fare o l).1 : ℕ) : ℝ) :=
  depth_pin _ _ _ _

theorem wire_zero (v : Option Nat.Primes) (σ : F →+* Arith.completedAt v) :
    (wire φ p o l M D).h v σ true = 0 := by
  simp [wire, paidZero, zeroOn]

/-- At each retained depth, the fee of the calibrated mesh absorbs
the fixed pole part and the part linear in the tone. -/
theorem wire_pit_eventually {k η : ℝ} {S : Bool → ℝ} (fit : ModeEstimates.Fit k η S M)
    (n : ℕ) :
    ∀ᶠ i in atTop, VolumeComparison.tick i *
      (wire φ p o l M (TensorBand.tone k η n i)).pit S ≤ Pool.fee M * η * signal k n := by
  have hk := fit.k_pos
  have he := fit.pos
  have hn := signal_pos fit.k_gt n
  have ht := VolumeComparison.tick_tendsto.mul_const (S false * (p.fare o l).1)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (mul_pos he hn)),
    ModeEstimates.tones_step fit.k_gt he n] with i hi hd
  let D := TensorBand.tone k η n i
  have hu : VolumeComparison.tick i * (D : ℝ) ≤ 2 * η * (signal k n / k) := hd.2.le
  have hz := VolumeComparison.tick_pos i
  rw [wire_pit]
  calc
    _ = VolumeComparison.tick i * (S false * (p.fare o l).1) +
        VolumeComparison.tick i * D * (S false * M) := by
      dsimp [D]
      push_cast
      ring
    _ ≤ η * signal k n + 2 * η * (signal k n / k) * (M * k * M) :=
      add_le_add hi ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right fit.high (Nat.cast_nonneg _)) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hu (by positivity)))
    _ = (2 * M * M + 1) * η * signal k n := by field_simp; ring
    _ ≤ _ := by gcongr; simp [Pool.fee]

/-- At the arithmetic index three steps above the request, convert the
calibrated mesh charge to the same units as the moving gate. -/
theorem wire_signal {k η : ℝ} {S : Bool → ℝ} (fit : ModeEstimates.Fit k η S M)
    (charge : MarkedMesh.charge M η ≤ 1) {n j : ℕ} (hn : n = j + 3) :
    ∀ᶠ i in atTop, VolumeComparison.tick i *
      (wire φ p o l M (TensorBand.tone k η n i)).pit S ≤ 2 * signal k j := by
  filter_upwards [wire_pit_eventually φ p o l M fit n] with i hi
  refine hi.trans ?_
  rw [← MarkedMesh.charge_eq, ← PassiveWindows.JointCast.native_scale, ← hn]
  exact mul_le_of_le_one_left (uMac_pos fit.k_gt n).le charge

variable {p o l M D} {Y : Type} [Fintype Y] [DecidableEq Y]

private theorem private_tag (A : Matrix Y Y (Puiseux Unit qbar))
    (h : p.MeshSubfield o l D (A.map (Puiseux.rename cuspSlot))) :
    Tag (ink p) (CompositeHeights.mesh p.e) false
      (p.fare o l + (ink p).tick (p.rate l * D)) (A.map (Puiseux.rename cuspSlot)) := by
  intro v
  have hpin (k : ℕ) :
      pin (CompositeHeights.mesh p.e) false k = CompositeHeights.pin p.e k := by
    funext b
    cases b <;> simp [pin, CompositeHeights.mesh]
  rw [hpin]
  refine (h.tag v).discount fun a ha => ⟨(h.tag v).pole a ha, ?_⟩
  have h₀ : a true = 0 := by
    have hpad : a ∈ Set.range (Puiseux.pad cuspSlot) :=
      Classical.byContradiction fun he => ha (coeffM_rename_off _ _ he)
    obtain ⟨b, rfl⟩ := hpad
    exact pad_off cuspSlot b (fun ⟨_, he⟩ => Bool.false_ne_true he)
  rw [CompositeHeights.depth_mesh, CompositeHeights.depth_mesh]
  simp [h₀, ink, CompositeHeights.Ink.h, Ink.tick, CompositeHeights.Ink.tick]

private theorem private_full (cover : ↑o.2.1 ⊆ Set.range φ) (rate : p.cutback l ≤ M)
    (A : Matrix Y Y (Puiseux Unit qbar))
    (h : p.MeshSubfield o l D (A.map (Puiseux.rename cuspSlot))) :
    (wire φ p o l M D).Full (downM φ (A.map (Puiseux.rename cuspSlot))) := by
  refine minted_zero (nn := (p.fare o l).2.envelope.choose_spec.1)
    (sm := (p.fare o l).2.envelope.choose_spec.2.1) (fun _ => {true}) (private_tag A h)
    (h.fixed φ cover)
    (p.fare o l).2.envelope.choose_spec.2.2 ?_ ?_ ?_
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right D rate
  · simp [ink]
  · simp

/-- The common field only has to cover the supplied mesh coefficients. -/
theorem stored (cover : ↑o.2.1 ⊆ Set.range φ) (rate : p.cutback l ≤ M)
    {g : Air Bool qbar Y} (h : p.ShearRoutes o l D g)
    (hc : g ∈ Set.range (renameGate cuspSlot)) : Stored φ (wire φ p o l M D) g := by
  obtain ⟨u, rfl⟩ := hc
  have on := Pool.MeshSubfield.fixed h.splice.1 φ cover
  have back := Pool.MeshSubfield.fixed h.splice.2 φ cover
  obtain ⟨-, hv, hi⟩ := downU_spec φ _ on back
  refine ⟨on, back, ?_, ?_⟩
  · rw [hv, renameGate_val]
    exact private_full φ cover rate _ h.splice.1
  · rw [hi, renameGate_inv_val]
    exact private_full φ cover rate _ (by rw [← renameGate_inv_val]; exact h.splice.2)

end CuspBudget

namespace ArchSlice.Paired

variable [OriginalSpaceLaws] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {H : ℝ} {M : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M)

variable (n i : ℕ)

local notation "wire₀" => CuspBudget.wire φ v.scalar.P v.scalar.o v.scalar.d
  v.fixed.M (TensorBand.tone k v.η' n i)

/-- One budget for all collected scalar leaves in the common number field. -/
def scalarBudget := (wire₀).dilate (factors v.scalar.prep.pile)

theorem scalar_depth_pos (j : Bool) : 0 < v.scalar.ℓ.S j :=
  (v.scalar.P.w.s.nonneg _).trans_lt (v.fixed.field.air j)

theorem scalar_stored_wire (cover : ↑v.scalar.o.2.1 ⊆ Set.range φ)
    (j : v.scalar.B × Fin v.scalar.N) :
    Stored φ (wire₀) (upU v.scalar.φ (v.scalar.gates n j i)) := by
  refine CuspBudget.stored φ cover v.fixed.field.rate
    ((v.scalar.mesh j).strike _ v.fixed.field.cover k v.η' n i) ?_
  obtain ⟨u, hu⟩ : v.scalar.gates n j i ∈ Set.range (renameGate cuspSlot) := by
    unfold Program.gates
    rw [v.cusp]
    exact tate_slot v.paths v.fixed.field.cover _ _ _ _ _
  exact ⟨upU v.scalar.φ u, (renameGate_upU ..).trans (congrArg (upU v.scalar.φ) hu)⟩

/-- The scalar storage hypothesis of `pairedUnits_paid`, in the slot
order of `fullUnit_common`. -/
theorem scalar_stored (cover : ↑v.scalar.o.2.1 ⊆ Set.range φ)
    {m : Menu} (hm : v.scalar.prep.meal.menu = m) :
    ∀ l, Stored φ (v.scalarBudget φ n i)
      (upU v.scalar.φ (collect (counter k (melodies k v.η') n) i
        (fun j => v.scalar.gates n j i)
        (atSlot v.scalar.prep.meal (LeafTemplates.same v.scalar.prep.meal hm) l))) := by
  intro l
  rw [upU_collect]
  refine (collect_stored (fun _ => wire₀) _ _ _ _ (v.scalar_stored_wire φ n i cover)).up ?_
  exact collectBudget_le _ _ (fun _ => le_rfl)

theorem scalar_zero (p : Option Nat.Primes) (σ : F →+* Arith.completedAt p) :
    (v.scalarBudget φ n i).h p σ true = 0 := by
  rw [scalarBudget, GrowthBudget.dilate_h, CuspBudget.wire_zero]

theorem scalar_orders :
    v.scalar.ℓ.e = CompositeHeights.mesh v.scalar.P.e := by
  rw [v.scalar.ℓ.e_eq_mesh, v.fixed.field.degree]

/-- Scalar contribution to the five-fold pole charge in the physical bank. -/
theorem scalar_pit {r : ℕ} (hn : n = r + 3) :
    ∀ᶠ i in a.c.pod.b.U, VolumeComparison.tick i *
      (5 * (v.scalarBudget φ n i).pit v.scalar.ℓ.S) ≤
      signal k r * (10 * DiagramBounds.size v.scalar.prep.pile) := by
  have hc : MarkedMesh.charge v.fixed.M v.η' ≤ 1 :=
    (v.fixed.cost.trans (min_le_left ..)).trans v.fixed.unit
  filter_upwards [a.c.free (CuspBudget.wire_signal φ v.scalar.P v.scalar.o
    v.scalar.d v.fixed.M v.fixed.field.fit hc hn)] with i hi
  rw [scalarBudget, GrowthBudget.pit_dilate, mul_left_comm, mul_left_comm (VolumeComparison.tick i)]
  have h := mul_le_mul_of_nonneg_left hi
    (Nat.cast_nonneg (factors v.scalar.prep.pile))
  rw [factors_cast] at h ⊢
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 5)).trans_eq ?_
  ring

end ArchSlice.Paired

end SeedEstimates

end
end SectionConjecture.LogBound
