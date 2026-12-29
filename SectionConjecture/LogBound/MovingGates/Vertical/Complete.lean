import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.GridTests

/-!
# One signal for the sampled loops and all vertical slices

Trcal 289–312, [M] 8121–8227 and Proof-SeedSquare §4. The arithmetic
evaluation only reads the entries at the prescribed page lengths and
mode counts. Complete the signal everywhere else by the same doubled
ideal permutation at all angles. The additional entries have constant
orbits with zero approximation error.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison Rect DiagramBounds
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Exterior Matrix Real Filter
open scoped Topology Alphabet Matrix.Norms.L2Operator Classical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

section

variable {M E S : Type} [Fintype M] [Fintype E] [Fintype S]
  [DecidableEq M] [DecidableEq E] [DecidableEq S]
  (B : BlaschkeData) {m : ℕ}

private def constantOrbit (hm : 0 < m) (C : GL (Ax M E S) ℂ) : Orbit B M E S where
  power := m
  gate _ u := u = C.val
  unit _ _ _ h := h.symm ▸ C.isUnit
  deck := by
    rintro z hz _ _ rfl rfl
    refine ⟨1, ?_⟩
    have h : Rect.turn (E := E) (S := S) (1 : Equiv.Perm M) = 1 := rfl
    rw [h, map_one, Units.val_one, one_mul, mul_one]
  sheet _ _ := ⟨fun _ => C.val, Set.univ, Filter.univ_mem,
    differentiableOn_const _, fun _ _ => rfl⟩
  thin := by
    intro f hf a ha
    have hs : B.field ⊆ {a}ᶜ := fun _ hz h' => hz.2 (Set.mem_singleton_iff.mp h' ▸ ha)
    have hc := Transit.Clean.const (a := a) hm C.val
    refine Tendsto.congr' ?_ (Tendsto.mono_left hc (nhdsWithin_mono _ hs))
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hf z hz]

/-- A constant invertible gate satisfies the two orbit conditions at
every positive clearing order, with the same centre and rim values. -/
theorem sky_constant (hm : 0 < m) (C : GL (Ax M E S) ℂ) :
    Sky B M E S m C.val (fun _ => C.val) := by
  have he : C.val⁻¹ = C⁻¹.val := Matrix.inv_eq_right_inv (Units.mul_inv _)
  exact ⟨constantOrbit B hm C, constantOrbit B hm C⁻¹, rfl, rfl, rfl, he,
    fun _ => rfl, fun _ => he⟩

end

variable {L : TensorBand} (k η : ℝ) (ideal : Bool → Equiv.Perm (L.X × L.X))
  (w : L.Signal)

/-- The entries actually evaluated by the two loop estimates. -/
def selected (l : ℕ → ℕ) (i d : ℕ) : Prop :=
  ∃ n, l = TensorBand.span n ∧ d = TensorBand.tone k η n i

/-- Fill unused entries by the ideal gate before choosing either angle. -/
def complete : L.Signal := fun θ l i d =>
  if selected k η l i d then w θ l i d else (pm ℂ (pageSector l (Fin d) ideal i)).val

/-- This equality holds even for an angle depending on the cloud index. -/
theorem complete_at (θ : Torus) (n i : ℕ) :
    complete k η ideal w θ (TensorBand.span n) i (TensorBand.tone k η n i) =
      w θ (TensorBand.span n) i (TensorBand.tone k η n i) :=
  ite_eq_left ⟨n, rfl, rfl⟩

/-- Extend the vertical estimates just on the sampled entries to a full
slice. The pole allowance, main permutation and accuracy constants do
not increase. -/
def completeFrame {B : BlaschkeData} {x : Circle} {D P W : ℕ}
    (cp : ∀ l i d, GL (L.box l i d) ℂ) (pick : Equiv.Perm L.X)
    (ready : ∀ r, AnnularComparison.Ready L.R (L.rack.tabulate pick)
      L.rack.flat.toEquiv (ideal r) P) (hW : 0 < W)
    (hsky : ∀ n i,
      let l := TensorBand.span n
      let d := TensorBand.tone k η n i
      Sky B (L.row l i) (L.row l i) (Bool × Fin d) (D * d + W)
        (cp l i d).val (fun θ => w (pair x θ) l i d))
    (hsharp : ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, ∀ n i,
      let l := TensorBand.span n
      let d := TensorBand.tone k η n i
      ‖(cp l i d).val - (pm ℂ (pageSector l (Fin d) ideal i)).val‖ ≤ exp (A - d / c)) :
    TensorBand.SliceFrame (complete k η ideal w) B x D P where
  cp l i d := if selected k η l i d then cp l i d else pm ℂ (pageSector l (Fin d) ideal i)
  pick := pick
  ideal := ideal
  ready := ready
  W := W
  sky l i d := by
    by_cases h : selected k η l i d
    · simp only [complete, ite_eq_left h]
      obtain ⟨n, rfl, rfl⟩ := h
      exact hsky n i
    · simp only [complete, ite_eq_right h]
      exact sky_constant B (by omega) _
  sharp := by
    obtain ⟨c, hc, A, ha⟩ := hsharp
    refine ⟨c, hc, A, fun l i d => ?_⟩
    by_cases h : selected k η l i d
    · rw [ite_eq_left h]
      obtain ⟨n, rfl, rfl⟩ := h
      exact ha n i
    · rw [ite_eq_right h, sub_self, norm_zero]
      exact (exp_pos _).le

end
end SectionConjecture.LogBound.MovingGates.Vertical

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison Rect DiagramBounds
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Exterior Matrix Real Filter
open scoped Topology Alphabet Matrix.Norms.L2Operator Classical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

variable {L : TensorBand} (k η : ℝ) (w : L.Signal)

/-- It suffices to construct the two orbits and the accurate centre
matrix at each sampled entry. The determinant and entry bound supply
readiness in both sectors for one fixed integral shear. -/
theorem slice_of_selected (A : Matrix L.n L.n ℤ) (r : ℕ) (hdet : A.det ≠ 0)
    (hsize : ∀ i j, (A i j).natAbs ≤ r)
    {B : BlaschkeData} {x : Circle} {D W : ℕ} (hW : 0 < W)
    {c H : ℝ} (hc : 0 < c)
    (h : ∀ n i,
      let l := TensorBand.span n
      let d := TensorBand.tone k η n i
      ∃ u : GL (L.box l i d) ℂ,
        Sky B (L.row l i) (L.row l i) (Bool × Fin d) (D * d + W)
          u.val (fun θ => w (pair x θ) l i d) ∧
        ‖u.val - (pm ℂ (pageSector l (Fin d) (PeriodCalibration.pocket L A) i)).val‖ ≤
          exp (H - d / c)) :
    Nonempty (TensorBand.SliceFrame (complete k η (PeriodCalibration.pocket L A) w)
      B x D (Transit.glass L r)) := by
  have he (l : ℕ → ℕ) (i d : ℕ) : ∃ u : GL (L.box l i d) ℂ,
      selected k η l i d →
      Sky B (L.row l i) (L.row l i) (Bool × Fin d) (D * d + W)
        u.val (fun θ => w (pair x θ) l i d) ∧
      ‖u.val - (pm ℂ (pageSector l (Fin d) (PeriodCalibration.pocket L A) i)).val‖ ≤
        exp (H - d / c) := by
    by_cases hs : selected k η l i d
    · obtain ⟨n, rfl, rfl⟩ := hs
      obtain ⟨u, hu⟩ := h n i
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun hs' => (hs hs').elim⟩
  choose cp hp using he
  refine ⟨completeFrame k η (PeriodCalibration.pocket L A) w cp 1 ?_ hW
    (fun n i => (hp _ i _ ⟨n, rfl, rfl⟩).1)
    ⟨c, hc, H, fun n i => (hp _ i _ ⟨n, rfl, rfl⟩).2⟩⟩
  intro rev
  unfold Transit.glass
  simpa using PeriodCalibration.ready L A r hdet hsize 1 rev

end
end SectionConjecture.LogBound.MovingGates.Vertical
