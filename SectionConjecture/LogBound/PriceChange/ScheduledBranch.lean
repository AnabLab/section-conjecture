import SectionConjecture.LogBound.SeedEstimates.CommonField
import SectionConjecture.LogBound.PriceChange.IssuedRoles
import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Calibration

/-!
# Reading the moving branch before the two marked walks

The common substitution and the corrected one use the same two entries
of the depth schedule. Recover the linear coefficient from the depth
at the cusp. Neither a calibrated moving page nor a nonempty family of
wires is needed to do this.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange.RoleSlots

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.FourierGates Filter

variable (q : Orders) (D : Depths) (k s : ℝ) {ζ : ℂ} (root : IsPrimitiveRoot ζ q.em)

/-- Use the prescribed primitive root and the two original moving depths. -/
def movingBranch : PrescribedBranch ℂ where
  d := q.em
  ζ := ζ
  prim := root
  S b := if b then k ^ s else D.Sm.val

/-- A field carrying the marked root gives this very rotation, even if
a later display is written over another coefficient field. -/
theorem moving_rotation {p : Transport.Adapter.Pool} {o : Transport.Adapter.Extras}
    {K : Type} [Field K] {φ : K →+* qbar}
    (a : SeedEstimates.BranchData p o φ) (σ : qbar →+* ℂ) (ord : p.e = q.em)
    (S : Bool → ℝ) :
    let h := (SeedEstimates.markedRoot_primitive q.em).map_of_injective σ.injective
    (movingBranch q D k s h).omega (RingHom.id ℂ) = (a.branch S).omega (σ.comp φ) := by
  apply Subtype.ext
  change σ (SeedEstimates.markedRoot q.em) = σ (φ a.ζ)
  rw [a.image, ord]

/-- The correction adds axes but leaves both moving coordinates intact. -/
theorem moving_coordinates {Δ : Type} (b : Bool) :
    let ℓ := movingBranch q D k s root
    let y := moving (Δ := Δ) b
    q.common y = ℓ.e b ∧ q.arc (shared y) = ℓ.e b ∧
      D.common k s y = ℓ.S b ∧ D.arc k s (shared y) = ℓ.S b := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The coefficient is determined by the depth of the issued branch.
Thus the bound for the schedule is also the bound for each lift. -/
theorem moving_pitch {a M : ℝ} (hk : 0 < k) (cusp : ∃ b ∈ Set.Icc a M, D.Sm.val = b * k) :
    let ℓ := movingBranch q D k s root
    ℓ.S = Transport.GridEstimates.pitch k (D.Sm.val / k) s ∧
      a ≤ D.Sm.val / k ∧ D.Sm.val / k ≤ M := by
  obtain ⟨b, hb, h⟩ := cusp
  have e : D.Sm.val / k = b := (div_eq_iff hk.ne').mpr h
  rw [e]
  refine ⟨?_, hb⟩
  funext i
  cases i
  · exact h
  · rfl

/-- In the form needed at the retained grid. Both the depth and
the root may depend on the lift, the depth bounds do not. -/
theorem scheduled_pitch {Λ : ℕ → Type} (F : Filter ℕ) (good : ∀ i, Set (Λ i))
    (u : ℕ → ℕ) (σ : ℕ → ℝ) (c : ℕ) (M C' : ℝ)
    (order : ∀ i, Λ i → Orders) (depth : ∀ i, Λ i → Depths)
    {z : ∀ i, Λ i → ℂ} (hz : ∀ i l, IsPrimitiveRoot (z i l) (order i l).em)
    (hc : ((c + 3 : ℕ) : ℝ) ≤ C') (hu : ∀ᶠ i in F, 0 < u i)
    (cusp : ∀ᶠ i in F, ∀ l ∈ good i, ∃ b ∈ Set.Icc (2 * ((c + 3 : ℕ) : ℝ)) M,
      (depth i l).Sm.val = b * u i) :
    let ℓ := fun i l => movingBranch (order i l) (depth i l) (u i) (σ i) (hz i l)
    let C := fun i l => (depth i l).Sm.val / u i
    ∀ᶠ i in F, ∀ l ∈ good i,
      (ℓ i l).S = Transport.GridEstimates.pitch (u i) (C i l) (σ i) ∧
      2 * ((c + 3 : ℕ) : ℝ) ≤ C i l ∧ C i l ≤ M ∧ ((c + 3 : ℕ) : ℝ) ≤ C' := by
  intro ℓ C
  filter_upwards [hu, cusp] with i hi h
  intro l hl
  obtain ⟨eq, lo, up⟩ := moving_pitch (order i l) (depth i l) (u i) (σ i) (hz i l)
    (Nat.cast_pos.mpr hi) (h l hl)
  exact ⟨eq, lo, up, hc⟩

end SectionConjecture.LogBound.PriceChange.RoleSlots
