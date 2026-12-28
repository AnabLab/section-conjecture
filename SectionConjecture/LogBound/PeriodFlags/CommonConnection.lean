import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# The connection of the common boundary panel (step 7d of #2721)

Trperiod 1035–1155. Each coordinate Kummer panel maps to the common
boundary panel `B` in the frame `torusColumn j`, a constant matrix. Since
`Panel.Map.commutes` then reads `B.matrix * C = C * (Kummer matrix)`, the
Kummer connection `form y` determines every column of `B.matrix`. This is
the torus input `boundaryConnection` of `JetConnection`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence MatrixApprox
open Matrix Function
open scoped Kronecker
open PeriodBounds MarkedSystems FormalFlags
open KummerPanel

variable {H : Hall} {h : ℕ}

variable {K : Type} [Field K] [CharZero K]

/-- A panel with connection `form y`, read through `φ` and `δ`: only the
lower left entry `δ (φ y) / φ y` survives. -/
theorem matrix_eq_of_fits_form {X : Panel 2 H (Fin 2)} {y : H.Aˣ}
    (fits : X.Fits (KummerPanel.form y))
    (φ : H.A →+* K) (δ : Derivation ℚ K K) :
    X.matrix φ δ = !![0, 0; δ (φ y) / φ y, 0] := by
  rw [Panel.matrix, fits.conn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [KummerPanel.form, impulse_D, map_units_inv, div_eq_inv_mul]

/-- A map in the frame `torusColumn j` from a sound panel with connection
`form y` fixes two columns of the matrix of `B`: the loop column `inr j`
is `δ (φ y) / φ y` in the boundary row, and the path column vanishes. -/
theorem matrix_columns_of_map {B : Panel 2 H (Unit ⊕ Fin h)} (sound : B.Sound) {y : H.Aˣ}
    {X : Panel 2 H (Fin 2)} (hX : X.Sound) (fits : X.Fits (KummerPanel.form y)) {j : Fin h}
    (f : X.Map B) (hf : f.dR = (torusColumn j).map (algebraMap ℚ H.A))
    (φ : H.A →+* K) (δ : Derivation ℚ K K) (i : Unit ⊕ Fin h) :
    B.matrix φ δ i (.inr j) = (if i = .inl () then δ (φ y) / φ y else 0) ∧
      B.matrix φ δ i (.inl ()) = 0 := by
  have e := f.commutes hX sound φ δ
  rw [matrix_eq_of_fits_form fits, hf] at e
  have hc : (((torusColumn j).map (algebraMap ℚ H.A)).map φ).map δ = 0 := by
    ext a b
    simp only [Matrix.map_apply, Matrix.zero_apply, torusColumn, Matrix.of_apply]
    split_ifs <;> simp
  rw [hc, add_zero] at e
  have e0 := congrFun (congrFun e i) 0
  have e1 := congrFun (congrFun e i) 1
  simp [Matrix.mul_apply, torusColumn, Fin.sum_univ_two] at e0 e1
  exact ⟨e0, e1⟩

/-- The matrix of `B` from maps of panels with connections `form (y j)`,
one in each frame `torusColumn j`. With `0 < h` some map fixes the path
column. -/
theorem matrix_eq_of_maps {B : Panel 2 H (Unit ⊕ Fin h)} (sound : B.Sound) {y : Fin h → H.Aˣ}
    {X : Fin h → Panel 2 H (Fin 2)} (hX : ∀ j, (X j).Sound)
    (fits : ∀ j, (X j).Fits (KummerPanel.form (y j)))
    (arrow : ∀ j, ∃ f : (X j).Map B, f.dR = (torusColumn j).map (algebraMap ℚ H.A))
    (hh : 0 < h) (φ : H.A →+* K) (δ : Derivation ℚ K K) :
    B.matrix φ δ = boundaryConnection (fun j => δ (φ (y j)) / φ (y j)) := by
  ext i (u | k)
  · obtain ⟨f, hf⟩ := arrow ⟨0, hh⟩
    rw [(matrix_columns_of_map sound (hX _) (fits _) f hf φ δ i).2]
    rcases i with _ | _ <;> rfl
  · obtain ⟨f, hf⟩ := arrow k
    rw [(matrix_columns_of_map sound (hX k) (fits k) f hf φ δ i).1]
    rcases i with _ | _ <;> rfl

/-- The Kummer columns determine all entries of the boundary
connection. The path column is shared. -/
theorem CommonBoundary.matrix_eq {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}
    {B : Panel 2 H (Unit ⊕ Fin h)} (b : CommonBoundary hz B)
    (hh : 0 < h) (sound : B.Sound) (φ : H.A →+* K) (δ : Derivation ℚ K K) :
    B.matrix φ δ = boundaryConnection (fun j => δ (φ (y j)) / φ (y j)) :=
  matrix_eq_of_maps (X := fun j => kummerPanel (hz j)) sound (fun j => KummerPanel.sound (hz j))
    (fun j => KummerPanel.fits (hz j)) (fun j => (b.arrow j).imp fun _ hf => hf.2) hh φ δ

end SectionConjecture.LogBound.PeriodFlags
