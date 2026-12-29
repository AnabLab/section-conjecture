import SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Type*} [TopologicalSpace X] {V : Panel 2 H n} {x : X} {w : X → ℂ}
    (S : MarkedStrip V x w) {ι : Type*} {l : Filter ι} [NeBot l] {y : ι → X} {z : ι → ℂ}

/-- A fixed correction on both sheets intertwines the turn in the chosen
markings with the one on the strip. Removing the resulting logarithm leaves
the regular limit in the chosen marking, with no bound on the winding. -/
theorem corrected_limit (hy : Tendsto y l (𝓝 x))
    (hq : ∀ᶠ i in l, Puiseux.q (z i) = w (y i))
    (m u : ι → H.Mark) (B D : GL n ℚ)
    (hd : ∀ᶠ i in l, ∃ e, V.shift (m i) (u i) e = D)
    (hb : ∀ᶠ i in l, ∃ e, V.shift (m i) (S.mark (y i) (z i)) e = B)
    (hu : ∀ᶠ i in l, ∃ e, V.shift (u i) (S.mark (y i) (z i + 1)) e = B) :
    (1 + S.N) * B.val = B.val * D.val ∧
    (D.val - 1) * (D.val - 1) = 0 ∧
    Tendsto (fun i => (1 - z i • (D.val - 1).map (algebraMap ℚ ℂ)) * (V.P (m i)).val)
      l (𝓝 (B.inv.map (algebraMap ℚ ℂ) * S.U x)) := by
  have ht : (1 + S.N) * B.val = B.val * D.val := by
    obtain ⟨i, ⟨e, he⟩, ⟨d, hd'⟩, ⟨b, hb'⟩⟩ :=
      ((S.corrected_turn hy hq m B hb).and (hd.and hu)).exists
    rw [← he, V.shift_trans _ _ _ d b, hb', hd', Units.val_mul]
  have hn : S.N * B.val = B.val * (D.val - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← ht, Matrix.add_mul, Matrix.one_mul, add_sub_cancel_left]
  refine ⟨ht, B.mul_right_inj.mp ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← hn, Matrix.mul_assoc, ← hn, ← Matrix.mul_assoc,
      S.square, Matrix.zero_mul, Matrix.mul_zero]
  let C := GeneralLinearGroup.map (algebraMap ℚ ℂ) B
  let N := S.N.map (algebraMap ℚ ℂ)
  let M := (D.val - 1).map (algebraMap ℚ ℂ)
  have hc : N * C.val = C.val * M := by
    change N * B.val.map (algebraMap ℚ ℂ) = B.val.map (algebraMap ℚ ℂ) * M
    unfold N M
    rw [← Matrix.map_mul, hn, Matrix.map_mul]
  have hlim : Tendsto (fun i => C.inv * S.U (y i)) l (𝓝 (C.inv * S.U x)) :=
    ((continuous_const (y := C.inv)).matrix_mul continuous_id).continuousAt.tendsto.comp
      (S.limits hy).1
  refine hlim.congr' ?_
  filter_upwards [S.corrected hy hq m B hb] with i hi
  have comm : C.val * (1 - z i • M) = (1 - z i • N) * C.val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, hc]
  have cancel : (1 - z i • N) * (1 + z i • N) = 1 := by
    have hn' : N * N = 0 := S.square_map
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, hn', smul_zero, add_zero, add_sub_cancel_right]
  apply C.mul_right_inj.mp
  change C.val * (C.inv * S.U (y i)) = C.val * ((1 - z i • M) * (V.P (m i)).val)
  rw [← Matrix.mul_assoc, C.val_inv, Matrix.one_mul, ← Matrix.mul_assoc, comm,
    Matrix.mul_assoc, hi.1, ← Matrix.mul_assoc, cancel, Matrix.one_mul]

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
