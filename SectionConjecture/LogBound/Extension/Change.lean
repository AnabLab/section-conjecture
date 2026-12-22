import SectionConjecture.LogBound.Extension.Limit

/-!
# Changes of the lift

Additivity of the vertical limit in §10 and the change of splitting
in (12.1) (`eq:change`). The restriction to the vector kernel is
the original coordinate. A new lift after multiplication by M can be
chosen independently of the old one.
-/

open Filter Topology SAV

namespace SectionConjecture.LogBound.Vertical

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G}
  {B : Type} [AddCommGroup B] {π : B →+ G.Point L}
  {f : B → L} {Y Z : B} {y z : O.R → L} {a b : L}

/-- A limit in the vertical coordinate of a trivialization through zero. -/
def HasLimit (f : B → L) (Y : B) (a : L) : Prop := Tendsto (divided f Y) atTop (𝓝 a)

/-- The normalized mixed difference vanishes in the limit. No
completeness assumption on L is needed to prove additivity. -/
theorem Coordinate.add (w : Coordinate O π f) (hy : O.HasLog (π Y) y) (hz : O.HasLog (π Z) z)
    (ha : HasLimit f Y a) (hb : HasLimit f Z b) : HasLimit f (Y + Z) (a + b) := by
  obtain ⟨u, hu, hu'⟩ := hy
  obtain ⟨v, hv, hv'⟩ := hz
  let o := O.atZero L
  have u₀ (r) := (hu' r).1
  have v₀ (r) := (hv' r).1
  have h₀ (r) : Tendsto (fun _ : ℕ => o r) atTop (𝓝 (o r)) := tendsto_const_nhds
  have ho : O.toChart.point o = π 0 := by simp [o]
  have hd := pair_tendsto u₀ v₀ w.den
  have hd₁ := (pair_tendsto u₀ h₀ w.den).eventually (eventually_ne_nhds w.nonzero)
  have hd₂ := (pair_tendsto h₀ v₀ w.den).eventually (eventually_ne_nhds w.nonzero)
  have hm := (mixed_limit (fun r => (hu' r).2) v₀ w.num).div hd w.nonzero
  unfold HasLimit at *
  have ht := hm.add (ha.add hb)
  rw [zero_div, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hu, hv, hd₁, hd₂, hd.eventually (eventually_ne_nhds w.nonzero)]
    with n hun hvn h₁ h₂ h
  have he : O.toChart.point (u n) = π (n.factorial • Y) := by rw [map_nsmul, hun]
  have he' : O.toChart.point (v n) = π (n.factorial • Z) := by rw [map_nsmul, hvn]
  dsimp only [o] at ho h₁ h₂
  simp only [divided, Pi.div_apply]
  rw [w.defect _ _ _ _ he he' h, w.defect _ _ _ _ he ho h₁, w.defect _ _ _ _ ho he' h₂,
    w.defect _ _ _ _ ho ho w.nonzero]
  simp only [add_zero, zero_add, w.zero, sub_zero, sub_self, mul_zero]
  rw [div_right_comm, mul_div_cancel_left₀ _ h, smul_add]
  ring

/-- The defect vanishes exactly on the kernel of the projection. -/
theorem Coordinate.on_kernel (w : Coordinate O π f) (hy : π Y = 0) (hz : π Z = 0) :
    f (Y + Z) = f Y + f Z := by
  have he := w.defect Y Z _ _ ((O.point_atZero (L := L)).trans hy.symm)
    ((O.point_atZero (L := L)).trans hz.symm) w.nonzero
  have ho : O.toChart.point (O.atZero L) = π 0 := by simp
  rw [w.defect 0 0 _ _ ho ho w.nonzero, w.zero, add_zero, w.zero, sub_zero, sub_zero,
    mul_zero, eq_comm] at he
  apply sub_eq_zero.mp
  rw [← sub_sub]
  exact (mul_eq_zero.mp he).resolve_left w.nonzero

variable [CharZero L]

/-- On the kernel the factorial quotient is constant. -/
theorem Coordinate.kernel (w : Coordinate O π f) (hy : π Y = 0) : HasLimit f Y (f Y) := by
  have he (n : ℕ) : f (n • Y) = (n : L) * f Y := by
    induction n with
    | zero => simp [w.zero]
    | succ n ih =>
      rw [succ_nsmul, w.on_kernel (by rw [map_nsmul, hy, smul_zero]) hy, ih, Nat.cast_succ]
      ring
  unfold HasLimit
  refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
  rw [divided, he, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- Integer multiplication is compatible with the vertical limit. -/
theorem Coordinate.nsmul (w : Coordinate O π f) (hy : O.HasLog (π Y) y)
    (ha : HasLimit f Y a) (m : ℕ) : HasLimit f (m • Y) (m • a) := by
  induction m with
  | zero => rw [zero_smul, zero_smul, ← w.zero]; exact w.kernel (map_zero _)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact w.add (show O.HasLog (π (n • Y)) (n • y) by rw [map_nsmul]; exact hy.nsmul n)
      hy ih ha

/-- Equation (12.1) in this coordinate, for *any* lift Z of
the new projected point. -/
theorem Coordinate.change (w : Coordinate O π f) (hy : O.HasLog (π Y) y)
    (ha : HasLimit f Y a) (m : ℕ) (hz : π Z = m • π Y) :
    HasLimit f Z (m • a + f (Z - m • Y)) := by
  have hker : π (Z - m • Y) = 0 := by rw [map_sub, map_nsmul, hz, sub_self]
  have he := w.add (show O.HasLog (π (m • Y)) (m • y) by rw [map_nsmul]; exact hy.nsmul m)
    (show O.HasLog (π (Z - m • Y)) 0 by rw [hker]; exact O.hasLog_zero)
    (w.nsmul hy ha m) (w.kernel hker)
  rwa [add_sub_cancel] at he

/-- The extra vertical entries of the tuple before approximation
in §11. They are chosen once, before the multiples and new lifts
from (12.1). -/
theorem lift {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
    {π : B →+ G.Point (PadicAlgCl p)} {n : ℕ} (v : Fin n → B → PadicAlgCl p)
    (w : ∀ i, Coordinate O π (v i)) {z : O.R → PadicAlgCl p} (hy : O.HasLog (π Y) z) :
    ∃ u : Fin n → PadicAlgCl p, (∀ i, HasLimit (v i) Y (u i)) ∧
      ∀ (m : ℕ) (W : B), π W = m • π Y →
        ∀ i, HasLimit (v i) W (m • u i + v i (W - m • Y)) := by
  choose u hu using fun i => (w i).limit hy
  exact ⟨u, hu, fun m W hw i => (w i).change hy (hu i) m hw⟩

end
end SectionConjecture.LogBound.Vertical
