import SectionConjecture.LogBound.Extension.Division
import SectionConjecture.LogBound.Extension.Regular

/-!
# The graph of the logarithm on an extension and its division formula

The coordinates consist of the base logarithm in the given origin chart
and one entry for each vector coordinate. We prove (12.1) and (12.5)
on this graph without requiring properness of the total group, or
completeness of the algebraic closure of ℚₚ.
-/

open Filter Topology SAV

namespace SectionConjecture.LogBound.Vertical.Family.Normalized

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {V : Family G n}
  {O : OriginChart G} {L : Type} [NormedField L] [Algebra k L]
  (s : V.Normalized O)

/-- Coordinates of the logarithm on a vector extension as in §10. -/
structure Logged (Y : V.B L) (z : O.R → L) (u : Fin n → L) : Prop where
  base : O.HasLog (V.π L Y) z
  vertical : ∀ i, HasLimit (fun P => s.values P i) Y (u i)

variable {s} {Y W : V.B L} {z z' : O.R → L} {u u' : Fin n → L}

theorem Logged.unique (h : s.Logged Y z u) (h' : s.Logged Y z' u') : z = z' ∧ u = u' :=
  ⟨h.base.unique h'.base, funext fun i => tendsto_nhds_unique (h.vertical i) (h'.vertical i)⟩

theorem Logged.add (h : s.Logged Y z u) (h' : s.Logged W z' u') :
    s.Logged (Y + W) (z + z') (u + u') := by
  obtain ⟨q⟩ := law s L
  refine ⟨by rw [map_add]; exact h.base.add_point h'.base, ?_⟩
  intro i
  exact (q.regular i).some.add h.base h'.base (h.vertical i) (h'.vertical i)

variable [CharZero L]

theorem Logged.mul (h : s.Logged Y z u) (m : ℕ) :
    s.Logged (m • Y) (m • z) (m • u) := by
  obtain ⟨q⟩ := law s L
  refine ⟨by rw [map_nsmul]; exact h.base.nsmul m, ?_⟩
  intro i
  rw [Pi.smul_apply]
  exact (q.regular i).some.nsmul h.base (h.vertical i) m

/-- The logarithm is the identity on the vertical kernel. -/
theorem kernel (s : V.Normalized O) (v : Fin n → L) :
    s.Logged (V.ι L v) 0 v := by
  obtain ⟨q⟩ := law s L
  refine ⟨by rw [V.project_vector]; exact O.hasLog_zero, ?_⟩
  intro i
  have he := (q.regular i).some.kernel (V.project_vector v)
  simpa only [s.on_kernel] using he

/-- Equation (12.1) (`eq:change`) before restricting to the chosen
section. The term W−[m]Y is in the vector kernel. -/
theorem Logged.change (h : s.Logged Y z u) (m : ℕ) (hw : V.π L W = m • V.π L Y) :
    s.Logged W (m • z) (m • u + s.values (W - m • Y)) := by
  obtain ⟨q⟩ := law s L
  refine ⟨by rw [hw]; exact h.base.nsmul m, ?_⟩
  intro i
  rw [Pi.add_apply, Pi.smul_apply]
  exact (q.regular i).some.change h.base (h.vertical i) m hw

variable {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {X Y₀ : V.B (PadicAlgCl p)} {z₀ : O.R → PadicAlgCl p} {u₀ : Fin n → PadicAlgCl p}

/-- An abelian logarithm at the projected point suffices. -/
theorem exists_vertical (s : V.Normalized O) (hy : O.HasLog (V.π _ X) z₀) :
    ∃ u, s.Logged X z₀ u := by
  obtain ⟨q⟩ := law s (PadicAlgCl p)
  obtain ⟨v, hv, _⟩ := lift (fun i P => s.values P i) (fun i => (q.regular i).some) hy
  exact ⟨v, hy, hv⟩

private theorem divide_nat {D : ℕ} (hd : 0 < D) {ι : Type} {a b : ι → PadicAlgCl p}
    (h : D • a = b) : a = fun i => b i / D := by
  funext i
  rw [← h, Pi.smul_apply, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

/-- Equation (12.5) (`eq:relift`) at the actual local point. Its sign
is forced by applying (12.1) to D·X as a lift of the projection of Y₀.
The proof works for arbitrary positive D. -/
theorem Logged.relift (h : s.Logged Y₀ z₀ u₀) {D : ℕ} (hd : 0 < D)
    (hx : D • V.π _ X = V.π _ Y₀) : s.Logged X
      (fun a => z₀ a / D) (fun i => (u₀ i + s.values (D • X - Y₀) i) / D) := by
  have hr : Returns O (D • V.π _ X) := by rw [hx]; exact returns_of_log h.base
  obtain ⟨z, hz⟩ := abelian (returns_division hd hr)
  obtain ⟨u, hu⟩ := s.exists_vertical (X := X) hz
  have hl := h.change 1 (W := D • X) (by rw [map_nsmul, hx, one_smul])
  simp only [one_smul] at hl
  obtain ⟨hz', hu'⟩ := (hu.mul D).unique hl
  rwa [divide_nat hd hz', divide_nat hd hu'] at hu

end
end SectionConjecture.LogBound.Vertical.Family.Normalized
