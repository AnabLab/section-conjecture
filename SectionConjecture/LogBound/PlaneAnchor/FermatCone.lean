import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Connectedness of the punctured Fermat cone

In the homogeneous coordinates `![y, z, x]` of the plane family, connect each point to
`![0, 1, 1]`. At infinity the path keeps the last coordinate nonzero. On the affine
chart the path keeps the middle coordinate fixed until it reaches the diagonal line.
This gives the connected fibre for Prefix II of #2920, before projectivizing.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open scoped unitInterval

private def cone (d : ℕ) : Set (Fin 3 → ℂ) :=
  {v | v ≠ 0 ∧ v 2 ^ d + v 0 ^ d = v 1 ^ d}

private def triple (x y z : ℂ) : Fin 3 → ℂ := ![y, z, x]

private theorem join_triples {d : ℕ} (x y z : I → ℂ)
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z)
    (ne : ∀ t, z t ≠ 0 ∨ x t ≠ 0)
    (eq : ∀ t, x t ^ d + y t ^ d = z t ^ d) :
    JoinedIn (cone d) (triple (x 0) (y 0) (z 0)) (triple (x 1) (y 1) (z 1)) := by
  have hc : Continuous (fun t => triple (x t) (y t) (z t)) := by
    apply continuous_pi
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨hy, hz, hx, trivial⟩
  refine ⟨⟨⟨_, hc⟩, rfl, rfl⟩, fun t => ⟨?_, eq t⟩⟩
  intro h
  change triple (x t) (y t) (z t) = 0 at h
  exact (ne t).elim (fun h₁ => h₁ (congrFun h 1)) (fun h₂ => h₂ (congrFun h 2))

private noncomputable def rootTime (d : ℕ) (t : I) : ℂ := ((t : ℝ) ^ (d : ℝ)⁻¹ : ℝ)

private theorem continuous_rootTime (d : ℕ) : Continuous (rootTime d) :=
  Complex.continuous_ofReal.comp
    (continuous_subtype_val.rpow_const (fun _ => Or.inr (by positivity)))

private theorem rootTime_pow {d : ℕ} (hd : d ≠ 0) (t : I) :
    rootTime d t ^ d = (t : ℝ) := by
  rw [rootTime, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow t.property.1 hd]

private theorem rootTime_zero {d : ℕ} (hd : d ≠ 0) : rootTime d 0 = 0 := by
  simp [rootTime, Real.zero_rpow, hd]

private theorem rootTime_one (d : ℕ) : rootTime d 1 = 1 := by simp [rootTime]

-- At fixed nonzero z, join any two lines from opposite coordinate families.
private theorem join_lines {d : ℕ} (hd : d ≠ 0) {x y z : ℂ} (hz : z ≠ 0)
    (hx : x ^ d = z ^ d) (hy : y ^ d = z ^ d) :
    JoinedIn (cone d) (triple x 0 z) (triple 0 y z) := by
  have h := join_triples (d := d) (fun t => rootTime d (σ t) * x)
    (fun t => rootTime d t * y) (fun _ => z)
    (((continuous_rootTime d).comp unitInterval.continuous_symm).mul continuous_const)
    ((continuous_rootTime d).mul continuous_const) continuous_const (fun _ => Or.inl hz)
    (fun t => by
      rw [mul_pow, mul_pow, rootTime_pow hd, rootTime_pow hd, hx, hy,
        unitInterval.coe_symm_eq, Complex.ofReal_sub, Complex.ofReal_one]
      ring)
  simpa only [unitInterval.symm_zero, unitInterval.symm_one, rootTime_zero hd,
    rootTime_one, zero_mul, one_mul] using h

-- The exponential gives a path in the punctured diagonal line.
private theorem join_diagonal {d : ℕ} (hd : d ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    JoinedIn (cone d) (triple 1 0 1) (triple z 0 z) := by
  let f (t : I) := Complex.exp ((t : ℝ) * Complex.log z)
  have hc : Continuous f := by unfold f; fun_prop
  have h := join_triples (d := d) f (fun _ => 0) f hc continuous_const hc
    (fun _ => Or.inl (Complex.exp_ne_zero _)) (fun _ => by rw [zero_pow hd, add_zero])
  simpa [f, Complex.exp_log hz] using h

-- At infinity hold x fixed and move to the diagonal without hitting the vertex.
private theorem join_infinity {d : ℕ} (hd : d ≠ 0) {x y : ℂ} (hx : x ≠ 0)
    (hxy : x ^ d + y ^ d = 0) :
    JoinedIn (cone d) (triple x y 0) (triple x 0 x) := by
  have h := join_triples (d := d) (fun _ => x) (fun t => rootTime d (σ t) * y)
    (fun t => rootTime d t * x) continuous_const
    (((continuous_rootTime d).comp unitInterval.continuous_symm).mul continuous_const)
    ((continuous_rootTime d).mul continuous_const) (fun _ => Or.inr hx)
    (fun t => by
      rw [mul_pow, mul_pow, rootTime_pow hd, rootTime_pow hd,
        unitInterval.coe_symm_eq, Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination (1 - ((t : ℝ) : ℂ)) * hxy)
  simpa only [unitInterval.symm_zero, unitInterval.symm_one, rootTime_zero hd,
    rootTime_one, zero_mul, one_mul] using h

-- Shrink the smaller coordinate while keeping the sum of powers fixed.
private theorem shrink_pair {d : ℕ} (hd : d ≠ 0) {x y : ℂ} (hy : y ≠ 0)
    (hle : ‖x‖ ≤ ‖y‖) : ∃ f g : I → ℂ, Continuous f ∧ Continuous g ∧ f 0 = x ∧
      g 0 = y ∧ f 1 = 0 ∧ ∀ t, f t ^ d + g t ^ d = x ^ d + y ^ d := by
  have hpos : 0 < ((d : ℂ)⁻¹).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
  have root {h : I → ℂ} (hc : Continuous h) (hre : ∀ t, 0 ≤ (h t).re) :
      Continuous (fun t => h t ^ ((d : ℂ)⁻¹)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (hre t)) hpos).comp_of_eq
      hc.continuousAt rfl
  have ht : Continuous (fun t : I => ((t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  have hratio : ‖x / y‖ ≤ 1 := by
    rw [norm_div, div_le_one₀ (norm_pos_iff.mpr hy)]
    exact hle
  have hbase (t : I) : 0 ≤ (1 + ((t : ℝ) : ℂ) * (x / y) ^ d).re := by
    have hnorm : ‖((t : ℝ) : ℂ) * (x / y) ^ d‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) t.2.2).trans
        (pow_le_one₀ (norm_nonneg _) hratio)
    have hre := (neg_le_abs _).trans ((Complex.abs_re_le_norm (_ : ℂ)).trans hnorm)
    rw [Complex.add_re, Complex.one_re]
    linarith only [hre]
  refine ⟨fun t => rootTime d (σ t) * x,
    fun t => y * (1 + ((t : ℝ) : ℂ) * (x / y) ^ d) ^ ((d : ℂ)⁻¹),
    ((continuous_rootTime d).comp unitInterval.continuous_symm).mul continuous_const,
    continuous_const.mul (root (continuous_const.add (ht.mul continuous_const)) hbase),
    ?_, ?_, ?_, ?_⟩
  · simp [rootTime_one]
  · simp
  · simp [rootTime_zero hd]
  · intro t
    rw [mul_pow, mul_pow, rootTime_pow hd, unitInterval.coe_symm_eq, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.cpow_nat_inv_pow _ hd,
      div_pow, mul_add, mul_one, mul_left_comm (y ^ d), mul_div_cancel₀ _ (pow_ne_zero _ hy)]
    ring

/-- The homogeneous complex points of the Fermat curve, before taking the
projective quotient. The vertex is excluded. -/
theorem fermat_cone (d : ℕ) (hd : 3 ≤ d) :
    IsConnected {v : Fin 3 → ℂ | v ≠ 0 ∧ v 2 ^ d + v 0 ^ d = v 1 ^ d} := by
  have hd' : d ≠ 0 := by omega
  apply IsPathConnected.isConnected
  change IsPathConnected (cone d)
  refine ⟨triple 1 0 1, (join_diagonal (d := d) hd' one_ne_zero).source_mem, ?_⟩
  intro v hv
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, v = triple x y z := by
    refine ⟨v 2, v 0, v 1, ?_⟩
    funext i
    fin_cases i <;> rfl
  change triple x y z ≠ 0 ∧ x ^ d + y ^ d = z ^ d at hv
  obtain ⟨ne, eq⟩ := hv
  by_cases hz : z = 0
  · subst z
    rw [zero_pow hd'] at eq
    have hx : x ≠ 0 := by
      intro hx
      rw [hx, zero_pow hd', zero_add] at eq
      have hy := eq_zero_of_pow_eq_zero eq
      apply ne
      rw [hx, hy]
      funext i
      fin_cases i <;> rfl
    exact (join_diagonal hd' hx).trans (join_infinity hd' hx eq).symm
  have nonzero : ∀ a b : ℂ, ‖a‖ ≤ ‖b‖ → a ^ d + b ^ d = z ^ d → b ≠ 0 := by
    rintro a b h e rfl
    have ha : a = 0 := norm_le_zero_iff.mp (by simpa using h)
    rw [ha, zero_pow hd', zero_add] at e
    exact pow_ne_zero d hz e.symm
  rcases le_total ‖x‖ ‖y‖ with h | h
  · obtain ⟨f, g, hf, hg, hf₀, hg₀, hf₁, path⟩ := shrink_pair hd' (nonzero x y h eq) h
    have step := join_triples (d := d) f g (fun _ => z) hf hg continuous_const
      (fun _ => Or.inl hz) (fun t => (path t).trans eq)
    rw [hf₀, hg₀, hf₁] at step
    have e := (path 1).trans eq
    rw [hf₁, zero_pow hd', zero_add] at e
    exact ((join_diagonal hd' hz).trans (join_lines hd' hz rfl e)).trans step.symm
  · rw [add_comm] at eq
    obtain ⟨f, g, hf, hg, hf₀, hg₀, hf₁, path⟩ := shrink_pair hd' (nonzero y x h eq) h
    have step := join_triples (d := d) g f (fun _ => z) hg hf continuous_const
      (fun _ => Or.inl hz) (fun t => (add_comm _ _).trans ((path t).trans eq))
    rw [hf₀, hg₀, hf₁] at step
    have e := (path 1).trans eq
    rw [hf₁, zero_pow hd', zero_add] at e
    have mid := (join_lines hd' hz (x := z) (y := z) rfl rfl).trans
      (join_lines hd' hz e rfl).symm
    exact ((join_diagonal hd' hz).trans mid).trans step.symm

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
