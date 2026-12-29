import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor

/-- A nonzero eigenspace for the sum would contain a common eigenvector.
Restrict first to that space and then to one eigenspace of the first map. -/
private theorem joint_eigen {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {k : ℕ} (X Y : Module.End ℂ V) (comm : ∀ z, X (Y z) = Y (X z))
    (b c e : ℂ) (avoid : ∀ x y : ℂ, x ^ k = b → y ^ k = b → e ≠ c * (x + y))
    (hX : ∀ x : ℂ, ∀ v : V, X v = x • v → v ≠ 0 → x ^ k = b)
    (hY : ∀ y : ℂ, ∀ v : V, Y v = y • v → v ≠ 0 → y ^ k = b)
    (v : V) (h : e • v = c • (X v + Y v)) : v = 0 := by
  have eigen (f : Module.End ℂ V) (P : Submodule ℂ V) (stable : ∀ z ∈ P, f z ∈ P)
      (nz : ∃ z ∈ P, z ≠ 0) :
      ∃ (a : ℂ) (w : V), w ∈ P ∧ f w = a • w ∧ w ≠ 0 := by
    let : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr (P.ne_bot_iff.mpr nz)
    let F : Module.End ℂ P := f.restrict stable
    obtain ⟨a, ha⟩ := F.exists_eigenvalue
    obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
    exact ⟨a, w, w.property, congrArg (fun t : P => (t : V)) hw.apply_eq_smul,
      fun eq => hw.2 (Subtype.ext eq)⟩
  by_contra hv
  let W := (c • (X + Y)).eigenspace e
  have mem (z : V) : z ∈ W ↔ e • z = c • (X z + Y z) :=
    (Module.End.mem_eigenspace_iff (f := c • (X + Y)) (μ := e) (x := z)).trans eq_comm
  have stableX : ∀ z ∈ W, X z ∈ W := by
    intro z hz
    apply (mem _).mpr
    simpa only [map_smul, map_add, comm] using congrArg X ((mem z).mp hz)
  obtain ⟨x, u, hu, hxu, nu⟩ := eigen X W stableX ⟨v, (mem v).mpr h, hv⟩
  let U := W ⊓ X.eigenspace x
  have stableY : ∀ z ∈ U, Y z ∈ U := by
    intro z hz
    refine ⟨(mem _).mpr ?_, Module.End.mem_eigenspace_iff.mpr ?_⟩
    · simpa only [map_smul, map_add, comm] using congrArg Y ((mem z).mp hz.1)
    · rw [comm, Module.End.mem_eigenspace_iff.mp hz.2, map_smul]
  obtain ⟨y, w, hw, hyw, nw⟩ := eigen Y U stableY
    ⟨u, ⟨hu, Module.End.mem_eigenspace_iff.mpr hxu⟩, nu⟩
  have hxw : X w = x • w := Module.End.mem_eigenspace_iff.mp hw.2
  apply avoid x y (hX x w hxw nw) (hY y w hyw nw)
  have rel := (mem w).mp hw.1
  rw [hxw, hyw, ← add_smul, ← mul_smul] at rel
  exact smul_left_injective ℂ nw rel

private def nextIndex {k : ℕ} (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

private noncomputable def wrap {k : ℕ} (b : ℂ) (i : Fin k) : ℂ :=
  if i.val + 1 < k then 1 else b

/-- An eigenfunction on a line is determined by its first value. The wrap
at the last index imposes the eigenvalue equation, also when b vanishes. -/
private theorem wrap_eigen {k : ℕ} (hk : 2 ≤ k) (b x : ℂ) (z : Fin k → ℂ)
    (step : ∀ i, wrap b i * z (nextIndex i) = x * z i) (nz : ∃ i, z i ≠ 0) :
    x ^ k = b := by
  let first : Fin k := ⟨0, by omega⟩
  have read (n : ℕ) (hn : n < k) : z ⟨n, hn⟩ = x ^ n * z first := by
    induction n with
    | zero => simp [first]
    | succ n ih =>
      have hn' : n < k := by omega
      have h := step ⟨n, hn'⟩
      simp only [wrap, nextIndex, ite_eq_left hn, dite_eq_left hn, one_mul] at h
      rw [h, ih hn', pow_succ', mul_assoc]
  obtain ⟨i, hne⟩ := nz
  have h0 : z first ≠ 0 := by
    intro h
    apply hne
    exact (read i.val i.isLt).trans (by rw [h, mul_zero])
  have last : k - 1 < k := by omega
  have h := step ⟨k - 1, last⟩
  have hlast : k - 1 + 1 = k := by omega
  have stop : ¬ k - 1 + 1 < k := by omega
  simp only [wrap, nextIndex, ite_eq_right stop, dite_eq_right stop] at h
  apply mul_right_cancel₀ h0
  have p : x ^ k = x * x ^ (k - 1) :=
    (congrArg (fun t : ℕ => x ^ t) hlast.symm).trans (pow_succ' x _)
  rw [p, mul_assoc, ← read _ last]
  exact h.symm

/-- The two pure-power relations and the last partial derivative have
no common nonzero functional on the degree N monomials. -/
theorem plane_recurrence {k N : ℕ} (hk : 2 ≤ k) (hN : 2 * k ≤ N)
    (b c e : ℂ) (avoid : ∀ x y : ℂ, x ^ k = b → y ^ k = b → e ≠ c * (x + y))
    (u : ℕ → ℕ → ℂ)
    (hx : ∀ i j, i + k + j ≤ N → u (i + k) j = b * u i j)
    (hy : ∀ i j, i < k → i + (j + k) ≤ N → u i (j + k) = b * u i j)
    (hz : ∀ i j, i < k → j < k →
      e * u i j = c * (u (i + 1) j + u i (j + 1))) :
    ∀ i j, i + j ≤ N → u i j = 0 := by
  let V := Fin k → Fin k → ℂ
  let A : Module.End ℂ V :=
    { toFun := fun z i j => wrap b i * z (nextIndex i) j
      map_add' := by
        intro v w
        funext i j
        exact mul_add (wrap b i) (v (nextIndex i) j) (w (nextIndex i) j)
      map_smul' := by
        intro a v
        funext i j
        exact mul_left_comm (wrap b i) a (v (nextIndex i) j) }
  let B : Module.End ℂ V :=
    { toFun := fun z i j => wrap b j * z i (nextIndex j)
      map_add' := by
        intro v w
        funext i j
        exact mul_add (wrap b j) (v i (nextIndex j)) (w i (nextIndex j))
      map_smul' := by
        intro a v
        funext i j
        exact mul_left_comm (wrap b j) a (v i (nextIndex j)) }
  have commute (z : V) : A (B z) = B (A z) := by
    funext i j
    exact mul_left_comm (wrap b i) (wrap b j) (z (nextIndex i) (nextIndex j))
  have entry (z : V) (hne : z ≠ 0) : ∃ i j, z i j ≠ 0 := by
    by_contra! h
    exact hne (funext fun i => funext fun j => h i j)
  have ha (x : ℂ) (z : V) (h : A z = x • z) (hne : z ≠ 0) : x ^ k = b := by
    obtain ⟨i, j, hij⟩ := entry z hne
    exact wrap_eigen hk b x (fun t => z t j) (fun t => congrFun (congrFun h t) j) ⟨i, hij⟩
  have hb (x : ℂ) (z : V) (h : B z = x • z) (hne : z ≠ 0) : x ^ k = b := by
    obtain ⟨i, j, hij⟩ := entry z hne
    exact wrap_eigen hk b x (z i) (fun t => congrFun (congrFun h i) t) ⟨j, hij⟩
  let v : V := fun i j => u i.val j.val
  have east (i j : Fin k) : A v i j = u (i.val + 1) j.val := by
    change wrap b i * v (nextIndex i) j = _
    by_cases h : i.val + 1 < k
    · simp [wrap, nextIndex, h, v]
    · have he : i.val + 1 = k := by omega
      simpa [wrap, nextIndex, h, v, he] using (hx 0 j.val (by omega)).symm
  have north (i j : Fin k) : B v i j = u i.val (j.val + 1) := by
    change wrap b j * v i (nextIndex j) = _
    by_cases h : j.val + 1 < k
    · simp [wrap, nextIndex, h, v]
    · have he : j.val + 1 = k := by omega
      simpa [wrap, nextIndex, h, v, he] using (hy i.val 0 i.isLt (by omega)).symm
  have zero : v = 0 := by
    apply joint_eigen A B commute b c e avoid ha hb
    funext i j
    change e * u i.val j.val = c * (A v i j + B v i j)
    rw [east, north, hz _ _ i.isLt j.isLt]
  intro i j hij
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    by_cases hi : i < k
    · induction j using Nat.strong_induction_on with
      | h j jh =>
        by_cases hj : j < k
        · exact congrFun (congrFun zero ⟨i, hi⟩) ⟨j, hj⟩
        · have step := hy i (j - k) hi (by omega)
          rw [Nat.sub_add_cancel (by omega : k ≤ j), jh (j - k) (by omega) (by omega),
            mul_zero] at step
          exact step
    · have step := hx (i - k) j (by omega)
      rw [Nat.sub_add_cancel (by omega : k ≤ i), ih (i - k) (by omega) j (by omega),
        mul_zero] at step
      exact step

end SectionConjecture.LogBound.PlaneAnchor
