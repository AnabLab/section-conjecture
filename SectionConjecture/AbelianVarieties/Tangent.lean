import SectionConjecture.AbelianVarieties.Logarithm

/-!
# The local logarithm as a tangent vector

The limit used in the statement of (L) is a derivation at the identity.
This justifies evaluating it on a finite generating set. We also record
the behavior on torsion and independence of torsion translates.
-/

open Filter Topology SAV

namespace SectionConjecture.AV.OriginChart

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}
variable {L : Type} [Field L] [Algebra k L] [TopologicalSpace L]
variable {O : OriginChart G} {y y' : G.Point L} {z : O.R → L}

omit [TopologicalSpace L] in
/-- Factorial multiples eventually kill any given torsion point. -/
theorem eventually_factorial_smul_eq_zero {a : ℕ} (ha : 0 < a) (hy : a • y = 0) :
    ∀ᶠ n : ℕ in atTop, n.factorial • y = 0 := by
  filter_upwards [eventually_ge_atTop a] with n hn
  obtain ⟨q, hq⟩ := Nat.dvd_factorial ha hn
  rw [hq, mul_comm, mul_smul, hy, smul_zero]

theorem HasLog.add_torsion (h : O.HasLog y z) {a : ℕ} (ha : 0 < a) (hy : a • y' = 0) :
    O.HasLog (y + y') z := by
  obtain ⟨u, hu, hz⟩ := h
  refine ⟨u, ?_, hz⟩
  filter_upwards [hu, eventually_factorial_smul_eq_zero ha hy] with n hn hn'
  rw [smul_add, hn', add_zero, hn]

theorem hasLog_torsion (O : OriginChart G) {a : ℕ} (ha : 0 < a) (hy : a • y = 0) :
    O.HasLog y 0 := by
  simpa using (O.hasLog_zero.add_torsion ha hy)

variable [T2Space L]

theorem HasLog.on_scalars (h : O.HasLog y z) (r : k) :
    z (algebraMap k O.R r) = 0 := by
  obtain ⟨u, _, hz⟩ := h
  refine tendsto_nhds_unique (hz _).2 ?_
  simp only [AlgHom.commutes, sub_self, zero_div]
  exact tendsto_const_nhds

variable [IsTopologicalRing L]

theorem HasLog.add (h : O.HasLog y z) (a b : O.R) :
    z (a + b) = z a + z b := by
  obtain ⟨u, _, hz⟩ := h
  refine tendsto_nhds_unique (hz _).2 (((hz a).2.add (hz b).2).congr' ?_)
  filter_upwards with n
  rw [map_add, map_add, ← add_div]
  ring

theorem HasLog.mul (h : O.HasLog y z) (a b : O.R) :
    z (a * b) = z a * O.atZero L b + O.atZero L a * z b := by
  obtain ⟨u, _, hz⟩ := h
  have he := ((hz a).2.mul (hz b).1).add
    ((tendsto_const_nhds (x := O.atZero L a)).mul (hz b).2)
  refine tendsto_nhds_unique (hz _).2 (he.congr' ?_)
  filter_upwards with n
  rw [map_mul, map_mul]
  ring

/-- A logarithm in regular coordinates is linear over the field of definition.
No choice of tangent basis is required. -/
def HasLog.linear (h : O.HasLog y z) : O.R →ₗ[k] L where
  toFun := z
  map_add' := h.add
  map_smul' r a := by
    rw [Algebra.smul_def, h.mul, h.on_scalars, AlgHom.commutes, zero_mul, zero_add]
    exact (Algebra.smul_def r (z a)).symm

@[simp] theorem HasLog.linear_apply (h : O.HasLog y z) (a : O.R) : h.linear a = z a := rfl

end

end SectionConjecture.AV.OriginChart
