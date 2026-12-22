import SectionConjecture.Inputs.LogBound.Tate
import SectionConjecture.LogBound.Projection.FieldModel

/-!
# Fixed image at level four, Proposition 11.1 (`prop:kummer2`)

The number field can be chosen to make all four-torsion rational.
On this model the full Galois algebra is the one used for (11.4).
-/

open SAV CategoryTheory AlgebraicGeometry

namespace SectionConjecture.LogBound.Projection

open AV Kummer Kummer.Two Counterexample.Coordinates

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G A : AbVar k}

open FixedField Module

section Level

variable {D : Type} [AddCommGroup D]

/-- For (11.4) `eq:matrix`, the kernel of level two is four times
the full inverse limit. Shift the compatible sequence by two
levels and use `TauCeti.TateModule.coe_proj_eq_pow_nsmul` to see that
the new terms lie in the correct torsion subgroups. -/
theorem level_two_divisible (x : T D) (h : level 2 x = 0) :
    ∃ y : T D, x = (4 : ℕ) • y := by
  have hk (n : ℕ) : (2 ^ n : ℕ) • level (2 + n) x = 0 :=
    (TauCeti.TateModule.coe_proj_eq_pow_nsmul x 2 n).symm.trans h
  have hc (n : ℕ) : (2 : ℕ) • level (2 + (n + 1)) x = level (2 + n) x := by
    have hs := congrArg Subtype.val (TauCeti.TateModule.proj_succ x (2 + n))
    rw [TauCeti.tateModuleTransition_apply] at hs
    exact hs
  refine ⟨TauCeti.TateModule.mk
    (fun n => ⟨level (2 + n) x, AddSubgroup.torsionBy.nsmul_iff.mpr (hk n)⟩)
    fun n => Subtype.ext ((TauCeti.tateModuleTransition_apply 2 D n _).trans (hc n)),
    TauCeti.TateModule.ext fun n => Subtype.ext ?_⟩
  rw [map_nsmul, AddSubgroup.coe_nsmul, TauCeti.TateModule.proj_mk]
  change level n x = (2 ^ 2 : ℕ) • level (2 + n) x
  rw [Nat.add_comm 2 n]
  exact TauCeti.TateModule.coe_proj_eq_pow_nsmul x n 2

/-- For (11.4) `eq:matrix`, choose a basis of the free Tate module.
Apply `level_two_divisible` to the differences between its vectors
and their transforms, then extend linearly. -/
theorem near_of_four [Module.Free ℤ_[2] (T D)] (f : AddMonoid.End D)
    (h : ∀ x, (4 : ℕ) • x = 0 → f x = x) : Square.Near (act f) := by
  have hd (x : T D) : ∃ y : T D, act f x - x = (4 : ℕ) • y := by
    apply level_two_divisible
    rw [map_sub, level_act, h _ (level_killed x 2), sub_self]
  let b := Module.Free.chooseBasis ℤ_[2] (T D)
  choose y hy using fun i => hd (b i)
  refine ⟨b.constr ℤ_[2] y, b.ext fun i => ?_⟩
  rw [LinearMap.add_apply, LinearMap.smul_apply, b.constr_basis, ← hy, Module.End.one_apply,
    add_sub_cancel]

end Level

namespace Form

variable (M : Form A p)

theorem near (σ : ℂ_[p] ≃ₐ[M.target.F] ℂ_[p]) :
    Square.Near (rep (absolute M.target.A) σ) := by
  obtain ⟨r, hr⟩ := AV.tate_card M.target.A ℂ_[p] 2
  have := (of_card hr).2.1
  exact near_of_four (M.target.A.map σ.toAlgHom) (M.four σ)

theorem algebra_eq :
    GaloisAlgebra (rep (absolute (K := ℂ_[p]) M.target.A)) =
      FixedField.algebra M.target.A ℂ_[p] 2 := by
  unfold GaloisAlgebra FixedField.algebra
  congr 1
  ext X
  constructor
  · rintro ⟨_, ⟨_, σ, rfl⟩, rfl⟩
    exact ⟨σ, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨_, ⟨M.near σ, σ, rfl⟩, rfl⟩

theorem rational (hs : FaltingsSemisimplicity) (hc : FaltingsCommutant) :
    RationalControl (rep (absolute (K := ℂ_[p]) M.target.A))
      (imageOrder (integral M.target.A ℂ_[p]).lattice) := by
  have : NumberField M.target.F := NumberField.of_module_finite ℚ _
  constructor
  · rw [M.algebra_eq]
    exact hs M.target.F ℂ_[p] M.target.A 2
  · intro X hx
    have h := hc M.target.F ℂ_[p] M.target.A 2 X (fun σ =>
      hx _ ⟨M.near σ, σ, rfl⟩)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩

theorem fixed (hs : FaltingsSemisimplicity) (hc : FaltingsCommutant) (hb : Bogomolov) :
    FixedImage (integral M.target.A ℂ_[p]) := by
  have : NumberField M.target.F := NumberField.of_module_finite ℚ _
  obtain ⟨b, h⟩ := hb M.target.F ℂ_[p] M.target.A 2
  obtain ⟨σ, hσ⟩ := h (b + 2) (by omega)
  exact ⟨M.rational hs hc, _, by omega, σ, hσ⟩

include M in
theorem hasCuts (hi : IntegralEndomorphisms) (hs : FaltingsSemisimplicity)
    (hc : FaltingsCommutant) : HasCuts (Projection.ring A ℂ_[p]) := by
  obtain ⟨r, hr⟩ := AV.tate_card M.target.A ℂ_[p] 2
  obtain ⟨_, hfree, hfin, _⟩ := of_card hr
  obtain ⟨hf, hj⟩ := hi M.target.F ℂ_[p] M.target.A
  apply M.cuts
  exact tateCuts _ (M.rational hs hc) (fun _ hφ => represented_commutes hφ) (hj 2)

end Form
end
end SectionConjecture.LogBound.Projection
