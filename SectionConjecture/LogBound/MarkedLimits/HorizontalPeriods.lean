import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import SectionConjecture.LogBound.Extension.Algebraic
import SectionConjecture.LogBound.MarkedLimits.PathPeriods
import SectionConjecture.LogBound.TraceCharts.ChartEvaluation

/-!
# Periods of the universal extension in the working box

Trperiod 86–96, 1046–1067. Use the periods of the given working
box in both charts. Lift the integral lattice and extend scalars
before writing the inverse in the chosen algebraic Lie basis.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedLimits.SharedBox

noncomputable section

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence
open Vertical TraceRows JointPlan.Centres.PeriodMarking Matrix

attribute [local instance] AGp.ExpTheory.assembled

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
    (c : PeriodBoxes.Coordinates A (2 * g))
    (v : Trace.Space g ≃ₗ[ℂ] (model A).Lie (base F ℂ))

local notation "Λ" => (Classical.choose (PeriodBoxes.Coordinates.periods c v))

/-- The columns supplied by the working box generate precisely the
kernel of the exponential, in its given complex Lie coordinates. -/
def baseCycles : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (model A).lattice (base F ℂ) := by
  let f : (Fin (2 * g) → ℤ) →+ (model A).lattice (base F ℂ) :=
    AddMonoidHom.mk' (fun n => ⟨v (Trace.period Λ n), by
      rw [AGp.mem_lattice]
      simpa only [zero_add, map_zero] using
        TraceCharts.exp_periodic v (c.periods v).choose_spec n 0⟩) (by
      intro m n
      apply Subtype.ext
      change v (Trace.period Λ (m + n)) = v (Trace.period Λ m) + v (Trace.period Λ n)
      have hadd : (fun j => ((m + n) j : ℝ)) =
          (fun j => (m j : ℝ)) + (fun j => (n j : ℝ)) := by
        funext j
        simp
      simp only [Trace.period, hadd, map_add])
  refine LinearEquiv.ofBijective f.toIntLinearMap ⟨?_, ?_⟩
  · intro x y h
    have hz : v (Trace.period Λ x) = v (Trace.period Λ y) := congrArg Subtype.val h
    have he := (Λ).injective (v.injective hz)
    funext j
    exact_mod_cast congrFun he j
  · intro z
    have h : project Λ 0 = project Λ (v.symm z.val) := by
      apply c.point.injective
      rw [(c.periods v).choose_spec, (c.periods v).choose_spec, v.apply_symm_apply,
        AGp.exp_lattice, map_zero, map_zero]
    obtain ⟨n, hn⟩ := differs Λ h
    rw [zero_add] at hn
    exact ⟨n, Subtype.ext ((congrArg v hn).trans (v.apply_symm_apply z.val))⟩

theorem baseCycles_val (n : Fin (2 * g) → ℤ) :
    (baseCycles c v n).val = v (Trace.period Λ n) := rfl

variable {k : Type} [Field k] {G : AbVar k} {ι : F →+* k}
    (a : AGp.Cart (Sp.map ι) (model G) (model A)) {s : (Sp k).pt ℂ}
    (hs : (Sp.map ι).pt s = base F ℂ) (W : Vertical.Universal G g)

/-- First pass to the geometric target at this embedding, then
use the lattice isomorphism of the actual vector extension. -/
def cycles : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] W.E.total.lattice s :=
  ((baseCycles c v).trans (a.dZ hs).symm).trans (W.E.liftZ s)

theorem cycles_project (n : Fin (2 * g) → ℤ) :
    a.d hs (W.E.p.d s (cycles c v a hs W n).val) = v (Trace.period Λ n) := by
  rw [cycles, LinearEquiv.trans_apply, LinearEquiv.trans_apply, W.E.d_liftZ,
    AGp.Cart.symm_dZ_val, LinearEquiv.apply_symm_apply, baseCycles_val]

/-- Trperiod 86–96. These are the lifted periods as a complex basis,
including the entries in the vector kernel. -/
def periodBasis : Module.Basis (Fin (2 * g)) ℂ (W.E.total.Lie s) :=
  let h : IsBaseChange ℂ (W.E.total.lattice s).subtype := W.balanced s
  h.basis ((Pi.basisFun ℤ (Fin (2 * g))).map (cycles c v a hs W))

theorem periodBasis_apply (j : Fin (2 * g)) :
    periodBasis c v a hs W j = (cycles c v a hs W (Pi.single j 1)).val := by
  let h : IsBaseChange ℂ (W.E.total.lattice s).subtype := W.balanced s
  refine (h.basis_apply ((Pi.basisFun ℤ _).map (cycles c v a hs W)) j).trans ?_
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

theorem periodBasis_repr (n : Fin (2 * g) → ℤ) (j : Fin (2 * g)) :
    (periodBasis c v a hs W).repr (cycles c v a hs W n).val j = (n j : ℂ) := by
  let h : IsBaseChange ℂ (W.E.total.lattice s).subtype := W.balanced s
  let L := cycles c v a hs W
  change (h.basis ((Pi.basisFun ℤ _).map L)).repr
    ((W.E.total.lattice s).subtype (L n)) j = _
  rw [IsBaseChange.basis_repr_comp_apply]
  change algebraMap ℤ ℂ ((Pi.basisFun ℤ _).repr (L.symm (L n)) j) = _
  rw [L.symm_apply_apply, Pi.basisFun_repr]
  simp

variable (D : Module.Basis (Fin (2 * g)) k W.E.total.ratLie)

local notation "H" => (AGp.extendBasis s D)
local notation "P" => (periodBasis c v a hs W)

/-- The horizontal periods and their inverse, in the same rational frame. -/
def omega : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ := (H).toMatrix P

def inverse : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ := (P).toMatrix H

theorem omega_inverse : omega c v a hs W D * inverse c v a hs W D = 1 :=
  Module.Basis.toMatrix_mul_toMatrix_flip H P

theorem inverse_omega : inverse c v a hs W D * omega c v a hs W D = 1 :=
  Module.Basis.toMatrix_mul_toMatrix_flip P H

theorem omega_inv : (omega c v a hs W D)⁻¹ = inverse c v a hs W D :=
  Matrix.inv_eq_right_inv (omega_inverse c v a hs W D)

theorem inverse_apply (w : W.E.total.Lie s) :
    inverse c v a hs W D *ᵥ (H).equivFun w = (P).equivFun w := by
  change (P).toMatrix H *ᵥ (H).repr w = (P).repr w
  rw [Module.Basis.toMatrix_mulVec_repr]

theorem omega_apply (n : Fin (2 * g) → ℤ) :
    omega c v a hs W D *ᵥ (fun i => (n i : ℂ)) =
      (H).equivFun (cycles c v a hs W n).val := by
  have he : (fun i => (n i : ℂ)) = (P).equivFun (cycles c v a hs W n).val :=
    funext fun i => (periodBasis_repr c v a hs W n i).symm
  rw [he]
  change (H).toMatrix P *ᵥ (P).repr _ = (H).repr _
  rw [Module.Basis.toMatrix_mulVec_repr]

/-- Projection to the abelian Lie algebra with precisely the
holomorphic indexing used by the marking. -/
def hol : W.E.total.Lie s →ₗ[ℂ] (Fin (2 * g / 2) → ℂ) :=
  (LinearEquiv.piCongrLeft ℂ (fun _ => ℂ)
    (finCongr (Nat.mul_div_cancel_left g (by decide : 0 < 2)).symm)).toLinearMap.comp
      (v.symm.toLinearMap.comp ((a.d hs).toLinearMap.comp (W.E.p.d s)))

theorem hol_apply (w : W.E.total.Lie s) :
    hol v a hs W w = logFromBox (v.symm (a.d hs (W.E.p.d s w))) := rfl

local notation "ev" => even_two_mul g
local notation "graded" => periods ev (fromBox Λ)

theorem hol_column (j : Fin (2 * g)) (i : Fin (2 * g / 2)) :
    hol v a hs W (P j) i = graded (holomorphic ev i) j := by
  rw [hol_apply, periodBasis_apply, cycles_project, v.symm_apply_apply]
  have hc : Trace.period Λ (Pi.single j 1) = Λ (Pi.single j 1) := by
    unfold Trace.period
    congr 1
    funext l
    by_cases h : l = j <;> simp [h]
  rw [hc]
  change fromBox Λ (Pi.single j 1) i = _
  simp [periods, holomorphic]

/-- The inverse used in the Lie variable agrees with the holomorphic
part of the working period box, on all complex vectors. -/
theorem hol_inverse (w : W.E.total.Lie s) (i : Fin (2 * g / 2)) :
    (graded *ᵥ (inverse c v a hs W D *ᵥ (H).equivFun w)) (holomorphic ev i) =
      logFromBox (v.symm (a.d hs (W.E.p.d s w))) i := by
  rw [inverse_apply, ← hol_apply]
  have h : ∑ j, (P).repr w j • hol v a hs W (P j) = hol v a hs W w := by
    simpa only [map_sum, map_smul] using congrArg (hol v a hs W) ((P).sum_repr w)
  rw [← h]
  change (graded *ᵥ ((P).repr w)) _ = _
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hol_column, mul_comm]

/-- A prescribed logarithm of the abelian projection picks out a
unique logarithm of the actual point in the vector extension. -/
theorem exists_log (Y : W.E.total.pt s) (z : Trace.Space g)
    (hz : (model A).exp (base F ℂ) (v z) = a.pt hs (W.E.p.pt s Y)) :
    ∃! w, W.E.total.exp s w = Y ∧ a.d hs (W.E.p.d s w) = v z := by
  have he : (model G).exp s ((a.d hs).symm (v z)) = W.E.p.pt s Y := by
    apply (a.pt hs).injective
    rw [AGp.Cart.pt_exp, LinearEquiv.apply_symm_apply, hz]
  obtain ⟨w, hw, hY⟩ := W.E.exists_lift Y _ he
  refine ⟨w, ⟨hY, by rw [hw, LinearEquiv.apply_symm_apply]⟩, ?_⟩
  intro w' hw'
  exact W.E.lift_unique ((a.d hs).injective (hw'.2.trans
    (by rw [hw, LinearEquiv.apply_symm_apply]))) (hw'.1.trans hY.symm)

/-- The numerator in the working box is also the numerator for the
full horizontal periods, by uniqueness of the vector lift. -/
theorem torsion_numerator {m : ℕ} (T : W.E.total.pt s) (ht : m • T = 0)
    (w : W.E.total.Lie s) (hw : W.E.total.exp s w = T)
    (z : Trace.Space g) (hz : a.d hs (W.E.p.d s w) = v z)
    (n : Fin (2 * g) → ℤ) (hn : fromBox Λ (fun i => (n i : ℝ)) = (m : ℝ) • logFromBox z) :
    omega c v a hs W D *ᵥ (fun i => (n i : ℂ)) = m • (H).equivFun w := by
  have hp : Trace.period Λ n = m • z := by
    apply logFromBox.injective
    rw [map_nsmul]
    rw [Nat.cast_smul_eq_nsmul] at hn
    exact hn
  have he : (cycles c v a hs W n).val = m • w := by
    apply W.E.lift_unique
    · apply (a.d hs).injective
      rw [cycles_project, hp, map_nsmul, map_nsmul, map_nsmul, hz]
    · rw [AGp.exp_lattice, map_nsmul, hw, ht]
  rw [omega_apply, he, map_nsmul]

open Filter Topology OAI.NumberTheory.Transcendence.Analytic in
/-- A local holomorphic chart of endpoints admits a logarithm branch
with prescribed horizontal value. Only the endpoint parametrization
has to be supplied by the scalar chart. -/
theorem log_on_chart (Y : (Fin (2 * g) → ℂ) → W.E.total.pt s)
    (x : Fin (2 * g) → ℂ) (hY : RegAt .hol Y x)
    (w : W.E.total.Lie s) (hw : W.E.total.exp s w = Y x) :
    ∃ L : (Fin (2 * g) → ℂ) → (Fin (2 * g) → ℂ),
      AnalyticAt ℂ L x ∧ L x = (H).equivFun w ∧
      ∀ᶠ z in 𝓝 x, W.E.total.exp s ((H).equivFun.symm (L z)) = Y z := by
  obtain ⟨e, he, h⟩ := AGp.exp_chart w
  have ht : Y x ∈ e.target := by
    rw [← hw, ← h]
    exact e.map_source he
  have ha : AnalyticAt ℂ (fun z => e.symm (Y z)) x := ((e.symm_regAt ht).comp hY).analyticAt
  refine ⟨fun z => (H).equivFun (e.symm (Y z)),
    ((H).equivFun.toContinuousLinearEquiv.analyticAt _).comp ha, ?_, ?_⟩
  · dsimp only
    rw [← hw, ← h, e.left_inv he]
  filter_upwards [hY.continuousAt.tendsto.eventually (e.eventually_right_inv ht)] with z hz
  rw [LinearEquiv.symm_apply_apply, ← h]
  exact hz

end
end SectionConjecture.LogBound.MarkedLimits.SharedBox
