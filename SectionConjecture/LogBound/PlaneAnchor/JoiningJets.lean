import SectionConjecture.LogBound.PlaneAnchor.JetRead
import SectionConjecture.LogBound.PlaneAnchor.JoiningSection

/-!
# The fixed joining coordinate and the two free rows

Use the whole degree-n system for the two free coordinates. At the joining
divisor we evaluate sections, while off it we evaluate their ratios and jets.
Both families have exactly the same coefficient types.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open OAI.NumberTheory.Transcendence LineBundle

variable {K : Type} [Field K] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
  (J : JoiningSection C P Q n)

/-- Restrict to this open for the affine projection. -/
abbrev chart := C.X.unitOpen J.coord

/-- Raw extension to all stalks, used as an inverse only on the chart. -/
abbrev multiplier : C.X.Raw := ((unitize J.coord)⁻¹).val

/-- The numerator family, also evaluated at marks on the joining divisor. -/
abbrev numer (j : Fin n → J.ι) := ∏ a, J.s (j a)

abbrev ratios := JetRead.sections J.s n J.multiplier

theorem regular_numer (j : Fin n → J.ι) : (J.L ^ n).Reg (J.numer j) := by
  simpa using LineBundle.reg_prod (N := fun _ : Fin n => J.L)
    (f := fun i => J.s (j i)) (I := Finset.univ) (fun i _ => J.gen.reg (j i))

theorem regular_ratios (j : Fin n → J.ι) : C.X.RegOn J.chart (J.ratios j) := by
  have hu : (J.L ^ n).RegOn J.chart (unitize J.coord).val :=
    (J.regular.regOn _).unitize fun _ => Scheme.isUnit_of_mem_unitOpen
  change C.X.RegOn J.chart (J.numer j * J.multiplier)
  rw [mul_comm]
  exact hu.frame_iff'.mp ((J.regular_numer j).regOn _)

theorem multiplier_unit (x : C.X) : IsUnit (J.multiplier x) :=
  (Pi.isUnit_iff.mp (unitize J.coord)⁻¹.isUnit) x

theorem multiplier_mul {x : C.X} (hx : x ∈ J.chart) :
    J.multiplier x * J.coord x = 1 := by
  have he : (unitize J.coord).val x = J.coord x :=
    unitize_apply (Scheme.isUnit_of_mem_unitOpen hx)
  rw [← he]
  exact congrFun (Units.inv_mul (unitize J.coord)) x

theorem ratio_mul {x : C.ratPt} (hx : x.val.support ∈ J.chart) (j : Fin n → J.ι) :
    x.val.eval (J.ratios j) * x.val.eval J.coord = x.val.eval (J.numer j) := by
  change x.val.eval (J.numer j * J.multiplier) * _ = _
  rw [map_mul, mul_assoc, ← map_mul, Scheme.pt.eval_def _ (J.multiplier * _),
    Pi.mul_apply, J.multiplier_mul hx, map_one, mul_one]

variable [Fintype J.ι]

/-- At the joining divisor use the numerator, which has no pole. -/
def values (x : C.ratPt) (j : Fin n → J.ι) : K := x.val.eval (J.numer j)

theorem interpolate_values {κ : Type} [Fintype κ] (x : κ → C.ratPt)
    (hi : Function.Injective x) (hn : Fintype.card κ ≤ n + 1) (a : κ → K) :
    ∃ c : (Fin n → J.ι) → K, ∀ i, c ⬝ᵥ J.values (x i) = a i := by
  obtain ⟨c, hc⟩ := J.gen.hasCoords.jets_sum C.π (x := fun i => (x i).val)
    (fun i => (x i).property) (Subtype.val_injective.comp hi) (m := fun _ => 1)
    (n := n) (by simpa using hn) (fun i => C.π.spCoord (a i) (x i).val.support)
  refine ⟨c, fun i => ?_⟩
  have h := hc i
  rw [pow_one, ← (x i).val.ker_evalOs_eq_maximalIdeal, RingHom.mem_ker, map_sub,
    ← Scheme.pt.eval_def, ← Scheme.pt.eval_def, sub_eq_zero] at h
  simpa only [Scheme.Hom.eval_spCoord, (x i).property, Sp.toRingHom_pt, RingHom.id_apply,
    map_sum, map_mul, dotProduct, values, numer] using h.symm

theorem one_value (x : C.ratPt) :
    ∃ c, c ⬝ᵥ J.values x ≠ 0 := by
  obtain ⟨c, e⟩ := J.interpolate_values (fun _ : Unit => x)
    (Function.injective_of_subsingleton _) (by simp) 1
  exact ⟨c, by rw [e ()]; exact one_ne_zero⟩

theorem two_values (hn : 0 < n) {x y : C.ratPt} (h : x ≠ y) :
    Function.Surjective fun c => (c ⬝ᵥ J.values x, c ⬝ᵥ J.values y) := by
  rintro ⟨a, b⟩
  have hi : Function.Injective ![x, y] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]
  obtain ⟨c, e⟩ := J.interpolate_values ![x, y] hi (by simp; omega) ![a, b]
  exact ⟨c, Prod.ext (e 0) (e 1)⟩

/-- Passing to the set of pairs loses no curve point. -/
theorem ratios_injective (hn : 0 < n) :
    Set.InjOn (fun x : C.ratPt => fun i => x.val.eval (J.ratios i))
      {x | x.val.support ∈ J.chart} := by
  intro x hx y hy e
  by_contra h
  obtain ⟨c, he⟩ := J.two_values hn h (1, 0)
  have eq (a : C.ratPt) (ha : a.val.support ∈ J.chart) :
      (c ⬝ᵥ (fun i => a.val.eval (J.ratios i))) * a.val.eval J.coord =
        c ⬝ᵥ J.values a := by
    simp only [dotProduct, Finset.sum_mul, mul_assoc, J.ratio_mul ha, values]
  have ey : c ⬝ᵥ J.values y = 0 := congrArg Prod.snd he
  have ex : c ⬝ᵥ J.values x = 1 := congrArg Prod.fst he
  rw [← eq y hy] at ey
  dsimp only at e
  rw [← eq x hx, e] at ex
  have hny : y.val.eval J.coord ≠ 0 :=
    ((Scheme.isUnit_of_mem_unitOpen hy).map y.val.evalOs).ne_zero
  rw [(mul_eq_zero.mp ey).resolve_right hny, zero_mul] at ex
  exact zero_ne_one ex

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
