import SectionConjecture.LogBound.PlaneAnchor.InfinityTrace
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Trace.Basic

/-! # Monomial residue coefficients at the universal pole

Let `G` be monic over `A⟦X⟧` with reduction `f` at `X = 0`, of degree `d`, and identify
`AdjoinRoot G` with `(AdjoinRoot f)⟦X⟧`. At infinity, with parameter `t = 1 / x` and `z = y / x`,
the differential `x ^ i y ^ j dx / F_y` becomes `-t ^ (d - 3 - i - j) z ^ j dt / G_z`; its formal
residue is `monomialResidue`. The theorem `pole_coefficient` shows that this residue has trace zero
for `j < d` and computes it on the diagonal `i + j + 2 = d` (C2, step 3 of the plan on issue #2721).

The trace over `A⟦X⟧` of `z ^ j / G_z` is the constant series `[j = d - 1]` by Euler's formula
`infinity_trace`. The residue takes its coefficient in degree `i + j + 2 - d`, which is positive
when `j = d - 1`, so that coefficient always vanishes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open scoped PowerSeries

/-- In the opposite chart the parameter is the inverse abscissa.
The coefficient is zero when the differential has no pole. -/
def monomialResidue {A : Type} [CommRing A] (d : ℕ) (z v : PowerSeries A)
    (i j : ℕ) : A :=
  if d ≤ i + j + 2 then -(PowerSeries.coeff (i + j + 2 - d) (z ^ j * v)) else 0

namespace PoleCoefficient

/-- The constant coefficient of `e` is reduction of the coefficients at `X = 0`: it sends the
class of `p` modulo `G` to the class of the reduction of `p` modulo `f`. -/
theorem constantCoeff_equiv_mk {A : Type} [CommRing A] {f : Polynomial A}
    {G : Polynomial A⟦X⟧} (e : AdjoinRoot G ≃ₐ[A⟦X⟧] (AdjoinRoot f)⟦X⟧)
    (hz : PowerSeries.constantCoeff (e (AdjoinRoot.root G)) = AdjoinRoot.root f)
    (p : Polynomial A⟦X⟧) :
    PowerSeries.constantCoeff (e (AdjoinRoot.mk G p)) =
      AdjoinRoot.mk f (p.map PowerSeries.constantCoeff) := by
  have h : ((PowerSeries.constantCoeff (R := AdjoinRoot f)).comp
      (e : AdjoinRoot G →+* (AdjoinRoot f)⟦X⟧)).comp (AdjoinRoot.mk G) =
        (AdjoinRoot.mk f).comp (Polynomial.mapRingHom PowerSeries.constantCoeff) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · have hc : e (AdjoinRoot.mk G (Polynomial.C a)) =
          PowerSeries.map (algebraMap A (AdjoinRoot f)) a := e.commutes a
      simp only [RingHom.comp_apply, RingHom.coe_coe, Polynomial.coe_mapRingHom,
        Polynomial.map_C, hc]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rfl
    · simpa using hz
  exact DFunLike.congr_fun h p

end PoleCoefficient

/-- All reduced monomials have trace-zero residue. On the top correction
diagonal these residues are the negatives of the inverse-derivative tests. -/
theorem pole_coefficient {A : Type} [CommRing A] {f : Polynomial A}
    {G : Polynomial A⟦X⟧} (hg : G.Monic) (h0 : G.map PowerSeries.constantCoeff = f)
    (e : AdjoinRoot G ≃ₐ[A⟦X⟧] (AdjoinRoot f)⟦X⟧)
    (hz : PowerSeries.constantCoeff (e (AdjoinRoot.root G)) = AdjoinRoot.root f)
    (tr : ∀ (v : (AdjoinRoot f)⟦X⟧) (m : ℕ),
      PowerSeries.coeff m (Algebra.trace A⟦X⟧ (AdjoinRoot f)⟦X⟧ v) =
        Algebra.trace A (AdjoinRoot f) (PowerSeries.coeff m v))
    (u : AdjoinRoot G) (hu : AdjoinRoot.mk G (Polynomial.derivative G) * u = 1) :
    let z := e (AdjoinRoot.root G)
    let v := e u
    let r := monomialResidue f.natDegree z v
    AdjoinRoot.mk f (Polynomial.derivative f) * PowerSeries.constantCoeff v = 1 ∧
      (∀ i j, j < f.natDegree → Algebra.trace A (AdjoinRoot f) (r i j) = 0) ∧
      ∀ i j, i + j + 2 = f.natDegree →
        r i j = -(AdjoinRoot.root f ^ j * PowerSeries.constantCoeff v) := by
  intro z v r
  have hzv (j : ℕ) : z ^ j * v = e (AdjoinRoot.root G ^ j * u) := by
    rw [map_mul, map_pow]
  refine ⟨?_, fun i j hj => ?_, fun i j hij => ?_⟩
  · have h := congrArg (fun w => PowerSeries.constantCoeff (e w)) hu
    simp only [map_mul, map_one] at h
    rwa [PoleCoefficient.constantCoeff_equiv_mk e hz, ← Polynomial.derivative_map, h0] at h
  · simp only [r, monomialResidue]
    split_ifs with hd
    · nontriviality A
      have hdeg : f.natDegree = G.natDegree := by
        rw [← h0, hg.natDegree_map]
      rw [map_neg, ← tr, hzv, Algebra.trace_eq_of_algEquiv e,
        infinity_trace G hg u hu j (hdeg ▸ hj), neg_eq_zero]
      split_ifs with hj'
      · rw [PowerSeries.coeff_one, ite_eq_right (by omega)]
      · exact map_zero _
    · exact map_zero _
  · simp only [r, monomialResidue]
    rw [ite_eq_left hij.ge, hij, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, map_pow, hz]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
