import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import OAI.NumberTheory.Transcendence.Geo.An.Immersion

/-!
# A disk on the Fermat fibre

For Prefix II of #2920, construct a local holomorphic isomorphism at the
point with coordinates `![1, 1, 0]`. Only the dimension at this point is
needed for the subsequent propagation of relative dimension.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.Analytic

open Filter Topology
open PSpace (Rep InChart normVec)

-- The power map is locally invertible at 1, with no global choice of a root.
private theorem inverse_power {d : ℕ} (hd : d ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 1 ∧ r 1 = 1 ∧
      (∀ᶠ u in 𝓝 (1 : ℂ), r (u ^ d) = u) ∧ (∀ᶠ u in 𝓝 (1 : ℂ), r u ^ d = u) := by
  let f : ℂ → ℂ := fun u => u ^ d
  have ha : AnalyticAt ℂ f 1 := analyticAt_id.pow d
  have hder : deriv f 1 ≠ 0 := by
    rw [show deriv f 1 = _ from (hasDerivAt_pow d (1 : ℂ)).deriv]
    simp [hd]
  let r := ha.hasStrictDerivAt.localInverse f _ _ hder
  have hl : ∀ᶠ u in 𝓝 (1 : ℂ), r (u ^ d) = u :=
    ha.hasStrictDerivAt.eventually_left_inverse hder
  have hr : ∀ᶠ u in 𝓝 (f 1), r u ^ d = u :=
    ha.hasStrictDerivAt.eventually_right_inverse hder
  have h : f 1 = 1 := one_pow _
  exact ⟨r, h ▸ ha.analyticAt_localInverse hder, by simpa using hl.self_of_nhds,
    hl, h ▸ hr⟩

/-- One point of analytic dimension one on the actual projective Fermat fibre. -/
theorem fermat_disk {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {d : ℕ}
    (A : Plain E (Terms d)) (p : A.H.Pt) (hd : 3 ≤ d)
    (he : form (A.coord p) =
      (X 2 : MvPolynomial (Fin 3) ℂ) ^ d + X 0 ^ d - X 1 ^ d) :
    ∃ x : (universal A).pt (A.H.seat p), HasDim x 1 := by
  classical
  have hd' : d ≠ 0 := by omega
  obtain ⟨r, ha, hr, left, right⟩ := inverse_power hd'
  let X := (universal A).pt (A.H.seat p)
  let j : X → CP (Fin 3) := (model A.X).incl
  let v (t : ℂ) : Fin 3 → ℂ := ![r (1 - t ^ d), 1, t]
  have sub : AnalyticAt ℂ (fun t : ℂ => 1 - t ^ d) 0 :=
    analyticAt_const.sub (analyticAt_id.pow d)
  have e : (1 : ℂ) - 0 ^ d = 1 := by rw [zero_pow hd', sub_zero]
  have hv : HolAt v 0 := by
    apply regAt_pi.mpr
    intro i
    fin_cases i
    · have h : AnalyticAt ℂ r ((fun t : ℂ => 1 - t ^ d) 0) := by simpa only [e] using ha
      exact holAt_of_analyticAt (h.comp (f := fun t : ℂ => 1 - t ^ d) sub)
    · exact regAt_const
    · exact regAt_id
  have ne (t : ℂ) : v t ≠ 0 := fun h => one_ne_zero (show (1 : ℂ) = 0 from congrFun h 1)
  have mem : ∀ᶠ t in 𝓝 (0 : ℂ), CP.proj (v t) ∈ Set.range j := by
    have tend : Tendsto (fun t : ℂ => 1 - t ^ d) (𝓝 0) (𝓝 1) := by
      simpa only [e] using sub.continuousAt.tendsto
    filter_upwards [tend.eventually right] with t ht
    apply (mem_fibre A p (CP.rep_proj (ne t))).mpr
    rw [he, eval_sub, eval_add, eval_pow, eval_pow, eval_pow, eval_X, eval_X, eval_X]
    change t ^ d + r (1 - t ^ d) ^ d - 1 ^ d = 0
    rw [ht, one_pow]
    ring
  -- Only the values of the inverse on the image near zero will enter the proof.
  let : Nonempty X := ⟨Classical.choose mem.self_of_nhds⟩
  let g (t : ℂ) : X := Function.invFun j (CP.proj (v t))
  have reps : ∀ᶠ t in 𝓝 (0 : ℂ), Rep (j (g t)) (v t) := by
    filter_upwards [mem] with t ht
    exact CP.rep_iff_proj.mpr ⟨ne t, (Function.invFun_eq ht).symm⟩
  have hg : HolAt g 0 :=
    (model A.X).holAt_fiber_iff.mpr (CP.regAt_of_rep hv reps)
  have normalize {x : CP (Fin 3)} {t : ℂ} (h : Rep x (v t)) :
      InChart x 1 ∧ normVec 1 x = v t := by
    have hi : InChart x 1 := h.inChart_iff.mpr (show IsUnit (1 : ℂ) from isUnit_one)
    refine ⟨hi, ?_⟩
    simpa only [show v t 1 = 1 from rfl, one_smul] using h.smul_normVec hi
  let N (x : X) := normVec 1 (j x)
  let f (x : X) := N x 2
  obtain ⟨hi, hn⟩ := normalize reps.self_of_nhds
  have hn' : HolAt N (g 0) :=
    (CP.regAt_normVec hi).comp ((model A.X).hol_incl (g 0))
  have hf : HolAt f (g 0) := hn'.apply 2
  have fg : f ∘ g =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [reps] with t ht
    exact congrFun (normalize ht).2 2
  -- On the fibre, the equation recovers the first coordinate in this branch.
  have gf : g ∘ f =ᶠ[𝓝 (g 0)] id := by
    have h₀ : N (g 0) 0 = 1 := (congrFun hn 0).trans (show r (1 - 0 ^ d) = 1 by rw [e, hr])
    have tend : Tendsto (fun x => N x 0) (𝓝 (g 0)) (𝓝 1) :=
      h₀ ▸ (hn'.apply 0).continuousAt.tendsto
    have chart := ((model A.X).hol_incl (g 0)).continuousAt.eventually
      (CP.eventually_inChart hi)
    have tend' : Tendsto f (𝓝 (g 0)) (𝓝 0) :=
      by simpa only [show f (g 0) = 0 from fg.eq_of_nhds] using hf.continuousAt.tendsto
    filter_upwards [chart, tend.eventually left, tend'.eventually reps] with x hx hleft hrep
    have hvx : Rep (j x) (N x) := hx.rep
    have hself : N x 1 = 1 := hx.normVec_self
    have eq := (mem_fibre A p hvx).mp ⟨x, rfl⟩
    rw [he, eval_sub, eval_add, eval_pow, eval_pow, eval_pow, eval_X, eval_X, eval_X,
      hself, one_pow] at eq
    have hp : 1 - (f x) ^ d = N x 0 ^ d := by
      rw [← sub_eq_zero.mp eq, show f x = N x 2 from rfl, add_sub_cancel_left]
    have same : v (f x) = N x := by
      funext i
      fin_cases i
      · change r (1 - f x ^ d) = N x 0
        rw [hp, hleft]
      · exact hself.symm
      · rfl
    apply (model A.X).injective_incl (A.H.seat p)
    exact hrep.unique (by rw [same]; exact hvx)
  have iso : HolIsoAt g 0 := ⟨hg, f, hf, fg, gf⟩
  exact ⟨g 0, iso.hasDim_iff.mp (by simpa using pureDim_model ℂ 0)⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
