import SectionConjecture.LogBound.PlaneAnchor.BranchPrimitive
import SectionConjecture.LogBound.PlaneAnchor.DiscReadings
import SectionConjecture.LogBound.PlaneAnchor.Subdivision

/-!
# A weighted return on a regular disc

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. On the central
fibre the weighted numerators give a polynomial differential. Its
integral along any smooth piece in the disc equals the same weighted
sum of the oriented chord readings. The linear projection can vary
between discs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc.Chart

open Filter Metric Topology MvPolynomial Set MeasureTheory

variable {B J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype J]
    {F : B × ℂ × ℂ → ℂ} {p : B} {z : ℂ × ℂ} {k : ℂ × ℂ →L[ℂ] ℂ}
    {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}
    (M : Chart F A w p z k) (v : J → ℂ)
    {f P Q D : MvPolynomial (Fin 2) ℂ}

/-- The same linear combination of disc primitives as of the columns. -/
def weightedPrimitive (t : ℂ) : ℂ :=
  ∑ j, primitive (k z) (M.disc.density (A j)) (p,t) * v j

/-- The weighted chord is the difference of the two primitive values. -/
theorem weighted_value (a b : B → ℂ × ℂ) :
    (∑ j, M.value a b j p * v j) =
      M.weightedPrimitive v (k (b p)) - M.weightedPrimitive v (k (a p)) := by
  simp only [value, weightedPrimitive, sub_mul, Finset.sum_sub_distrib]

set_option maxHeartbeats 400000 in
/-- Compute the derivative in the disc coordinate. The factor involving
the equation vanishes on the disc, and the other two terms supply the
two coordinate derivatives. -/
theorem hasDerivAt_weightedPrimitive
    (he : ∀ x : ℂ × ℂ, F (p,x) = eval ![x.1, x.2] f)
    (hA : ∀ x : ℂ × ℂ, (∑ j, A j (p,x) * v j) =
      eval ![x.1, x.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f))
    (t : ℂ) (ht : t ∈ ball (k z) M.window.r) :
    HasDerivAt (M.weightedPrimitive v)
      (Node.branchForm P Q (fun u => M.disc.xy (p,u)) t) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_primitive (M.family.regular j) (mem_ball_self M.family.pos)
      (ball_subset_ball M.small ht)).mul_const (v j)
  refine h.congr_deriv ?_
  have hR := M.window.regular p M.window.initial t ht
  have hd := hR.disc.differentiableAt
  obtain ⟨dx, dy⟩ := disc_tangent hd hR.plane.differentiableAt hR.equation hR.nonzero
  let X := fun s => (M.disc.xy s).1
  let Y := fun s => (M.disc.xy s).2
  have hl : HasDerivAt (fun u : ℂ => (p,u)) (0,1) t :=
    (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
  have hX : HasDerivAt (fun u => (M.disc.xy (p,u)).1) (fderiv ℂ X (p,t) (0,1)) t :=
    hd.fst.hasFDerivAt.comp_hasDerivAt_of_eq (l := X) t hl rfl
  have hY : HasDerivAt (fun u => (M.disc.xy (p,u)).2) (fderiv ℂ Y (p,t) (0,1)) t :=
    hd.snd.hasFDerivAt.comp_hasDerivAt_of_eq (l := Y) t hl rfl
  let e := ![(M.disc.xy (p,t)).1, (M.disc.xy (p,t)).2]
  have h0 : eval e f = 0 := (he (M.disc.xy (p,t))).symm.trans (M.window.eqn M.window.initial ht).2
  have hgrad : fderiv ℂ F (p, M.disc.xy (p,t)) (0,1,0) = eval e (pderiv 0 f) ∧
      fderiv ℂ F (p, M.disc.xy (p,t)) (0,0,1) = eval e (pderiv 1 f) :=
    PlaneTest.plane_partials (RingHom.id ℂ) f hR.plane.differentiableAt (Eventually.of_forall he)
  have hdens : (∑ j, M.disc.density (A j) (p,t) * v j) =
      eval e (P * pderiv 1 f - Q * pderiv 0 f + D * f) * (det k F (p,M.disc.xy (p,t)))⁻¹ := by
    refine Eq.trans (b := (∑ j, A j (p,M.disc.xy (p,t)) * v j) *
      (det k F (p,M.disc.xy (p,t)))⁻¹) ?_ (congrArg (· * (det k F (p,M.disc.xy (p,t)))⁻¹)
        (hA (M.disc.xy (p,t))))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LocalDisc.density, mul_right_comm]
  rw [hdens, map_add, map_sub, map_mul, map_mul, map_mul, h0, mul_zero, add_zero,
    Node.branchForm, (hX.congr_deriv dx).deriv, (hY.congr_deriv dy).deriv, hgrad.1, hgrad.2]
  change (eval e P * eval e (pderiv 1 f) - eval e Q * eval e (pderiv 0 f)) *
    (det k F (p,M.disc.xy (p,t)))⁻¹ =
    eval e P * (eval e (pderiv 1 f) * (det k F (p,M.disc.xy (p,t)))⁻¹) +
    eval e Q * (-eval e (pderiv 0 f) * (det k F (p,M.disc.xy (p,t)))⁻¹)
  ring

/-- The ordinary integral of a central arc in a smooth disc reads
the weighted chord between its endpoints in either orientation. -/
theorem weighted_integral
    (he : ∀ x : ℂ × ℂ, F (p,x) = eval ![x.1, x.2] f)
    (hA : ∀ x : ℂ × ℂ, (∑ j, A j (p,x) * v j) =
      eval ![x.1, x.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f))
    {l r : ℝ} {xy : ℝ → Fin 2 → ℂ}
    (hc : ContDiffOn ℝ 1 (fun t => (xy t 0, xy t 1)) (uIcc l r))
    (hm : ∀ t ∈ uIcc l r, (xy t 0, xy t 1) ∈ M.window.domain)
    (hf : ∀ t ∈ uIoo l r, F (p,xy t 0,xy t 1) = 0)
    {a b : B → ℂ × ℂ} (ha : (xy l 0, xy l 1) = a p) (hb : (xy r 0, xy r 1) = b p) :
    let H := fun t => eval (xy t) P * deriv (fun s => xy s 0) t +
      eval (xy t) Q * deriv (fun s => xy s 1) t
    IntervalIntegrable H volume l r ∧ (∫ t in l..r, H t) = ∑ j, M.value a b j p * v j := by
  intro H
  let ξ := fun t => k (xy t 0, xy t 1)
  have hs : ContDiffOn ℝ 1 ξ (uIcc l r) :=
    (k.restrictScalars ℝ).contDiff.comp_contDiffOn hc
  have hi : MapsTo ξ (uIcc l r) (ball (k z) M.window.r) := fun t ht => (hm t ht).2
  have hγ : AnalyticOnNhd ℂ (fun u => M.disc.xy (p,u)) (ball (k z) M.window.r) :=
    fun u hu => (M.window.regular p M.window.initial u hu).disc.comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  have hx (t : ℝ) (ht : t ∈ uIoo l r) :
      xy t = ![(M.disc.xy (p,ξ t)).1, (M.disc.xy (p,ξ t)).2] := by
    have hh : M.disc.xy (p,ξ t) = (xy t 0,xy t 1) :=
      M.window.unique p M.window.initial _ (hm t (Ioo_subset_Icc_self ht)).1 (hf t ht)
    rw [hh]
    funext i
    fin_cases i <;> rfl
  obtain ⟨hint, hval⟩ := Node.branch_integral hγ
    (M.hasDerivAt_weightedPrimitive v he hA) hs hi hx
  refine ⟨hint, hval.trans ?_⟩
  rw [M.weighted_value v]
  simp only [ξ, ha, hb]

end SectionConjecture.LogBound.PlaneAnchor.Arc.Chart

namespace SectionConjecture.LogBound.PlaneAnchor.Arc.Chain

open Metric MvPolynomial Set MeasureTheory
open scoped unitInterval

/-- Sum the reference chords along an entire exterior chain. The time
map into the return interval need only be continuous. On each piece
its image covers the interval between the two cut times. -/
theorem weighted_integral
    {B J : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype J]
    {F : B × ℂ × ℂ → ℂ} {p q : B} {A : J → B × ℂ × ℂ → ℂ} {w : B → ℂ}
    {γ : I → ℂ × ℂ} (H : Chain F A w p q γ)
    {V : Fin (H.n + 1) → B → ℂ × ℂ} (hV : H.Vertices q V)
    (v : J → ℂ) {f P Q D : MvPolynomial (Fin 2) ℂ}
    (he : ∀ x : ℂ × ℂ, F (q,x) = eval ![x.1, x.2] f)
    (hA : ∀ x : ℂ × ℂ, (∑ j, A j (q,x) * v j) =
      eval ![x.1, x.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f))
    {clock : I → ℝ} (hs : Continuous clock) {xy : ℝ → Fin 2 → ℂ}
    (hc : ContDiffOn ℝ 1 (fun t => (xy t 0, xy t 1)) (range clock))
    (hg : ∀ s, (xy (clock s) 0, xy (clock s) 1) = γ s)
    (hf : ∀ s, F (q,γ s) = 0) :
    let G := fun t => eval (xy t) P * deriv (fun u => xy u 0) t +
      eval (xy t) Q * deriv (fun u => xy u 1) t
    IntervalIntegrable G volume (clock 0) (clock 1) ∧
      (∫ t in clock 0..clock 1, G t) = ∑ j, (∑ i : Fin H.n,
        (H.pair (H.centre i)).right.value (V i.castSucc) (V i.succ) j q) * v j := by
  intro G
  let a := fun i => clock (H.cut i)
  let c := fun i : Fin H.n =>
    ∑ j, (H.pair (H.centre i)).right.value (V i.castSucc) (V i.succ) j q * v j
  have piece (i : Fin H.n) :
      IntervalIntegrable G volume (a i.castSucc) (a i.succ) ∧
        (∫ t in a i.castSucc..a i.succ, G t) = c i := by
    have cover : uIcc (a i.castSucc) (a i.succ) ⊆
        clock '' Icc (H.cut i.castSucc) (H.cut i.succ) := by
      rw [← uIcc_of_le (H.mono (Fin.castSucc_le_succ i))]
      exact intermediate_value_uIcc hs.continuousOn
    refine (H.pair (H.centre i)).right.weighted_integral v he hA
      (xy := xy) (l := a i.castSucc) (r := a i.succ)
      (a := V i.castSucc) (b := V i.succ) (hc.mono ?_) ?_ ?_
      ((hg _).trans (hV.initial i.castSucc).symm) ((hg _).trans (hV.initial i.succ).symm)
    · intro t ht
      obtain ⟨s, _, rfl⟩ := cover ht
      exact mem_range_self s
    · intro t ht
      obtain ⟨s, hs', rfl⟩ := cover ht
      rw [hg]
      exact (H.inside i s hs').2
    · intro t ht
      obtain ⟨s, _, rfl⟩ := cover (Ioo_subset_Icc_self ht)
      rw [hg]
      exact hf s
  have total := PlaneTest.integral_contributions (f := G) a c piece
  simp only [a, H.start, H.finish] at total
  refine ⟨total.1, total.2.trans ?_⟩
  simp only [c, Finset.sum_mul]
  rw [Finset.sum_comm]

end SectionConjecture.LogBound.PlaneAnchor.Arc.Chain
