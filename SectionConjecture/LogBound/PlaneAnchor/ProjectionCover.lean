import SectionConjecture.LogBound.PlaneAnchor.VerticalLeg
import SectionConjecture.LogBound.PlaneAnchor.BranchPayment

/-!
# The paid vertical cover on one projection chart

Keep the same ordinate and the same marked parameter when making the
fibre polynomial monic. The chart only needs the reciprocal of the
single direction test in addition to growth of regular functions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial OAI.NumberTheory.Transcendence Geo
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open scoped Polynomial.Bivariate

variable {R T : Type} [CommRing R] [TopologicalSpace T]

private lemma eval_continuous (x : T → R →+* ℂ)
    (hx : ∀ a, Continuous fun t => x t a) (p : R[X]) (z : T → ℂ)
    (hz : Continuous z) : Continuous (fun t => p.eval₂ (x t) (z t)) := by
  simp only [eval₂_eq_sum, Polynomial.sum_def]
  exact continuous_finsetSum _ (fun i _ => (hx _).mul (hz.pow i))

private def readAt (x : R →+* ℂ) (z : ℂ) := (evalRingHom z).comp (mapRingHom x)

private theorem readAt_apply (x : R →+* ℂ) (z : ℂ) (p : R[X]) :
    readAt x z p = p.eval₂ x z := eval_map x z

/-- The vertical fibre at a given abscissa. -/
def normalizedSlice (l : R) (P : R[X][Y]) (x : R →+* ℂ) (z : ℂ) : ℂ[X] :=
  C (x l)⁻¹ * P.map (readAt x z)

private lemma read_continuous (x : T → R →+* ℂ)
    (hx : ∀ a, Continuous fun t => x t a) (l : R) (nl : ∀ t, x t l ≠ 0)
    (P : R[X][Y]) (z y : T → ℂ) (hz : Continuous z) (hy : Continuous y) :
    Continuous fun t => (normalizedSlice l P (x t) (z t)).eval (y t) := by
  simp only [normalizedSlice, eval_mul, eval_C, eval_map]
  apply ((hx l).inv₀ nl).mul
  refine eval_continuous _ ?_ P y hy
  intro p
  simp only [readAt_apply]
  exact eval_continuous x hx p z hz

omit [TopologicalSpace T] in
private lemma read_sa [SACoord T] (x : T → R →+* ℂ)
    (sx : ∀ a, SA Set.univ fun t => x t a) (l : R)
    (P : R[X][Y]) (z y : T → ℂ) (hz : SA Set.univ z) (hy : SA Set.univ y) :
    SA Set.univ fun t => (normalizedSlice l P (x t) (z t)).eval (y t) := by
  simp only [normalizedSlice, eval_mul, eval_C, eval_map]
  apply (sx l).inv.mul
  refine SA.eval₂ P hy ?_
  intro i
  simp only [readAt_apply]
  exact SA.eval₂ _ hz (fun _ => sx _)

theorem projection_cover [SACoord T] (d m : ℕ) (l : R) (P : R[X][Y])
    (x : T → R →+* ℂ) (cx : ∀ a, Continuous fun t => x t a)
    (sx : ∀ a, SA Set.univ fun t => x t a)
    (g : Growth T) (cost : ∀ a, g.Bound (fun t => x t a))
    (ne : ∀ t, x t (directionValue d m l P) ≠ 0)
    (pay : g.Bound (fun t => (x t (directionValue d m l P))⁻¹))
    (order : ∀ t, (ramification d (P.map (mapRingHom (x t)))).natDegree = m)
    (full : ∀ t z, ((P.map (mapRingHom (x t))).map (evalRingHom z)).natDegree = d ∧
      (C (x t l)⁻¹ * (P.map (mapRingHom (x t))).map (evalRingHom z)).Monic) :
    ∃ V : Vertical T m d, V.P = (fun u => normalizedSlice l P (x u.1) u.2) ∧
      V.D = (fun t => normalizedBranch d l P (x t)) ∧
      V.Paid g ∧ SA Set.univ V.branch ∧ SA Set.univ V.equation := by
  obtain ⟨il, coeff, inv, diff, live⟩ := normalizedBranch_bounds d m l P x cost ne pay
  dsimp only at live
  have nl := fun t => (live t).1
  have eq (t z) : normalizedSlice l P (x t) z =
      C (x t l)⁻¹ * (P.map (mapRingHom (x t))).map (evalRingHom z) := by
    rw [normalizedSlice, map_map]; rfl
  have deg (t) : (normalizedBranch d l P (x t)).natDegree = m := by
    rw [normalizedBranch, natDegree_C_mul (pow_ne_zero _ (inv_ne_zero (nl t)))]
    simpa only [ramification_map, coe_mapRingHom] using order t
  let V : Vertical T m d := {
    P := fun u => normalizedSlice l P (x u.1) u.2
    D := fun t => normalizedBranch d l P (x t)
    cont := fun y => read_continuous _ (fun a => (cx a).comp continuous_fst)
      l (fun u => nl u.1) P Prod.snd (fun _ => y) continuous_snd continuous_const
    deg := fun u => by
      rw [eq, natDegree_C_mul (inv_ne_zero (nl u.1))]
      exact (full u.1 u.2).1
    monic := fun u => by rw [eq]; exact (full u.1 u.2).2
    eval := fun u => by rw [eq]; exact normalizedBranch_eval d l P (x u.1) u.2
    order := deg
    ne := fun t h => (live t).2.1 (by rw [h, coeff_zero])
    simple := fun t => (live t).2.2 }
  refine ⟨V, rfl, rfl, ⟨fun j _ => coeff j, ?_, diff, ?_, ?_⟩, ?_, ?_⟩
  · refine inv.congr fun t => ?_
    change ((normalizedBranch d l P (x t)).coeff m)⁻¹ =
      (normalizedBranch d l P (x t)).leadingCoeff⁻¹
    rw [← deg t, coeff_natDegree]
  · intro j _
    refine ⟨(P.coeff j).support, fun i t => (x t l)⁻¹ * x t ((P.coeff j).coeff i),
      fun i _ => il.mul (cost _), ?_⟩
    intro t z
    change (normalizedSlice l P (x t) z).coeff j = _
    simp only [normalizedSlice, coeff_C_mul, coeff_map, readAt_apply, eval₂_eq_sum,
      Polynomial.sum_def, Finset.mul_sum, mul_assoc]
  · have e (u : T × ℂ × ℂ) : (V.P (u.1, u.2.1)).derivative =
        normalizedSlice l P.derivative (x u.1) u.2.1 := by
      change (normalizedSlice l P (x u.1) u.2.1).derivative = _
      rw [normalizedSlice, derivative_C_mul, derivative_map]; rfl
    simp only [e]
    exact read_continuous _ (fun a => (cx a).comp continuous_fst) l
      (fun u => nl u.1) P.derivative _ _ (by fun_prop) (by fun_prop)
  · change SA Set.univ fun u : T × ℂ => (normalizedBranch d l P (x u.1)).eval u.2
    simp only [normalizedBranch, eval_mul, eval_C, eval_map]
    apply SA.mul
    · exact ((sx l).comp (by sadef : SA Set.univ (Prod.fst : T × ℂ → T))).inv.pow _
    · exact SA.eval₂ _ (by sadef) (fun _ => (sx _).comp (by sadef))
  · exact read_sa (fun u : T × ℂ × ℂ => x u.1) (fun a => (sx a).comp (by sadef))
      l P (fun u => u.2.1) (fun u => u.2.2) (by sadef) (by sadef)

end SectionConjecture.LogBound.PlaneAnchor.Comb
