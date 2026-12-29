import SectionConjecture.LogBound.TateSeeds.CMVisits
import SectionConjecture.LogBound.TraceCharts.EtaleLift
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogSectors

/-!
# The full scalar frame on all logarithmic lifts of a fixed centre

Trmark 188–220, 370–395. Fix one tangential marking and an embedding
of the centre. A single formal sheet then reads the full integral
frame at every convergent point of the logarithmic sector, with its
specified root. The argument uses both ends of the annulus since the
frame functions may have poles at zero. No estimate beyond the two
given radii is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel HodgeBounds Transport PeriodCalibration MarkedCharts
open VolumeComparison Puiseux MovingGates MarkedSystems Matrix
open scoped Grid Alphabet Classical

namespace ScalarFrame

variable {σ : qbar →+* ℂ} {a b z : ℂ}

/-- Logarithm of the root. The line itself is at logarithm `e * z`. -/
def arg (z : ℂ) : Unit → ℂ := fun _ => MarkedSystems.Puiseux.q z

private theorem between_norms (hab : b.im ≤ a.im) (hz : z ∈ segment ℝ a b) :
    ‖arg a ()‖ ≤ ‖arg z ()‖ ∧ ‖arg z ()‖ ≤ ‖arg b ()‖ := by
  obtain ⟨u, v, hu, hv, sum, rfl⟩ := hz
  have lo : b.im ≤ u * a.im + v * b.im := by
    nlinarith only [mul_le_mul_of_nonneg_left hab hu, congrArg (· * b.im) sum]
  have hi : u * a.im + v * b.im ≤ a.im := by
    nlinarith only [mul_le_mul_of_nonneg_left hab hv, congrArg (· * a.im) sum]
  simp only [arg, MarkedSystems.Puiseux.norm_q, Real.exp_le_exp, Complex.add_im,
    Complex.smul_im, smul_eq_mul]
  have neg : -2 * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) Real.pi_pos.le
  exact ⟨mul_le_mul_of_nonpos_left hi neg, mul_le_mul_of_nonpos_left lo neg⟩

private theorem term_bound (σ : qbar →+* ℂ) (f : Puiseux Unit qbar)
    (hab : b.im ≤ a.im) (hz : z ∈ segment ℝ a b) (i : Unit → ℤ) :
    ‖term σ (arg z) f i‖ ≤ ‖term σ (arg a) f i‖ + ‖term σ (arg b) f i‖ := by
  obtain ⟨lo, hi⟩ := between_norms hab hz
  by_cases pos : 0 ≤ i ()
  · refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le pos
    simp only [term, mon, Fintype.prod_unique, hm, zpow_natCast, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi m) (norm_nonneg _)
  · refine le_trans ?_ (le_add_of_nonneg_right (norm_nonneg _))
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr (not_le.mp pos).le)
    have neg : i () = -(m : ℤ) := neg_eq_iff_eq_neg.mp hm
    simp only [term, mon, Fintype.prod_unique, neg, _root_.zpow_neg, zpow_natCast,
      norm_mul, norm_inv, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos (norm_pos_iff.mpr (MarkedSystems.Puiseux.q_ne a)) m)
        (pow_le_pow_left₀ (norm_nonneg _) lo m)) (norm_nonneg _)

private theorem on_segment {f : Puiseux Unit qbar} (hab : b.im ≤ a.im)
    (ha : Absolute σ (arg a) f) (hb : Absolute σ (arg b) f) :
    (∀ z ∈ segment ℝ a b, Absolute σ (arg z) f) ∧
      ContinuousOn (fun z => eval σ (arg z) f) (segment ℝ a b) := by
  have bound := ha.summable.add hb.summable
  constructor
  · intro z hz
    exact ⟨fun _ _ _ h => (MarkedSystems.Puiseux.q_ne z h).elim,
      bound.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound σ f hab hz)⟩
  · unfold eval
    refine continuousOn_tsum (fun i => ?_) bound fun i z hz => term_bound σ f hab hz i
    simp only [term, mon, Fintype.prod_unique, arg]
    exact (continuous_const.mul (MarkedSystems.Puiseux.continuous_q.zpow₀ _
      fun t => Or.inl (MarkedSystems.Puiseux.q_ne t))).continuousOn

variable {w : CuspRoute Unit}

def Converges (w : CuspRoute Unit) (σ : qbar →+* ℂ) (z : ℂ) : Prop :=
  ∀ f, Absolute σ (arg z) (w.fibre 0 f)

private def sample (h : Converges w σ z) : w.M.F.A →+* ℂ :=
  (evalRingHom σ (arg z)).comp ((w.fibre 0).codRestrict (absoluteRing σ (arg z)) h)

private theorem start_mixed (st : w.Stops) : w.M.IsMixed w.U (w.γ 0).1 := by
  have hv : IsVertex w.M w.U w.S.c Polynomial.X (w.γ 0).1 :=
    (congrArg₂ (fun c p => IsVertex w.M w.U c p (w.γ 0).1) st.start st.arc).mp (w.γ 0).2
  rwa [isVertex_iff_isMixed] at hv

private theorem sample_base (h : Converges w σ z) (f : w.S.A) :
    sample h (Jet.origin w.S.C w.M.F f) = σ (w.M.q f) := by
  change eval σ (arg z) ((TateSeeds.fibre w.U).run ((w.γ 0).1
    (algebraMap w.S.C.B w.M.F.A (algebraMap w.S.A w.S.C.B f)))) = _
  rw [(w.γ 0).2.base, TateSeeds.fibre_base, eval_C]

private theorem sample_coord (st : w.Stops) (h : Converges w σ z) :
    sample h (Jet.coord w.S.C w.M.F) =
      σ (w.M.q w.S.c) + MarkedSystems.Puiseux.q (z * w.M.e.val) := by
  let s := TateSeeds.fibre w.U
  let i := pin (rootOrders w.M w.U) none 1
  have keep : (none : w.U.Var) ∉ s.moved := by simp [s]
  have hz (j : w.U.Var) (hj : j ∈ s.moved) : i j = 0 := by
    have ne : j ≠ none := fun e => keep (e ▸ hj)
    simp [i, pin, ne]
  have exponent : s.rename i () = (w.M.e.val : ℤ) := by
    change s.rename i (s.ι none) = _
    rw [s.rename_ι keep]
    simp [i, pin, rootOrders]
  have nz (j : Unit) : arg z j ≠ 0 := MarkedSystems.Puiseux.q_ne z
  change eval σ (arg z) (s.run ((w.γ 0).1 (algebraMap w.S.C.B w.M.F.A w.S.C.w))) = _
  rw [(start_mixed st).line, zRoot_pow_eq, pinJ_none_eq, s.run_add, s.run_single_kept hz,
    show s.run (w.U.baseSeries w.M.q w.S.c) = _ from TateSeeds.fibre_base w.U w.M.q w.S.c,
    eval_add (absolute_C _) (absolute_single (z := arg z) _ fun j h0 => (nz j h0).elim),
    eval_C, eval_single, map_one, one_mul, mon, Fintype.prod_unique]
  change _ + (arg z () ^ s.rename i ()) = _
  rw [exponent, zpow_natCast, MarkedSystems.Puiseux.q_mul_nat, arg]

variable {L : TensorBand} {H : Hall} {C : Cage H}
    {X : ArithmeticSystem 2 C.W L.n} {I : X.Integral}
    (F : ArithmeticSystem.TorsorFrame I) {n : ℕ}
    (level : TableLevel w.M C (F.T n)) (T : C.TangentialMarking) (x : H.Mark)
    (st : w.Stops)
    (base : (H.loc x).toRingHom.comp level.base.toRingHom = σ.comp w.M.q)
    (cusp : level.base w.S.c = 0)

private def frameAt (z : ℂ) : w.M.F.A →+* ℂ :=
  (F.frame n (T.atZ x (z * w.M.e.val))).toRingHom.comp level.read.toRingHom

include st base cusp in
private theorem same_line (h : Converges w σ z) (good : C.Good x (z * w.M.e.val)) :
    (sample h).comp (algebraMap w.S.C.B w.M.F.A) =
      (frameAt (L := L) (w := w) F level T x z).comp (algebraMap w.S.C.B w.M.F.A) := by
  let v := F.frame n (T.atZ x (z * w.M.e.val))
  have face (r : w.S.A) : H.loc x (level.base r) = σ (w.M.q r) :=
    RingHom.congr_fun base r
  apply w.S.C.hom_ext
  · intro r
    change sample h (Jet.origin w.S.C w.M.F r) = v (level.read (Jet.origin w.S.C w.M.F r))
    rw [sample_base, level.origin, ← face]
    exact ((v.commutes _).trans (DFunLike.congr_fun (T.base _ _ good) (level.base r))).symm
  · change sample h (Jet.coord w.S.C w.M.F) = v (level.read (Jet.coord w.S.C w.M.F))
    rw [sample_coord st, ← face, cusp, map_zero, zero_add, level.axis]
    exact ((v.commutes _).trans (T.w _ _ good)).symm

include st base cusp in
private theorem same_shift (hab : b.im ≤ a.im)
    (ha : Converges w σ a) (hb : Converges w σ b)
    (good : C.Good x (b * w.M.e.val)) (g : w.M.G) :
    w.M.F.push g (sample ha) = frameAt (L := L) (w := w) F level T x a ↔
      w.M.F.push g (sample hb) = frameAt (L := L) (w := w) F level T x b := by
  let K := segment ℝ a b
  let v := frameAt (L := L) (w := w) F level T x
  have conv (z) (hz : z ∈ K) : Converges w σ z :=
    fun f => (on_segment hab (ha f) (hb f)).1 z hz
  have ok (z) (hz : z ∈ K) : C.Good x (z * w.M.e.val) := by
    rw [Cage.Good, MarkedSystems.Puiseux.q_mul_nat, norm_pow] at good ⊢
    exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) (between_norms hab hz).2 _) good
  let u (z : ℂ) := if hz : z ∈ K then w.M.F.push g (sample (conv z hz)) else v z
  have hu (z) (hz : z ∈ K) : u z = w.M.F.push g (sample (conv z hz)) :=
    dif_pos hz
  have uc (f) : ContinuousOn (fun z => u z f) K := by
    let r := w.M.F.act g⁻¹ f
    refine (on_segment hab (ha r) (hb r)).2.congr fun z hz => ?_
    rw [hu z hz]
    rfl
  have mark : ContinuousOn (fun z => T.atZ x (z * w.M.e.val)) K :=
    T.continuous.comp (f := fun z : ℂ => (x, z * (w.M.e.val : ℂ)))
      (by fun_prop) (fun z hz => ok z hz)
  have vc (f) : ContinuousOn (fun z => v z f) K :=
    (F.continuous_frame n (level.read f)).comp_continuousOn mark
  have line (z) (hz : z ∈ K) (r : w.S.C.B) :
      u z (algebraMap w.S.C.B w.M.F.A r) = v z (algebraMap w.S.C.B w.M.F.A r) := by
    rw [hu z hz, Torsor.push_apply, AlgEquiv.commutes]
    exact RingHom.congr_fun
      (same_line (L := L) (w := w) F level T x st base cusp (conv z hz) (ok z hz)) r
  have extend {z} (hz : z ∈ K) (e : u z = v z) : Set.EqOn u v K :=
    TraceCharts.EtaleLift.eqOn_of_isPreconnected (P := w.S.C.B)
      (convex_segment a b).isPreconnected uc vc line hz e
  have left : a ∈ K := left_mem_segment ℝ a b
  have right : b ∈ K := right_mem_segment ℝ a b
  have key : u a = v a ↔ u b = v b :=
    ⟨fun e => extend left e right, fun e => extend right e left⟩
  rw [hu a left, hu b right] at key
  exact key

include st base cusp in
/-- Nominate one full sheet before choosing the pitch, radius and angle.
The matching centre is fixed. The actual logarithm, including its
integer turn, determines the marking on the cage. -/
theorem exists_ticket :
    ∃ ticket : w.M.MixedMarking w.U,
      ∀ τ : ℂ, C.Good x τ → Converges w σ (τ / w.M.e.val) →
      ∀ f, eval σ (arg (τ / w.M.e.val)) ((TateSeeds.fibre w.U).run (ticket.1 f)) =
        F.frame n (T.atZ x τ) (level.read f) := by
  let v := frameAt (L := L) (w := w) F level T x
  have one : ∃ g : w.M.G, ∀ z, C.Good x (z * w.M.e.val) → ∀ h : Converges w σ z,
      w.M.F.push g (sample h) = v z := by
    by_cases live : ∃ z, C.Good x (z * w.M.e.val) ∧ Converges w σ z
    · obtain ⟨z, good, h⟩ := live
      have := CompositeHeights.countable_cage w.S.C
      obtain ⟨g, hg, -⟩ := w.M.F.unique_push (sample h) (v z)
        (same_line (L := L) (w := w) F level T x st base cusp h good)
      refine ⟨g, fun y ok hy => ?_⟩
      rcases le_total y.im z.im with le | le
      · exact (same_shift (L := L) (w := w) F level T x st base cusp le h hy ok g).mp hg
      · exact (same_shift (L := L) (w := w) F level T x st base cusp le hy h good g).mpr hg
    · exact ⟨1, fun z ok h => (live ⟨z, ok, h⟩).elim⟩
  obtain ⟨g, h⟩ := one
  have mixed : w.M.IsMixed w.U (w.M.F.push g (w.γ 0).1) := by
    constructor
    · intro r
      rw [Torsor.push_apply, AlgEquiv.commutes, (start_mixed st).base]
    · rw [Torsor.push_apply, AlgEquiv.commutes, (start_mixed st).line]
  refine ⟨⟨_, mixed⟩, ?_⟩
  intro τ ok wet f
  have ne : (w.M.e.val : ℂ) ≠ 0 := by exact_mod_cast w.M.e.pos.ne'
  have endpt : τ / w.M.e.val * w.M.e.val = τ := div_mul_cancel₀ _ ne
  have hit := h (τ / w.M.e.val) (by rw [endpt]; exact ok) wet
  unfold v frameAt at hit
  rw [endpt] at hit
  exact RingHom.congr_fun hit f

end ScalarFrame
end SectionConjecture.LogBound.SeedEstimates.CuspRoute
end
