import SectionConjecture.LogBound.PlaneAnchor.ArcOrigin
import SectionConjecture.LogBound.PlaneAnchor.DiscFinitePart
import SectionConjecture.LogBound.PlaneAnchor.NodeFinitePart
import SectionConjecture.LogBound.PlaneAnchor.SmoothCoordinates

/-!
# A regular leg of a finite return

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. The marked ray
varies only the time coordinate. Keep the numerators on that axis and
use the same endpoint sections as on the neighbouring legs. All the
cuts, the two expansions and the weighted integral then belong to
one regular chain.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open MvPolynomial Set MeasureTheory Filter Topology
open scoped unitInterval

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Node.Pencil S G} {p : S} {o : ℂ × ℂ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {f P Q D : MvPolynomial (Fin 2) ℂ}

local notation "base₀" => (p, (0 : G), (0 : ℂ))

/-- Forget the auxiliary parameters of the numerators. The values
on the actual ray are unchanged, for all times and all affine points. -/
def fixedNumerators (p : S) (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ)
    (j : J) (y : (S × G × ℂ) × ℂ × ℂ) : ℂ :=
  B j ((p, 0, y.1.2.2), y.2)

omit [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedSpace ℂ G] in
/-- The restriction preserves the actual numerators on the ray. -/
theorem fixedNumerators_time (j : J) (t : ℂ) (z : ℂ × ℂ) :
    fixedNumerators p B j ((p, 0, t), z) = B j ((p, 0, t), z) := rfl

private theorem fixed_analytic {j : J} {z : ℂ × ℂ}
    (h : AnalyticAt ℂ (B j) (base₀, z)) :
    AnalyticAt ℂ (fixedNumerators p B j) (base₀, z) := by
  have htime : AnalyticAt ℂ (fun y : (S × G × ℂ) × ℂ × ℂ => y.1.2.2) (base₀, z) :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have restrict : AnalyticAt ℂ
      (fun y : (S × G × ℂ) × ℂ × ℂ => ((p, (0 : G), y.1.2.2), y.2)) (base₀, z) :=
    (analyticAt_const.prod (analyticAt_const.prod htime)).prod analyticAt_snd
  exact h.comp_of_eq restrict rfl

/-- The regularity tests hold throughout one disc. Smaller subdivisions
used to measure an arc may use their own projections. -/
structure ExteriorChoice (F : Node.Pencil S G) (p : S) (o : ℂ × ℂ)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) where
  proj : ℂ × ℂ →L[ℂ] ℂ
  chart : Chart F.equation B (fun y => y.2.2) (p, 0, 0) o proj
  regular : ∀ z ∈ chart.window.domain, fderiv ℂ (fun x => F.central (p,x)) z ≠ 0
  analytic : ∀ z ∈ chart.window.domain, AnalyticAt ℂ F.equation ((p, 0, 0), z)
  numerator : ∀ z ∈ chart.window.domain, ∀ j, AnalyticAt ℂ (B j) ((p, 0, 0), z)

namespace ExteriorChoice

variable (M : ExteriorChoice F p o B)

/-- The open test for subordination uses only the original coordinates. -/
def O : Set (ℂ × ℂ) := M.chart.window.domain

theorem isOpen : IsOpen M.O := M.chart.window.isOpen

theorem centre : o ∈ M.O := M.chart.window.mem

/-- The same disc joins every ordered pair of central points it contains. -/
theorem chord (x y : F.fibre base₀) (hx : x.val ∈ M.O) (hy : y.val ∈ M.O) :
    ∃ γ : Path x y, ∀ t, (γ t).val ∈ M.O :=
  ⟨M.chart.window.chord (x := x) (y := y) M.chart.window.initial hx hy,
    M.chart.window.chord_mem (x := x) (y := y) M.chart.window.initial hx hy⟩

end ExteriorChoice

section

variable [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]

set_option maxHeartbeats 400000 in
/-- At an ordinary central point choose one regular disc before specifying
the endpoints or the parameter interval. -/
theorem exterior_choice [Finite J] (hz : F.central (p,o) = 0)
    (hn : fderiv ℂ (fun z => F.central (p,z)) o ≠ 0)
    (hf : AnalyticAt ℂ F.equation (base₀, o))
    (hB : ∀ j, AnalyticAt ℂ (B j) (base₀, o)) :
    Nonempty (ExteriorChoice F p o B) := by
  have h := smoothAt_face (B := B) hz hn hf hB
  have ht : AnalyticAt ℂ (fun z : ℂ × ℂ => (base₀, z)) o :=
    analyticAt_const.prod analyticAt_id
  have hc : AnalyticAt ℂ (fun z => F.central (p,z)) o := by
    have e : (fun z => F.central (p,z)) = F.equation ∘ (fun z => (base₀, z)) :=
      funext fun z => (F.equation_face p 0 z).symm
    rw [e]
    exact hf.comp_of_eq ht rfl
  have ok : ∀ᶠ z in 𝓝 o, fderiv ℂ (fun x => F.central (p,x)) z ≠ 0 ∧
      AnalyticAt ℂ F.equation (base₀, z) ∧ ∀ j, AnalyticAt ℂ (B j) (base₀, z) :=
    (hc.fderiv.continuousAt.eventually_ne hn).and
      (ht.continuousAt.tendsto.eventually (hf.eventually_analyticAt.and
        (eventually_all.mpr fun j => (hB j).eventually_analyticAt)))
  obtain ⟨s, hs, good⟩ := Metric.eventually_nhds_iff_ball.mp ok
  obtain ⟨k, _, hk⟩ := common_projection
    (fun _ : Unit => fderiv ℂ F.equation (base₀, o) (0,0,1))
    (fun _ : Unit => fderiv ℂ F.equation (base₀, o) (0,1,0)) (fun _ => h.regular)
  have hd : det k F.equation (base₀, o) ≠ 0 := hk ()
  obtain ⟨L⟩ := local_disc hf h.zero hd
  obtain ⟨A⟩ := L.family (fun y => y.2.2) hf hd hB
  obtain ⟨W, hr, sub⟩ := L.window hf hd A.pos Metric.isOpen_ball (Metric.mem_ball_self hs)
  exact ⟨⟨k, ⟨L, A, W, hr⟩, fun z h => (good z (sub h.1)).1,
    fun z h => (good z (sub h.1)).2.1, fun z h => (good z (sub h.1)).2.2⟩⟩

/-- The same continuation can serve on either incident regular leg. -/
theorem ExteriorChoice.endpoint (M : ExteriorChoice F p o B)
    {z : ℂ × ℂ} (hz : z ∈ M.O) (he : F.central (p,z) = 0) :
    ∃ a : Endpoint F p 0, a.moving base₀ = z ∧ a.reference base₀ = z :=
  arc_origin he (M.regular z hz) (M.analytic z hz) (M.analytic z hz)

end

/-- Retain the original continuous arc and both vertex systems. In
particular the moving vertices can be used for the affine clock. -/
structure ExteriorChain (F : Node.Pencil S G) (p : S)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) (γ : I → ℂ × ℂ)
    (a b : Endpoint F p 0) where
  start : a.moving (p, 0, 0) = γ 0
  finish : b.moving (p, 0, 0) = γ 1
  chain : Chain F.equation (fixedNumerators p B) (fun y => y.2.2) (p,0,0) (p,0,0) γ
  vertices : chain.PairedVertices a b

namespace ExteriorChain

variable {γ : I → ℂ × ℂ} {a b : Endpoint F p 0} (L : ExteriorChain F p B γ a b)

/-- Take the time coordinate after choosing all the moving vertices. -/
def block : PeriodBlock J (0 : ℂ) id (0 : ℂ) := L.vertices.block.timeSlice

theorem positive : 0 < L.block.size := L.vertices.positive

end ExteriorChain

/-- The original clock, including repeated or reversed cuts. -/
def legTime (l r : ℝ) (s : I) : ℝ := AffineMap.lineMap l r (s : ℝ)

theorem continuous_legTime (l r : ℝ) : Continuous (legTime l r) :=
  AffineMap.lineMap_continuous.comp continuous_subtype_val

theorem legTime_start (l r : ℝ) : legTime l r 0 = l :=
  AffineMap.lineMap_apply_zero _ _

theorem legTime_finish (l r : ℝ) : legTime l r 1 = r :=
  AffineMap.lineMap_apply_one _ _

theorem legTime_mem (l r : ℝ) (t : I) : legTime l r t ∈ uIcc l r := by
  rw [← segment_eq_uIcc]
  exact lineMap_mem_segment ℝ l r t.property

variable [FiniteDimensional ℂ S] [FiniteDimensional ℂ G] [Fintype J]

set_option maxHeartbeats 400000 in
/-- Measure any regular subarc. The ends can be prescribed in advance,
for example by seam sections from the two adjacent nodal boxes. -/
theorem exterior_leg {l r : ℝ} {xy : ℝ → Fin 2 → ℂ}
    (he : ∀ z : ℂ × ℂ, F.central (p,z) = eval ![z.1, z.2] f)
    (hb : ∀ z : ℂ × ℂ, (∑ j, B j (base₀, z) * w j) =
      eval ![z.1, z.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f))
    (a b : Endpoint F p 0) :
    let z := fun t => (xy t 0, xy t 1)
    ContDiffOn ℝ 1 z (uIcc l r) →
    (∀ t ∈ uIcc l r, F.central (p, z t) = 0) →
    (∀ t ∈ uIcc l r, fderiv ℂ (fun x => F.central (p,x)) (z t) ≠ 0) →
    (∀ t ∈ uIcc l r, AnalyticAt ℂ F.equation (base₀, z t)) →
    (∀ t ∈ uIcc l r, ∀ j, AnalyticAt ℂ (B j) (base₀, z t)) →
    a.moving base₀ = z l → b.moving base₀ = z r →
    let H := fun t => eval (xy t) P * deriv (fun s => xy s 0) t +
      eval (xy t) Q * deriv (fun s => xy s 1) t
    IntervalIntegrable H volume l r ∧
      ∃ L : ExteriorChain F p B (z ∘ legTime l r) a b,
        (fun j => L.block.total j 0) ⬝ᵥ w = ∫ t in l..r, H t := by
  intro z hc hz hn hf hB ha hb' H
  let γ := z ∘ legTime l r
  have cont : Continuous γ :=
    hc.continuousOn.comp_continuous (continuous_legTime l r) (legTime_mem l r)
  have eq (t) : F.central (p, γ t) = 0 := hz _ (legTime_mem l r t)
  have start : a.moving base₀ = γ 0 :=
    ha.trans (congrArg z (legTime_start l r)).symm
  have stop : b.moving base₀ = γ 1 :=
    hb'.trans (congrArg z (legTime_finish l r)).symm
  obtain ⟨C, V⟩ := paired_chain (B := fixedNumerators p B) cont eq
    (fun t => hn _ (legTime_mem l r t))
    (fun k hk t => by
      have h : k = 0 := hk.elim id id
      subst k
      exact hf _ (legTime_mem l r t))
    (fun k hk t j => by
      have h : k = 0 := hk.elim id id
      subst k
      exact fixed_analytic (hB _ (legTime_mem l r t) j))
    (fun _ _ => Eventually.of_forall fun _ => rfl) a b start stop
  let L : ExteriorChain F p B γ a b := ⟨start, stop, C, V⟩
  have hi : IntervalIntegrable H volume (legTime l r 0) (legTime l r 1) ∧
      (fun j => L.block.total j 0) ⬝ᵥ w =
        ∫ t in legTime l r 0..legTime l r 1, H t :=
    C.weighted_periodBlock (xy := xy) (f := f) (P := P) (Q := Q) (D := D)
      V.moving V.reference V.agree w
      (fun x => (F.equation_face p 0 x).trans (he x)) hb (continuous_legTime l r)
      (hc.mono (range_subset_iff.mpr (legTime_mem l r))) (fun _ => rfl)
      (fun t => (F.equation_face p 0 _).trans (eq t))
  rw [legTime_start, legTime_finish] at hi
  exact ⟨hi.1, L, hi.2⟩

/-- An arbitrary smooth piece in the disc has an exterior chain with the
given central endpoints and exactly its integral in the original clock. -/
theorem ExteriorChoice.leg (M : ExteriorChoice F p o B)
    (he : ∀ z : ℂ × ℂ, F.central (p,z) = eval ![z.1, z.2] f)
    (hb : ∀ z : ℂ × ℂ, (∑ j, B j (base₀, z) * w j) =
      eval ![z.1, z.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f))
    {l r : ℝ} {xy : ℝ → Fin 2 → ℂ} :
    let z := fun t => (xy t 0, xy t 1)
    ContDiffOn ℝ 1 z (uIcc l r) → MapsTo z (uIcc l r) M.O →
    (∀ t ∈ uIcc l r, F.central (p, z t) = 0) →
    let H := fun t => eval (xy t) P * deriv (fun s => xy s 0) t +
      eval (xy t) Q * deriv (fun s => xy s 1) t
    IntervalIntegrable H volume l r ∧
      ∃ (a b : Endpoint F p 0) (L : ExteriorChain F p B (z ∘ legTime l r) a b),
        a.moving base₀ = z l ∧ b.moving base₀ = z r ∧
          (fun j => L.block.total j 0) ⬝ᵥ w = ∫ t in l..r, H t := by
  intro z hc hm hz H
  obtain ⟨a, ha, _⟩ := M.endpoint (hm left_mem_uIcc) (hz _ left_mem_uIcc)
  obtain ⟨b, hb', _⟩ := M.endpoint (hm right_mem_uIcc) (hz _ right_mem_uIcc)
  obtain ⟨hi, L, read⟩ := exterior_leg (l := l) (r := r) (xy := xy) he hb a b hc hz
    (fun _ ht => M.regular _ (hm ht)) (fun _ ht => M.analytic _ (hm ht))
    (fun _ ht => M.numerator _ (hm ht)) ha hb'
  exact ⟨hi, a, b, L, ha, hb', read⟩

set_option maxHeartbeats 400000 in
/-- With only two central points specified, use the straight chord of the
chosen projection. The affine path, the analytic coordinates used in
the integral and both sets of marked vertices have the same ends. -/
theorem ExteriorChoice.chord_leg (M : ExteriorChoice F p o B)
    (he : ∀ z : ℂ × ℂ, F.central (p,z) = eval ![z.1, z.2] f)
    (hb : ∀ z : ℂ × ℂ, (∑ j, B j (base₀, z) * w j) =
      eval ![z.1, z.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f))
    (x y : F.fibre base₀) (hx : x.val ∈ M.O) (hy : y.val ∈ M.O) :
    let z := fun t => M.chart.disc.xy (base₀, segmentCoord (M.proj x.val) (M.proj y.val) t)
    let xy := fun t => ![(z t).1, (z t).2]
    let H := fun t => eval (xy t) P * deriv (fun s => xy s 0) t +
      eval (xy t) Q * deriv (fun s => xy s 1) t
    IntervalIntegrable H volume 0 1 ∧ ∃ (γ : Path x y) (a b : Endpoint F p 0)
      (L : ExteriorChain F p B (z ∘ legTime 0 1) a b),
      (∀ t : I, (γ t).val = z t) ∧ a.moving base₀ = x.val ∧ b.moving base₀ = y.val ∧
        (fun j => L.block.total j 0) ⬝ᵥ w = ∫ t in (0 : ℝ)..1, H t := by
  intro z xy H
  let W := M.chart.window
  let γ : Path x y := W.chord (x := x) (y := y) W.initial hx hy
  have hz (t : I) : (γ t).val = z t := rfl
  have hxy (t : ℝ) : (xy t 0, xy t 1) = z t := rfl
  have hreg : AnalyticOnNhd ℝ z (Icc 0 1) := by
    intro t ht
    exact Clock.chord (a := M.proj x.val) (d := M.proj y.val)
      (W.chord_regular (x := x) (y := y) W.initial hx hy ⟨t, ht⟩).disc
  have hc : ContDiffOn ℝ 1 z (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hreg.contDiffOn_of_completeSpace
  have hm : MapsTo z (uIcc 0 1) M.O := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => W.chord_mem (x := x) (y := y) W.initial hx hy ⟨t, ht⟩
  have hf : ∀ t ∈ uIcc 0 1, F.central (p, z t) = 0 := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact (F.equation_face p 0 _).symm.trans (γ ⟨t, ht⟩).property
  obtain ⟨hi, a, b, L, ha, hb', value⟩ :=
    M.leg (xy := xy) (l := 0) (r := 1) he hb hc hm hf
  exact ⟨hi, γ, a, b, L, hz,
    ha.trans ((hxy 0).trans (congrArg Subtype.val γ.source)),
    hb'.trans ((hxy 1).trans (congrArg Subtype.val γ.target)), value⟩

end SectionConjecture.LogBound.PlaneAnchor.Arc
