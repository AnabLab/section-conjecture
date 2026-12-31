import SectionConjecture.LogBound.PlaneAnchor.CrossingChain
import SectionConjecture.LogBound.PlaneAnchor.CentredExpansions

/-!
# Local finite parts for any passage through a node

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Fix one chart,
one box and a single primitive before choosing any cuts. The original
path inside the box may visit either branch any number of times.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open MvPolynomial Set MeasureTheory Filter Topology

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [Fintype J]
    {F : Pencil S G} {a : S → ℂ × ℂ} {p : S} {C : Chart S G}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {f P Q D : MvPolynomial (Fin 2) ℂ}

/-- These data depend on the chart and the central differential, but
not on any of the paths in the subdivision. -/
structure Chart.Crossings (C : Chart S G) (F : Pencil S G) (p : S) (o : ℂ × ℂ)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) (w : J → ℂ)
    (P Q : MvPolynomial (Fin 2) ℂ) where
  primitive : C.CentralPrimitive F p 0 o B w P Q
  r : ℝ
  pos : 0 < r
  radius : r ≤ primitive.r
  box : ∀ᶠ y in 𝓝 (p, (0 : G), (0 : ℂ)), C.Box F y primitive.O r
  O : Set (ℂ × ℂ)
  isOpen : IsOpen O
  centre : o ∈ O
  sub : O ⊆ primitive.O
  inverse : ∀ z ∈ O, C.xy ((p, 0, 0), C.faceUV p 0 z) = z
  axes : ∀ z ∈ O, F.central (p, z) = 0 → z ≠ o → AxisCut r (C.faceUV p 0 z)
  face : ∀ x : ℂ × ℂ, ‖x‖ < r → ∀ᶠ t in 𝓝 (p, (0 : G)),
    C.xy ((t.1, t.2, 0), x) = C.xy ((t.1, 0, 0), x)
  read : ∀ u v : ℂ, u ≠ 0 → v ≠ 0 → ‖u‖ < r → ‖v‖ < r →
    ∃ c, Nonempty (Reading C p 0 B u v c)

set_option maxHeartbeats 400000 in
/-- Shrink a common box for all columns, the central primitive and the
local logarithms before taking the subdivision of the central path. -/
theorem Chart.At.crossings [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    (hc : C.At F p a 0) (hf : F.Nodal p a)
    (sync : ∀ᶠ t in 𝓝 ((p, (0 : G)), (0 : ℂ × ℂ)),
      C.xy ((t.1.1, t.1.2, 0), t.2) = C.xy ((t.1.1, 0, 0), t.2))
    (ha : ∀ j, AnalyticAt ℂ (B j) ((p, (0 : G), 0), a p))
    (he : ∀ z : ℂ × ℂ, F.central (p, z) = eval ![z.1, z.2] f)
    (hb : ∀ z : ℂ × ℂ, (∑ j, B j ((p, 0, 0), z) * w j) =
      eval ![z.1, z.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f)) :
    Nonempty (C.Crossings F p (a p) B w P Q) := by
  obtain ⟨d, s, hs, _, expand⟩ := centred_expansions (parameterEquiv (S × G × ℂ))
    (fun j => hc.analyticAt_density (ha j)) (w := fun y => y.2.2)
    (analyticAt_snd.comp analyticAt_snd) rfl hc.unit
  obtain ⟨M⟩ := hc.central_primitive hf (fun z => (F.equation_face p 0 z).trans (he z)) hb d
  obtain ⟨t, ht, boxes⟩ := hc.box hf M.isOpen M.centre
  obtain ⟨A, hA, U, hU, agree⟩ := mem_nhds_prod_iff.mp sync
  obtain ⟨ε, hε, small⟩ := Metric.mem_nhds_iff.mp hU
  let r := min M.r (min t (min s ε))
  have hr : 0 < r := lt_min M.pos (lt_min ht (lt_min hs hε))
  have rt : r ≤ t := (min_le_right _ _).trans (min_le_left t _)
  have bound : r ≤ min s ε := (min_le_right _ _).trans (min_le_right t _)
  have rs : r ≤ s := bound.trans (min_le_left _ _)
  obtain ⟨V, hV, h₀, _, h⟩ := hc.central_patch hr
  refine ⟨⟨M, r, hr, min_le_left _ _, ?_, V ∩ M.O, hV.inter M.isOpen,
    ⟨h₀, M.centre⟩, inter_subset_right, fun z hz => (h z hz.1).2.2.1, ?_, ?_, ?_⟩⟩
  · filter_upwards [boxes] with y b
    exact ⟨⟨fun z hz => b.inverse z (hz.trans rt), fun z hz => b.right z (hz.trans rt),
      fun z hz => b.equation z (hz.trans rt)⟩, fun z hz => b.inside z (hz.trans rt),
      fun z hz => b.regular z (hz.trans rt)⟩
  · intro z hz eq ne
    obtain ⟨hu, hv, inv, prod⟩ := h z hz.1
    refine ⟨prod.symm.trans ((F.equation_face p 0 z).trans eq), ?_, max_lt hu hv⟩
    intro zero
    rw [zero] at inv
    exact ne (inv.symm.trans hc.face.self_of_nhds.1)
  · intro x hx
    have h : ‖x‖ < ε := hx.trans_le (bound.trans (min_le_right _ _))
    filter_upwards [hA] with y hy
    exact agree (a := (y, x)) ⟨hy, small (by simpa [Metric.mem_ball] using h)⟩
  · intro u v eu ev hu hv
    let c := Complex.log (C.h (p, 0, 0) / (u * v))
    have ec : Complex.exp c = C.h (p, 0, 0) / (u * v) :=
      Complex.exp_log (div_ne_zero hc.nonzero (mul_ne_zero eu ev))
    obtain ⟨l, hl, hlc, unit, exp⟩ := expand u v (hu.trans_le rs) (hv.trans_le rs) c ec
    exact ⟨c, ⟨l, _, _, hl, hlc, unit, fun j => (exp j).1, fun j => (exp j).2⟩⟩

/-- Assign a measured chain to a given closed interval of the original
return, with its actual end coordinates and its original integral. -/
theorem Chart.Crossings.leg {o : ℂ × ℂ} (M : C.Crossings F p o B w P Q)
    {l b : ℝ} {xy : ℝ → Fin 2 → ℂ} :
    let z := fun t => (xy t 0, xy t 1)
    ContDiffOn ℝ 1 z (uIcc l b) → MapsTo z (uIcc l b) M.O →
    (∀ t ∈ uIcc l b, F.central (p, z t) = 0) → z l ≠ o → z b ≠ o →
    let H := fun t => eval (xy t) P * deriv (fun s => xy s 0) t +
      eval (xy t) Q * deriv (fun s => xy s 1) t
    IntervalIntegrable H volume l b ∧
      ∃ E, CrossingChain C p B M.r (C.faceUV p 0 (z l)) (C.faceUV p 0 (z b)) E ∧
        (fun j => E.total j 0) ⬝ᵥ w = ∫ t in l..b, H t := by
  intro z hz hm he h₀ h₁ H
  obtain ⟨E, path⟩ := CrossingChain.join M.pos M.read
    (M.axes _ (hm left_mem_uIcc) (he _ left_mem_uIcc) h₀)
    (M.axes _ (hm right_mem_uIcc) (he _ right_mem_uIcc) h₁)
  obtain ⟨hint, eq⟩ := M.primitive.integral (xy := xy) (l := l) (b := b) hz
    (fun _ h => M.sub (hm h))
    (fun t ht => (F.equation_face p 0 _).trans (he t (uIoo_subset_uIcc_self ht)))
  exact ⟨hint, E, path, (path.value M.primitive M.radius).trans eq.symm⟩

end SectionConjecture.LogBound.PlaneAnchor.Node
