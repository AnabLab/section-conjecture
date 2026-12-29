import SectionConjecture.LogBound.PlaneAnchor.SharedRealization
import SectionConjecture.LogBound.PlaneAnchor.ReadingOrigin

/-!
# Simultaneous realizations for a moving pencil and its reference

Choose the chart domains, a common radius and the two families of splits
before choosing cuts. The axis primitives of these independently chosen
splits agree after subtracting their values at the node. For each pair of
cuts the readings agree on the face and realize the periods on every sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

/-- Setting one cut and the logarithmic increment to zero recovers a primitive
on the other axis with its additive constant removed. -/
theorem Split.normalized_axes {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : (ι → ℂ) × ℂ × ℂ → ℂ} {f' : (κ → ℂ) × ℂ × ℂ → ℂ}
    (D : Split f) (D' : Split f')
    (h : ∀ᶠ z : ℂ × ℂ in 𝓝 0, f (0, z) = f' (0, z))
    {z : ℂ} (hz : ‖z‖ < min D.r D'.r) :
    D.Q (0, z, 0) - D.Q (0, 0, 0) = D'.Q (0, z, 0) - D'.Q (0, 0, 0) ∧
    D.Q (0, 0, z) - D.Q (0, 0, 0) = D'.Q (0, 0, z) - D'.Q (0, 0, 0) := by
  have h0 : ‖(0 : ℂ)‖ < min D.r D'.r := by simpa using lt_min D.pos D'.pos
  have hp : ‖(0 : ι → ℂ)‖ < D.r := by simpa using D.pos
  have hp' : ‖(0 : κ → ℂ)‖ < D'.r := by simpa using D'.pos
  have eq (a b : ℂ) (ha : ‖a‖ < min D.r D'.r) (hb : ‖b‖ < min D.r D'.r) :
      D.Q (0, 0, b) - D.Q (0, a, 0) = D'.Q (0, 0, b) - D'.Q (0, a, 0) := by
    apply sub_eq_zero.mp
    simpa only [Split.finitePart_zero, sub_self, zero_mul, zero_add] using
      (D.face_of_germ D' hp hp' ha hb h 0 0).1
  exact ⟨by simpa only [neg_sub] using congrArg Neg.neg (eq z 0 hz h0), eq 0 z h0 hz⟩

variable {S G E J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S} {a : E → S → ℂ × ℂ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}

/-- A compact base for the cut rims and a single germ realizing all the readings. -/
structure CutReading (F : Pencil S G) (C : E → Chart S G) (p : S) (k : G)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) (W : Chart.SeamWindow F C p k)
    (r : ℝ) (u v c : E → ℂ) where
  K : Set (S × G × ℂ)
  nhds : K ∈ 𝓝 (p, k, (0 : ℂ))
  cuts : Chart.Cuts F C W.U K W.radius u v
  read : ∀ e, Reading (C e) p k B (u e) (v e) (c e)
  valid : ∀ᶠ y in 𝓝 (p, k, (0 : ℂ)), y ∈ K ∧ (∀ e, (C e).Box F y Set.univ r) ∧
    ∀ τ, Complex.exp (spin * τ) = y.2.2 → ∀ e, Nonempty ((read e).Realization F y τ)

variable [Finite E] [Fintype J] [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]

/-- Common cuts can be prescribed after fixing the charts and their primitive
expansions. The reference split evaluates the moving finite part at the node. -/
theorem Charts.paired_readings (A : ∀ e, Charts F p (a e)) (hf : ∀ e, F.Nodal p (a e))
    (hi : Function.Injective fun e => a e p) (g : G)
    (hb : ∀ e k j, AnalyticAt ℂ (B j) ((p, k, 0), a e p))
    (he : ∀ e j, ∀ᶠ t in 𝓝 ((p, g), a e p),
      B j ((t.1.1, t.1.2, 0), t.2) = B j ((t.1.1, 0, 0), t.2)) :
    ∃ r : ℝ, 0 < r ∧
      ∃ (W : Chart.SeamWindow F (fun e => (A e).chart g) p g)
        (W₀ : Chart.SeamWindow F (fun e => (A e).chart 0) p 0)
        (D : ReadingWindow F (fun e => (A e).chart g) p g B r)
        (D₀ : ReadingWindow F (fun e => (A e).chart 0) p 0 B r),
        r < W.radius ∧ r < W₀.radius ∧
        (∀ e j (z : ℂ), ‖z‖ < r →
          (D.split e j).Q (0, z, 0) - (D.split e j).Q (0, 0, 0) =
            (D₀.split e j).Q (0, z, 0) - (D₀.split e j).Q (0, 0, 0) ∧
          (D.split e j).Q (0, 0, z) - (D.split e j).Q (0, 0, 0) =
            (D₀.split e j).Q (0, 0, z) - (D₀.split e j).Q (0, 0, 0)) ∧
        ∀ u v : E → ℂ, (∀ e, u e ≠ 0) → (∀ e, v e ≠ 0) →
          (∀ e, ‖u e‖ < r) → (∀ e, ‖v e‖ < r) →
          ∃ c : E → ℂ, (∀ e, Complex.exp (c e) = -F.first (p, a e p) / (u e * v e)) ∧
            ∃ (L : CutReading F (fun e => (A e).chart g) p g B W r u v c)
              (L₀ : CutReading F (fun e => (A e).chart 0) p 0 B W₀ r u v c),
              (∀ᶠ t in 𝓝 (p, g), ∀ e,
                (L.read e).log (t.1, t.2, 0) = (L₀.read e).log (t.1, 0, 0) ∧
                ∀ j, (L.read e).finitePart j (t.1, t.2, 0) = (L₀.read e).finitePart j (t.1, 0, 0) ∧
                  (L.read e).slope j (t.1, t.2, 0) = (L₀.read e).slope j (t.1, 0, 0)) ∧
              ∀ e j, (L.read e).finitePart j (p, g, 0) =
                  (D₀.split e j).finitePart 0 (u e) (v e) 0 (c e) ∧
                (L.read e).slope j (p, g, 0) =
                  spin * ((A e).chart 0).density (B j) ((p, 0, 0), 0) := by
  obtain ⟨t, W, W₀, ht, ht₁, ht₀, pair⟩ := Charts.shared_window (B := B) A hi g hb he
  have h (k : G) := Charts.eventually_readingWindow (B := B) A hf k (fun e => hb e k)
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < t := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrt, ⟨D⟩, ⟨D₀⟩⟩ := (pos.and (small.and ((h g).and (h 0)))).exists
  refine ⟨r, hr, W, W₀, D, D₀, hrt.trans ht₁, hrt.trans ht₀, ?_, ?_⟩
  · intro e j z hz
    refine (D.split e j).normalized_axes (D₀.split e j) ?_
      (lt_min (hz.trans (D.bound e j)) (hz.trans (D₀.bound e j)))
    have ht' : Tendsto (fun z : ℂ × ℂ => ((p, g), z)) (𝓝 0) (𝓝 ((p, g), 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    simpa only [pulled, map_zero, add_zero] using
      ht'.eventually ((A e).density_face (B := B j) g (he e j))
  intro u v hu hv bu bv
  obtain ⟨K, hK, K₀, hK₀, H, H₀, read⟩ :=
    pair u v hu hv (fun e => (bu e).trans hrt) (fun e => (bv e).trans hrt)
  let c (e : E) := Complex.log (-F.first (p, a e p) / (u e * v e))
  have hc : ∀ e, Complex.exp (c e) = -F.first (p, a e p) / (u e * v e) := fun e =>
    Complex.exp_log (div_ne_zero (neg_ne_zero.mpr (hf e).smooths) (mul_ne_zero (hu e) (hv e)))
  obtain ⟨R, R₀, agree⟩ := read c hc
  refine ⟨c, hc, ⟨K, hK, H, R, ?_⟩, ⟨K₀, hK₀, H₀, R₀, ?_⟩, agree, ?_⟩
  · exact (show ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), y ∈ K from hK).and
      (D.boxes.and (D.realize bu bv R))
  · exact (show ∀ᶠ y in 𝓝 (p, (0 : G), (0 : ℂ)), y ∈ K₀ from hK₀).and
      (D₀.boxes.and (D₀.realize bu bv R₀))
  · intro e j
    obtain ⟨ha, hb'⟩ := D₀.split_bounds bu bv e j
    obtain ⟨hval, hslope⟩ := (agree.self_of_nhds e).2 j
    exact ⟨hval.trans ((R₀ e).origin (D₀.analytic e) j (D₀.split e j) ha hb').1,
      hslope.trans ((R₀ e).waist_origin (D₀.analytic e) j (D₀.split e j) ha hb')⟩

end SectionConjecture.LogBound.PlaneAnchor.Node
