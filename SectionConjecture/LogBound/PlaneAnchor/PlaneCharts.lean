import SectionConjecture.LogBound.PlaneAnchor.ChartFace
import SectionConjecture.LogBound.PlaneAnchor.PlaneTangent
import SectionConjecture.LogBound.PlaneAnchor.SmoothingUnit

/-!
# Inverting the nodal factors over all parameters

A factorization of the translated quadratic expression into two transverse
parameters determines an ambient chart. The critical value supplies the
smoothing unit. If the factor formulas use the same three coefficients in
each direction then the charts agree on the whole face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Pencil

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {g : G}

namespace Centre

variable (C : F.Centre p a g)

/-- The same formula in the three quadratic coefficients at each point. -/
def factors (b : ℂ → ℂ → ℂ → ℂ × ℂ → ℂ × ℂ)
    (t : (S × G × ℂ) × ℂ × ℂ) : ℂ × ℂ :=
  b (qa C.translate t) (qb C.translate t) (qc C.translate t) t.2

/-- Apply these factors after translating the original plane coordinates. -/
def coord (b : ℂ → ℂ → ℂ → ℂ × ℂ → ℂ × ℂ) (t : (S × G × ℂ) × ℂ × ℂ) : ℂ × ℂ :=
  C.factors b (t.1, t.2 - C.c t.1)

/-- A common factor formula already identifies both branches on the face. -/
theorem coord_face (T : F.Centre p a 0) (D : F.Nodal p a)
    (b : ℂ → ℂ → ℂ → ℂ × ℂ → ℂ × ℂ) :
    ∀ᶠ t in 𝓝 ((p,g), a p),
      C.coord b ((t.1.1, t.1.2, 0), t.2) = T.coord b ((t.1.1, 0, 0), t.2) := by
  have h : Tendsto (fun t : (S × G) × ℂ × ℂ => (t.1, t.2 - a t.1.1))
      (𝓝 ((p,g), a p)) (𝓝 ((p,g), 0)) := by
    have ha := D.centre.continuousAt.tendsto.comp (continuous_fst.fst.tendsto ((p,g), a p))
    simpa only [Function.comp_def, sub_self] using
      (continuous_fst.tendsto ((p,g), a p)).prodMk_nhds
        ((continuous_snd.tendsto ((p,g), a p)).sub ha)
  have q := (continuous_fst.fst.prodMk (continuous_const (y := (0 : G)))).tendsto ((p,g),a p)
  filter_upwards [h.eventually (C.second_face T D),
    (continuous_fst.tendsto ((p,g),a p)).eventually C.face, q.eventually T.face] with t ht hc ht'
  simp only [coord, hc, ht', factors, qa, qb, qc, ht]

/-- The two quadratic factors are transverse at the translated origin. -/
structure Transverse (b : ℂ → ℂ → ℂ → ℂ × ℂ → ℂ × ℂ) : Prop where
  analytic : AnalyticAt ℂ (C.factors b) ((p,g,0), 0)
  zero : ∀ A B D, b A B D 0 = 0
  independent : Function.Injective (fun v : ℂ × ℂ =>
    fderiv ℂ (C.factors b) ((p,g,0), 0) (0,v))
  product : ∀ᶠ t in 𝓝 ((p,g,(0 : ℂ)), (0 : ℂ × ℂ)),
    (C.factors b t).1 * (C.factors b t).2 =
      qa C.translate t * t.2.1 ^ 2 + qb C.translate t * t.2.1 * t.2.2 +
        qc C.translate t * t.2.2 ^ 2

/-- Invert the factors in the translated variables, then undo the translation. -/
theorem chart (D : F.Nodal p a) {b : ℂ → ℂ → ℂ → ℂ × ℂ → ℂ × ℂ} (t : C.Transverse b) :
    ∃ A : Chart S G, A.At F p a g ∧ A.uv = C.coord b := by
  let base := (p,g,(0 : ℂ))
  have ce : C.c base = a p := C.face.self_of_nhds
  have hc := C.analytic
  have hk : AnalyticAt ℂ (fun s => F.equation (s, C.c s)) base :=
    (D.analytic g).comp_of_eq (analyticAt_id.prod hc) (Prod.ext rfl ce)
  obtain ⟨h, ha, he, hf⟩ := D.unit_at hk hc C.face
  have hz (s) : C.factors b (s,0) = 0 := t.zero _ _ _
  obtain ⟨X, hX, left, right⟩ := fibre_inverse t.analytic t.independent
  rw [hz] at hX right
  have X0 : X ((p,g,0),0) = 0 := by simpa only [hz] using left.self_of_nhds
  let xy (z : (S × G × ℂ) × ℂ × ℂ) := C.c z.1 + X z
  let A : Chart S G := ⟨C.coord b, xy, h⟩
  let shift := fun z : (S × G × ℂ) × ℂ × ℂ => (z.1, z.2 - C.c z.1)
  have hs : AnalyticAt ℂ shift (base, a p) :=
    analyticAt_fst.prod (analyticAt_snd.sub (hc.comp_of_eq analyticAt_fst rfl))
  have es : shift (base, a p) = (base,0) := Prod.ext rfl (sub_eq_zero.mpr ce.symm)
  have hx : AnalyticAt ℂ xy (base,0) := (hc.comp_of_eq analyticAt_fst rfl).add hX
  have ex : Tendsto (fun z => (z.1, X z)) (𝓝 (base,0)) (𝓝 (base,0)) := by
    simpa only [X0] using (continuous_fst.tendsto (base,(0 : ℂ × ℂ))).prodMk_nhds
      hX.continuousAt.tendsto
  have hn : h base ≠ 0 := (show h base = -F.first (p, a p) from hf.self_of_nhds).symm ▸
    neg_ne_zero.mpr D.smooths
  refine ⟨A, ⟨t.analytic.comp_of_eq hs es, hx, ha, hn, ?_, ?_, ?_, ?_⟩, rfl⟩
  · have hl := hs.continuousAt.tendsto
    rw [es] at hl
    filter_upwards [hl.eventually left] with z e
    exact (congrArg (C.c z.1 + ·) e).trans (add_sub_cancel _ _)
  · filter_upwards [right] with z e
    change C.factors b (z.1, C.c z.1 + X z - C.c z.1) = z.2
    rwa [add_sub_cancel_left]
  · have eq := quadratic_expansion (C.translate_analytic D) (C.translate_critical D)
    filter_upwards [ex.eventually eq, ex.eventually t.product, right,
      (continuous_fst.tendsto (base, (0 : ℂ × ℂ))).eventually he] with z e e' r k
    change C.translate (z.1, X z) = z.2.1 * z.2.2 - z.1.2.2 * h z.1
    have e₀ : C.translate (z.1, 0) = -(z.1.2.2 * h z.1) := by
      simpa only [translate, add_zero] using k
    rw [e, ← e', r, e₀, add_comm, sub_eq_add_neg]
  · have q : Continuous (fun t : S × G => (t.1, t.2, (0 : ℂ))) :=
      (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := (0 : ℂ)))))
    have q' := (q.prodMk (continuous_const (y := (0 : ℂ × ℂ)))).tendsto (p,g)
    filter_upwards [C.face, hf, q'.eventually left] with z h₀ h₁ h₂
    have hx₀ : X ((z.1, z.2, 0), 0) = 0 := by
      simpa only [hz] using h₂
    exact ⟨by simp only [A, xy, hx₀, add_zero, h₀], h₁⟩

end Centre

/-- A single factor formula for the quadratic terms gives compatible charts. -/
theorem Nodal.charts_of_factors (D : F.Nodal p a) (C : ∀ g, F.Centre p a g)
    (b : ℂ → ℂ → ℂ → ℂ × ℂ → ℂ × ℂ) (h : ∀ g, (C g).Transverse b) :
    Nonempty (Charts F p a) := by
  choose A hA e using fun g => (C g).chart D (h g)
  apply Charts.of_forward A hA
  intro g
  simp only [e]
  exact (C g).coord_face (C 0) D b

end SectionConjecture.LogBound.PlaneAnchor.Node.Pencil
