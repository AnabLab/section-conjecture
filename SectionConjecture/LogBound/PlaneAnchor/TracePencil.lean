import SectionConjecture.LogBound.PlaneAnchor.LocalForm
import SectionConjecture.LogBound.PlaneAnchor.MeasureTrace

/-!
# Applying the subdivision to the analytic plane pencil

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Select one
chart per geometric node, so even a repeated label cannot give the
two incident segments different endpoint sections.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial Set

variable {R ι J : Type} [CommRing R] [Fintype J] {d : ℕ}

/-- At the central parameter the equation is analytic at every
finite point of the curve, including the singular ones. -/
theorem analytic_at_centre (emb : R →+* ℂ) (a b : Terms d → R) (z : ℂ × ℂ) :
    AnalyticAt ℂ (analyticPencil (fun _ : ℂ => emb) a b).equation ((0,0,0),z) := by
  let e := fun _ : ℂ => emb
  let y : ℂ × (Terms d → ℂ) × ℂ := (0,0,0)
  have h (i : Terms d) : AnalyticAt ℂ (fun t => localForm e a b t i) y :=
    localForm_analytic (e := fun _ : ℂ => emb) (a := a) (b := b) (fun _ => analyticAt_const) i
  rw [show (analyticPencil (fun _ : ℂ => emb) a b).equation = fun s =>
      eval ![s.2.2, 1, s.2.1] (form (localForm e a b s.1)) from funext localForm_chart]
  exact analytic_form (c := fun s : (ℂ × (Terms d → ℂ) × ℂ) × ℂ × ℂ => localForm e a b s.1)
    (fun i => (h i).comp_of_eq analyticAt_fst rfl)
    (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd)

set_option maxHeartbeats 400000 in
/-- Apply the local calculations with one fixed analytic lift of the
numerators. Each labelled point gets both a moving vertex and an
additive correction for the common central weighted differential. -/
theorem trace_charts (emb : R →+* ℂ) (a b : Terms d → R) (ν : ι → Fin 3 → R)
    (h : ∀ τ : R →+* ℂ, NodalForm (τ ∘ a) (fun i => τ ∘ ν i))
    (hb : ∀ i, IsUnit (eval (ν i) (form b)))
    {B : J → (ℂ × (Terms d → ℂ) × ℂ) × ℂ × ℂ → ℂ}
    (ha : ∀ j z, AnalyticAt ℂ (B j) ((0, 0, 0), z))
    {col : J → MvPolynomial (Fin 2) ℂ}
    (hcol : ∀ j (z : ℂ × ℂ), B j ((0, 0, 0), z) = eval ![z.1, z.2] (col j))
    {f P Q D : MvPolynomial (Fin 2) ℂ} (w : J → ℂ)
    (he : ∀ z : ℂ × ℂ, eval ![z.2, 1, z.1] (form (emb ∘ a)) = eval ![z.1, z.2] f)
    (eq : (∑ j, MvPolynomial.C (w j) * col j) =
      P * pderiv 1 f - Q * pderiv 0 f + D * f) :
    let F := analyticPencil (fun _ : ℂ => emb) a b
    let node (i : ι) := (emb (ν i 2), emb (ν i 0))
    Nonempty (Node.TraceCharts F 0 (Subtype.val : range node → ℂ × ℂ) B w P Q) := by
  classical
  intro F node
  obtain ⟨M⟩ := labelled_crossings emb a b ν h hb ha hcol w he eq
  let site (i : range node) : Node.CrossingSite F 0 i.val B w P Q :=
    (show node i.property.choose = i.val from i.property.choose_spec) ▸ M i.property.choose
  let c := (Subtype.val : range node → ℂ × ℂ)
  have off (z : ℂ × ℂ) (hz : F.central (0,z) = 0) (n : z ∉ range c) :
      fderiv ℂ (fun x => F.central (0,x)) z ≠ 0 := by
    apply (h emb).regular_off z hz
    exact fun h => n ⟨⟨z, h⟩, rfl⟩
  obtain ⟨ends⟩ := Node.CrossingSite.vertices (a := c) site Subtype.val_injective off
    (analytic_at_centre emb a b)
  obtain ⟨s, zero, shift⟩ := Node.CrossingSite.common_shift (a := c) site
  exact ⟨⟨Subtype.val_injective, f, D, he,
    weighted_columns w (A := fun j z => B j ((0,0,0),z)) hcol eq, off,
    analytic_at_centre emb a b, fun z j => ha j z, site, ends, s, zero, shift⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
