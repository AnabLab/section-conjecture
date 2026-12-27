import SectionConjecture.LogBound.PlaneAnchor.StripChart
import SectionConjecture.LogBound.PlaneAnchor.StripLocation
import SectionConjecture.LogBound.CurveAnchor.Multiplier

/-!
# The strip chart from evaluations in the product chart

Take the inverse image of a neighbourhood of the whole plane face under
the substitution of edge time divided by the multiplier. Restrict further
to the denominator locus and the branch of the logarithm through one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open CurveAnchor Filter Topology

private def assemble {D H J : Hall} {A : Type} [CommRing A]
    (e : Edge D.A H.A) (δ : e.A) (c : J.Pt → A →+* ℂ) (g : A →+* e.A)
    (eval : D.Pt → ℂ → A →+* ℂ) (F : A)
    (one : e.base δ = 1)
    (U : Set (D.Pt × ℂ)) (ho : IsOpen U) (face : ∀ d : D.Pt, (d, 0) ∈ U)
    (x : C({q : D.Pt × ℂ | q ∈ U ∧ q.2 ≠ 0}, J.Pt))
    (hx : ∀ q, c (x q) = eval q.val.1 q.val.2)
    (he : Continuous (fun q : D.Pt × ℂ => eval q.1 q.2))
    (unique : ∀ (d : D.Pt) (b t : ℂ), b ≠ 0 → eval d (t / b) F ≠ 0 →
      ∃! v : e.A →+* ℂ, v δ = b ∧ v.comp g = eval d (t / b) ∧ v e.t = t)
    (hc : ∀ {T : Type} [TopologicalSpace T] {d : T → D.Pt} {b t : T → ℂ} {v : T → e.A →+* ℂ},
      Continuous d → Continuous b → Continuous t →
      (∀ i, v i δ = b i ∧ (v i).comp g = eval (d i) (t i / b i) ∧ v i e.t = t i) →
      Continuous v)
    (hF : ∀ d : D.Pt, eval d 0 F ≠ 0)
    (hρ : ∀ d : D.Pt, eval d 0 = (d.toRingHom.comp e.base).comp g) :
    StripChart e δ c g eval := by
  classical
  let p (q : (D.Pt × ℂ) × ℂ) := (q.1.1, q.2 / q.1.2)
  let R := {q : (D.Pt × ℂ) × ℂ | q.1.2 ≠ 0 ∧ q.1.2⁻¹ ∈ Complex.slitPlane ∧
    p q ∈ U ∧ eval q.1.1 (q.2 / q.1.2) F ≠ 0}
  have hp (q : (D.Pt × ℂ) × ℂ) (h : q.1.2 ≠ 0) : ContinuousAt p q :=
    continuousAt_fst.fst.prodMk (continuousAt_snd.div continuousAt_fst.snd h)
  have op : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro q h
    have hb : ContinuousAt (fun u : (D.Pt × ℂ) × ℂ => u.1.2) q := continuousAt_fst.snd
    have hE := (continuous_points.mp he F).continuousAt.comp (hp q h.1)
    exact (hb.eventually_ne h.1).and
      (((hb.inv₀ h.1).eventually (Complex.isOpen_slitPlane.mem_nhds h.2.1)).and
        (((hp q h.1).eventually (ho.mem_nhds h.2.2.1)).and (hE.eventually_ne h.2.2.2)))
  have inside (d : D.Pt) : ((d, 1), 0) ∈ R :=
    ⟨one_ne_zero, by simp, by simpa [p] using face d, by simpa using hF d⟩
  have ex (q : (D.Pt × ℂ) × ℂ) (h : q ∈ R) :=
    unique q.1.1 q.1.2 q.2 h.1 h.2.2.2
  let a (q : (D.Pt × ℂ) × ℂ) : e.A →+* ℂ :=
    if h : q ∈ R then (ex q h).exists.choose else q.1.1.toRingHom.comp e.base
  have read (q : (D.Pt × ℂ) × ℂ) (h : q ∈ R) :
      a q δ = q.1.2 ∧ (a q).comp g = eval q.1.1 (q.2 / q.1.2) ∧ a q e.t = q.2 := by
    rw [show a q = _ from dite_eq_left h]
    exact (ex q h).exists.choose_spec
  let puncture (q : D.Pt × ℂ) : J.Pt :=
    if h : q ∈ U ∧ q.2 ≠ 0 then x ⟨q, h⟩ else J.loc J.zero
  have valid (q : (D.Pt × ℂ) × ℂ) (h : q ∈ R) (ht : q.2 ≠ 0) :
      p q ∈ U ∧ (p q).2 ≠ 0 := ⟨h.2.2.1, div_ne_zero ht h.1⟩
  refine {
    region := R
    opened := op
    face := inside
    unit := fun _ h => h.1
    slit := fun _ h => h.2.1
    ambient := a
    cont := ?_
    time := fun q h => (read q h).2.2
    base := ?_
    coord := fun q h => (read q h).2.1
    eq := fun q h v hb ht hv => (ex q h).unique (read q h) ⟨hb, hv, ht⟩
    puncture := puncture
    smooth := ?_
    reads := ?_
  }
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hc (d := fun q : R => q.val.1.1) (b := fun q => q.val.1.2) (t := fun q => q.val.2)
      continuous_subtype_val.fst.fst continuous_subtype_val.fst.snd continuous_subtype_val.snd
      (fun q => read _ q.property)
  · intro d
    apply (ex _ (inside d)).unique (read _ (inside d))
    exact ⟨by simp [one], by simp [hρ], by simp [e.zero]⟩
  · let W := {q : (D.Pt × ℂ) × ℂ | q ∈ R ∧ q.2 ≠ 0}
    have hcp : ContinuousOn p W := fun q h => (hp q h.1.1).continuousWithinAt
    let f : W → {q : D.Pt × ℂ | q ∈ U ∧ q.2 ≠ 0} :=
      fun q => ⟨p q.val, valid _ q.property.1 q.property.2⟩
    have hf : Continuous f := hcp.domRestrict.subtype_mk _
    rw [continuousOn_iff_continuous_domRestrict]
    apply (x.continuous.comp hf).congr
    intro q
    change x (f q) = puncture (p q.val)
    symm
    exact dite_eq_left (valid _ q.property.1 q.property.2)
  · intro q h ht
    change c (puncture (p q)) = _
    rw [show puncture (p q) = _ from dite_eq_left (valid q h ht)]
    exact hx _

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A}

/-- Evaluation of all the plane coordinates on the face at transverse time `w`. -/
abbrev stripEval (π : Pass (polyChart S τ).H S.H) (d : (polyChart S τ).H.Pt)
    (w : ℂ) : MvPolynomial (Option τ) S.A →+* ℂ :=
  MvPolynomial.eval₂Hom (π.pt d).toRingHom
    (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
      (fun j => d (MvPolynomial.X (σ := τ) (R := S.A) j)) w)

/-- Invert the multiplier coordinates on the part of the plane chart where
the punctured points have been supplied. The inverse at time zero and
multiplier one is the original inclusion of the full face. -/
def StripChart.of_points (P : PlaneChart S z F) (π : Pass (polyChart S τ).H S.H)
    {ρ : P.Y.A →+* (polyChart S τ).A}
    (M : Multiplier (P.p (MvPolynomial.X none)) (polyChart S τ).H ρ)
    (ht : (Polynomial.eval₂RingHom (algebraMap ℚ P.Y.A) (P.p (MvPolynomial.X none))).Smooth)
    (h0 : ρ (P.p (MvPolynomial.X none)) = 0)
    (U : Set ((polyChart S τ).H.Pt × ℂ)) (ho : IsOpen U)
    (face : ∀ d : (polyChart S τ).H.Pt, (d, 0) ∈ U)
    (x : C({q : (polyChart S τ).H.Pt × ℂ | q ∈ U ∧ q.2 ≠ 0}, P.star.U.H.Pt))
    (hx : ∀ q, P.coords (x q) = stripEval π q.val.1 q.val.2)
    (he : Continuous (fun q : (polyChart S τ).H.Pt × ℂ => stripEval π q.1 q.2))
    (unique : ∀ (d : (polyChart S τ).H.Pt) (b t : ℂ), b ≠ 0 → stripEval π d (t / b) F ≠ 0 →
      ∃! v : M.B.A →+* ℂ, v M.δ = b ∧
        (v.comp M.i.ψ).comp P.p.toRingHom = stripEval π d (t / b) ∧
        v (M.i.ψ (P.p (MvPolynomial.X none)) * M.δ) = t)
    (hc : ∀ {T : Type} [TopologicalSpace T] {d : T → (polyChart S τ).H.Pt}
      {b t : T → ℂ} {v : T → M.B.A →+* ℂ},
      Continuous (fun i => (d i).toRingHom) → Continuous b → Continuous t →
      (∀ i, v i M.δ = b i ∧
        ((v i).comp M.i.ψ).comp P.p.toRingHom = stripEval π (d i) (t i / b i) ∧
        v i (M.i.ψ (P.p (MvPolynomial.X none)) * M.δ) = t i) → Continuous v)
    (hF : ∀ d, stripEval π d 0 F ≠ 0)
    (hρ : ∀ d, stripEval π d 0 = (d.toRingHom.comp ρ).comp P.p.toRingHom) :
    StripChart (D := (polyChart S τ).H) (U := M.star.U.H) (J := P.star.U.H)
      (M.edge ht h0) M.δ P.coords (M.i.ψ.comp P.p.toRingHom) (stripEval π) := by
  refine assemble (D := (polyChart S τ).H) (H := M.star.U.H) (J := P.star.U.H)
    (M.edge ht h0) M.δ P.coords (M.i.ψ.comp P.p.toRingHom)
    (stripEval π) F M.one U ho face x hx he unique ?_ hF ?_
  · intro T inst d b t v hd hb ht' hv
    exact hc (d := d) (continuous_points.mpr fun a => (Sol.continuous_apply a).comp hd)
      hb ht' hv
  · intro d
    exact (hρ d).trans (congrArg (fun r : P.Y.A →+* (polyChart S τ).A =>
      (d.toRingHom.comp r).comp P.p.toRingHom) M.face.symm)

end SectionConjecture.LogBound.PlaneAnchor.Transport
