import OAI.NumberTheory.Transcendence.MixedTate.AV.XDeRham
import OAI.NumberTheory.Transcendence.MixedTate.AV.Twist

/-!
# Additivity of the invariant form after a change of ground field
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open Cell Module Geo AGp Analytic

namespace SectionConjecture.LogBound.AbelianPanel

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms toForm

variable {k K : Type} [Field k] [Field K] {G : AGp (Sp k)} {T : AGp (Sp K)} {σ : k →+* K}

/-- The algebraic pullback of an invariant form is additive before passing
to de Rham cohomology. -/
lemma additive_form (ℓ : Dual k G.ratLie) :
    ((NΓ k).map G.addHom.op).f 1 (G.invariantForm ℓ) =
      ((NΓ k).map (SFT.fst G.alg G.alg).op).f 1 (G.invariantForm ℓ) +
      ((NΓ k).map (SFT.snd G.alg G.alg).op).f 1 (G.invariantForm ℓ) := by
  have e : (G.fst G + G.snd G).alg = G.addHom := by
    apply G.run_ext
    intro R _ t y
    rw [run_addHom, ← fst_alg, ← snd_alg, run_alg, run_alg, run_alg]
    rfl
  rw [← e, ← fst_alg, ← snd_alg, map_invariantForm, map_invariantForm, map_invariantForm,
    d_add, LinearMap.comp_add, map_add]

variable (a : AGp.Cart (Sp.map σ) T G)

/-- Pull the given absolute form to a field-valued fibre. -/
def atFibre (ℓ : Dual k G.ratLie) : T.alg.AlgForms.E 1 :=
  (Along.pullObj (NΓbase σ) a.alg.hom a.alg.over).f 1 (G.invariantForm ℓ)

/-- The pullback of a closed invariant form is closed. -/
lemma atFibre_closed [NeZero (2 : k)] (ℓ : Dual k G.ratLie) :
    T.alg.AlgForms.Cycle (atFibre a ℓ) := (G.cycle_invariantForm ℓ).map _

private lemma fibre_comm {X : SchFT K} {Y : SchFT k}
    {b : SFT.Cart (Sp.map σ) X Y} {f : X ⟶ T.alg} {g : Y ⟶ G.alg}
    (h : b.Comm a.alg f g) (ℓ : Dual k G.ratLie) :
    ((NΓ K).map f.op).f 1 (atFibre a ℓ) =
      (Along.pullObj (NΓbase σ) b.hom b.over).f 1
        (((NΓ k).map g.op).f 1 (G.invariantForm ℓ)) := by
  exact DFunLike.congr_fun (congrArg (fun e => Cx.Hom.f e 1)
    (Along.pullObj_naturality (NΓbase σ) f g _ _ b.over a.alg.over h.eq)) _

/-- Additivity gives a complex-linear functional on the Lie algebra of the fibre. -/
lemma fibre_line [ExpTheory] (τ : K →+* ℂ) (h : T.Good) (ℓ : Dual k G.ratLie) :
    ∃ L, LineEval (G := T) (asForm τ (atFibre a ℓ)) L := by
  have := h.smooth
  apply (imageForm_asForm τ _).lineEval_of_add h
  have eq (f : T.alg.prod T.alg ⟶ T.alg) :
      pullForms (Sp.pt τ) f (asForm τ (atFibre a ℓ)) =
        asForm τ (((NΓ K).map f.op).f 1 (atFibre a ℓ)) := by
    exact pull_asForm τ f (atFibre a ℓ)
  rw [eq, eq, eq, fibre_comm a (a.comm_addHom),
    fibre_comm a (a.alg.comm_fst a.alg), fibre_comm a (a.alg.comm_snd a.alg),
    additive_form, map_add, map_add]

open Betti

variable [ExpTheory] {τ : K →+* ℂ} {μ : k →+* ℂ}

/-- Betti evaluations under a Cartesian map are obtained by transporting lattice vectors. -/
lemma betti_cart [PreconnectedSpace (G.pt (Sp.pt μ))] [PreconnectedSpace (T.pt (Sp.pt τ))]
    (e : (Sp.map σ).pt (Sp.pt τ) = Sp.pt μ)
    (c : (single G.alg).HB (Sp.pt μ) ℂ 1) (v : T.lattice (Sp.pt τ)) :
    (T.bettiRule (Sp.pt τ)).Z ((Along.singleCart a.alg).pullB ℂ 1 e c) v =
      (G.bettiRule (Sp.pt μ)).Z c (a.dZ e v) := by
  have eq : T.singlePt (Sp.pt τ) ℂ 1 ((Along.singleCart a.alg).pullB ℂ 1 e c) =
      pullH ℂ ⟨_, a.continuous_pt e⟩ 1 (G.singlePt (Sp.pt μ) ℂ 1 c) :=
    Along.singleB_pullB_cart ℂ 1 e a.alg c
  rw [Z_bettiRule, Z_bettiRule, eq, pullH_apply,
    hBetti_apply, loopValue_pull, ← hBetti_loopLog]
  apply congrArg _
  change loopLog ((expLoop v).map (a.continuous_pt e)) = _
  apply Subtype.ext
  simp

variable [Geo.Comparison]

/-- Calibration of the functional by its values on a spanning lattice. -/
lemma fibre_line_eq (hc : τ.comp σ = μ) (hg : G.Good) (ht : T.Good)
    (hb : G.Balanced (Sp.pt μ)) (ℓ : Dual k G.ratLie)
    {L : Dual ℂ (T.Lie (Sp.pt τ))}
    (hL : LineEval (G := T) (asForm τ (atFibre a ℓ)) L) :
    L = (AGp.extendDual (Sp.pt μ) ℓ).comp (a.d (hol_pt_comp hc)).toLinearMap := by
  have : CharZero k := μ.charZero
  have := hg.smooth
  have := ht.smooth
  have := hg.connected (Sp.pt μ)
  have := ht.connected (Sp.pt τ)
  have ht' := (a.balanced_iff (hol_pt_comp hc)).mpr hb
  refine LinearMap.ext_on ht'.span fun v hv => ?_
  let w : T.lattice (Sp.pt τ) := ⟨v, hv⟩
  change L w = AGp.extendDual (Sp.pt μ) ℓ (a.dZ (hol_pt_comp hc) w)
  rw [← Z_period_formsD τ (atFibre_closed a ℓ) hL, ← Z_period_invariantD μ,
    atFibre, ← Cx.Hom.H_cl _ (G.cycle_invariantForm ℓ), ← SFT.along_formsD,
    ← invariantD_apply, Along.period_pullD 1 hc]
  exact betti_cart a (hol_pt_comp hc) _ w

/-- The pulled invariant differential reads the original linear form on the
transported tangent vector. -/
theorem fibre_line_exact (hc : τ.comp σ = μ) (hg : G.Good) (ht : T.Good)
    (hb : G.Balanced (Sp.pt μ)) (ℓ : Dual k G.ratLie) :
    LineEval (G := T) (asForm τ (atFibre a ℓ))
      ((AGp.extendDual (Sp.pt μ) ℓ).comp (a.d (hol_pt_comp hc)).toLinearMap) := by
  obtain ⟨L,hL⟩ := fibre_line a τ ht ℓ
  rw [← fibre_line_eq a hc hg ht hb ℓ hL]
  exact hL

end SectionConjecture.LogBound.AbelianPanel
