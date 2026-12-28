import SectionConjecture.LogBound.PlaneAnchor.PlaneSmoothing

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatGraph

open AlgebraicGeometry PSpace
open OAI.NumberTheory.Transcendence Analytic

/-- Realize a homogeneous coordinate change as a continuous map of
the embedded projective Fermat fibre, including its points at infinity. -/
theorem fermat_action {S : Scheme.{0}} {Z : PSpace.Embedded S (Fin 3)}
    {s : S.pt ℂ} {d : ℕ}
    (hZ : ∀ {y : CP (Fin 3)} {v : Fin 3 → ℂ}, Rep y v →
      (y ∈ Z.image s ↔ v 2 ^ d + v 0 ^ d - v 1 ^ d = 0))
    (f : (Fin 3 → ℂ) → (Fin 3 → ℂ)) (hc : Continuous f)
    (hs : ∀ (a : ℂ) v, f (a • v) = a • f v)
    (hn : ∀ v, v ≠ 0 → f v ≠ 0)
    (he : ∀ v : Fin 3 → ℂ, v 2 ^ d + v 0 ^ d - v 1 ^ d = 0 →
      f v 2 ^ d + f v 0 ^ d - f v 1 ^ d = 0) :
    ∃ g : C(Z.π.An s, Z.π.An s),
      ∀ x v, Rep (Z.incl x) v → Rep (Z.incl (g x)) (f v) := by
  let F : CP (Fin 3) → CP (Fin 3) := fun y => CP.proj (f (PSpace.exists_rep y).choose)
  have hF : ∀ {y v}, Rep y v → Rep (F y) (f v) := by
    intro y v hv
    have hw := (PSpace.exists_rep y).choose_spec
    obtain ⟨u, hu⟩ := hw.exists_unit_smul hv
    rw [← hu, Units.smul_def, hs]
    exact CP.rep_smul (CP.rep_proj (hn _ (CP.rep_ne_zero hw))) u.ne_zero
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    obtain ⟨i, hi⟩ := PSpace.exists_inChart y
    have e : (fun z => CP.proj (f (PSpace.normVec i z))) =ᶠ[nhds y] F := by
      filter_upwards [CP.eventually_inChart hi] with z hz
      exact CP.proj_of_rep (hF hz.rep)
    have h1 : ContinuousAt (fun z => f (PSpace.normVec i z)) y :=
      hc.continuousAt.comp (CP.regAt_normVec (k := .hol) hi).continuousAt
    have h3 : ContinuousAt (CP.proj (ι := Fin 3)) (f (PSpace.normVec i y)) :=
      (CP.regAt_proj (k := .hol) (hn _ (CP.rep_ne_zero hi.rep))).continuousAt
    have h2 : ContinuousAt (fun z => CP.proj (f (PSpace.normVec i z))) y :=
      ContinuousAt.comp (f := fun z => f (PSpace.normVec i z)) h3 h1
    exact h2.congr e
  have hmem : ∀ x : Z.π.An s, F (Z.incl x) ∈ Z.image s := by
    intro x
    obtain ⟨v, hv⟩ := PSpace.exists_rep (Z.incl x)
    exact (hZ (hF hv)).mpr (he v ((hZ hv).mp (Set.mem_range_self x)))
  choose g hg using hmem
  have hgc : Continuous fun x => (g x).1 := by
    rw [Z.isEmbedding.continuous_iff]
    have e : ((fun z : Z.X.pt ℂ => (Z.π.pt z, Z.j.pt z)) ∘ fun x => (g x).1) =
        fun x : Z.π.An s => (s, F (Z.j.pt x.1)) :=
      funext fun x => Prod.ext (g x).2 (hg x)
    rw [e]
    exact continuous_const.prodMk (hFc.comp (Z.j.continuous_pt.comp continuous_subtype_val))
  refine ⟨⟨g, continuous_induced_rng.mpr hgc⟩, fun x v hv => ?_⟩
  change Rep (Z.incl (g x)) (f v)
  rw [hg x]
  exact hF hv

end SectionConjecture.LogBound.PlaneAnchor.FermatGraph
