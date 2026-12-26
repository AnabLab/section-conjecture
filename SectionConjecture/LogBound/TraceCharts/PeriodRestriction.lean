import SectionConjecture.LogBound.TraceCharts.GrowthCover

/-!
# Restricting a complex lift over the period model

On the translated chart the ground embedding and the image in the
period model determine the entire restriction to the principal open.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open SAV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Vertical Trace TraceRows AV PeriodBoxes

variable {F k : Type} [Field F] [Field k] {A : AbVar F} {G : AbVar k} {incl : F →+* k}
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
  {n N : ℕ} {V : Vertical.Universal G n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : TorusCharts.Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {O : OriginChart G} {s : V.family.Normalized O} {τ : Type} {z : τ → O.R}
  {σ : k →+* ℂ} (C : D.OnCover s z σ)
  [Algebra F ℂ] {g : ℕ} (q : Origin A g)
  [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d

/-- A point of the cover over the prescribed exponential restricts on
the principal open to the period evaluation. -/
theorem restriction_of_periodProjection_pt {Λ : Trace.Basis g} {S : Set (Space g)}
    (ev : Evaluation C Λ S) {v₀ : Space g} (hv₀ : v₀ ∈ S) {v : Space g} (hv : v ∈ S)
    (hE : ev.u v = chartValue O (pointAt hincl a q.lie v))
    (φ : N₁ →+* ℂ)
    (hφ : ∀ t : k, φ (algebraMap R₁ N₁ (algebraMap k R₁ t)) = algebraMap k ℂ t)
    (hp : (periodProjection a C).pt (Sp.pt φ) =
      ((model A).exp (base F ℂ) (q.lie v)).val) :
    ∀ r, φ (algebraMap R₁ N₁ r) = ev.ρ hv₀ v r := by
  let f : O.R →ₐ[k] ℂ :=
    ⟨(φ.comp (algebraMap R₁ N₁)).comp (algebraMap O.R R₁), fun t => by
      change φ (algebraMap R₁ N₁ (algebraMap O.R R₁ (algebraMap k O.R t))) = _
      rw [← IsScalarTower.algebraMap_apply k O.R R₁]
      exact hφ t⟩
  let π : G.sch.left ⟶ (model A).alg.X := a.hom
  change (Sp.map (algebraMap R₁ N₁) ≫ principalEmb O C.P.d ≫ π).pt (Sp.pt φ) = _ at hp
  rw [principalEmb, Scheme.pt.pt_comp, Scheme.pt.pt_comp,
    Scheme.pt.pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt] at hp
  let t := AGp.cartAlong (model A) a
  let y := (model A).exp (base F ℂ) (q.lie v)
  have he : O.point f = pointAt hincl a q.lie v := by
    change O.point f = (points G ℂ).symm ((t.pt (base_over hincl)).symm y)
    apply (points G ℂ).eq_symm_apply.mpr
    apply (t.pt (base_over hincl)).eq_symm_apply.mpr
    apply AGp.pt.ext
    exact (t.pt_val (base_over hincl) (points G ℂ (O.point f))).trans hp
  suffices h : φ.comp (algebraMap R₁ N₁) = ev.ρ hv₀ v from RingHom.congr_fun h
  apply IsLocalization.ringHom_ext (Submonoid.powers C.P.d)
  refine RingHom.ext fun r => ?_
  change f.toRingHom r = ev.ρ hv₀ v (algebraMap O.R R₁ r)
  rw [ev.ρ_algebraMap, ev.site_of_mem hv, hE, ← he, chartValue_point]

end SectionConjecture.LogBound.TraceCharts
