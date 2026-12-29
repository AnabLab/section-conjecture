import SectionConjecture.LogBound.TraceCharts.JointProjection
import SectionConjecture.LogBound.TraceCharts.InverseGerm
import SectionConjecture.LogBound.TraceCharts.UniformBranch

/-!
# Period coordinates in families of ordinary slots

Trperiod 981–1013. Project the left inverse to the fixed ground
variety. Near one extension of the ground embedding, the period
representatives tend to zero jointly in the extension and the slots.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV Filter Topology Metric AlgebraicGeometry CategoryTheory
open Vertical Trace TraceRows InverseChart Counterexample.Coordinates Projection.Geometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p} [Algebra P.F ℂ]
  (D : Perturbation P) (T : OriginChart (target P)) {σ : Type} {u : σ → T.R}
  (ν : Parameters T.origin u)

local instance : Algebra P.F k := P.incl.toAlgebra
local notation "Y" => Sol (algebraMap P.F ℂ) k

/-- Over a neighbourhood of one complex embedding, invert the slots
and take the logarithm on the fixed ground variety. -/
theorem joint_left_period (θ₀ : Y) :
    ∃ (v : Y → (ν.J → ℂ) → T.R →+* ℂ) (l : Y → (ν.J → ℂ) → Space P.a),
      (∀ᶠ θ in 𝓝 θ₀, v θ 0 = θ.toRingHom.comp T.origin.toRingHom ∧ l θ 0 = 0) ∧
      Tendsto (fun z : Y × (ν.J → ℂ) => l z.1 z.2) (𝓝 (θ₀, 0)) (𝓝 0) ∧
      ∀ᶠ z in 𝓝 (θ₀, (0 : ν.J → ℂ)),
        (v z.1 z.2).comp (algebraMap k T.R) = z.1.toRingHom ∧
        (∀ j, v z.1 z.2 (u (ν.index j)) = z.1 (T.origin (u (ν.index j))) + z.2 j) ∧
        (∀ r, AnalyticAt ℂ (fun w => v z.1 w r) z.2) ∧ AnalyticAt ℂ (l z.1) z.2 ∧
        (T.emb ≫ (targetCart P).hom).pt (Sp.pt (v z.1 z.2)) =
          ((model P.A).exp (base P.F ℂ) (D.q.lie (l z.1 z.2))).val := by
  obtain ⟨v, hv₀, hv⟩ := exists_uniform_left_branch T ν θ₀
  let π : Sp T.R ⟶ (model P.A).alg.X := T.emb ≫ (targetCart P).hom
  have hi (θ : Y) : θ.toRingHom.comp P.incl = algebraMap P.F ℂ :=
    RingHom.ext θ.commutes
  have h₀ : ∀ᶠ θ in 𝓝 θ₀, π.pt (Sp.pt (v θ 0)) = (0 : (model P.A).pt (base P.F ℂ)).val := by
    filter_upwards [hv₀] with θ hθ
    rw [hθ]
    let : Algebra k ℂ := θ.toRingHom.toAlgebra
    exact (projection_value (targetCart P) T (hi θ) (T.atZero ℂ) 0).mpr
      (by rw [T.point_atZero, Perturbation.pointOver_zero])
  have hg : ∀ᶠ z in 𝓝 (θ₀, (0 : ν.J → ℂ)),
      (model P.A).alg.π.pt (π.pt (Sp.pt (v z.1 z.2))) = base P.F ℂ := by
    filter_upwards [hv] with z hz
    unfold π
    rw [projection_base, hz.1, hi]
  obtain ⟨a, ha₀, ha⟩ :=
    joint_projection π v h₀ (hg.and (hv.mono fun _ hz => hz.2.2))
  obtain ⟨l, hl₀, hl⟩ := uniform_period_at_zero D.q a ha₀ (ha.mono fun _ hz => hz.2)
  refine ⟨v, l, hv₀.and hl₀, ?_, ?_⟩
  · simpa only [hl₀.self_of_nhds] using hl.self_of_nhds.1.tendsto
  · filter_upwards [hv, ha, hl] with z hvz haz hlz
    refine ⟨hvz.1, hvz.2.1, hvz.2.2.2, hlz.2.1, ?_⟩
    rw [hlz.2.2]
    exact haz.1.symm

end SectionConjecture.LogBound.TraceCharts
