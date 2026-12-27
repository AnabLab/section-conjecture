import SectionConjecture.LogBound.TraceCharts.ChartEvaluation
import SectionConjecture.LogBound.TraceCharts.ReadPoint

/-!
# Initial restriction on the physical period path

Trperiod 981–1013 and trmean 316–323. The period comparison of a
single reference reading already identifies the initial point of
the principal open. It suffices to evaluate the comparison at zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open AlgebraicGeometry SAV AV OAI.NumberTheory.Transcendence Vertical Trace TraceRows
open MovingGates LocalSplitting VolumeComparison Puiseux Filter Topology

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k} {O : OriginChart G}
  {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {incl : F →+* k}
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
  {g : ℕ} (ℓ : Space g ≃ₗ[ℂ] (model A).Lie (Vertical.base F ℂ))
  {n N : ℕ} {V : Vertical.Universal G n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : TorusCharts.Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R} {σ : k →+* ℂ}
  {C : D.OnCover s z σ} {Λ : Trace.Basis g} {S : Set (Space g)}

local notation "R₁" => Localization.Away C.P.d

/-- At zero the reference lift restricts to the same base point as the
period evaluation, independently of the chosen marking over it. -/
theorem initial_restriction (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl a ℓ v))
    {N₁ R X Z J₁ : Type} [CommRing N₁] [Algebra R₁ N₁] [CommRing R]
    [Algebra (MvPolynomial X k) R] [Fintype Z] [Fintype J₁]
    {d : Axes J₁} {E : IntermediateField ℚ qbar} {q : R →+* qbar} {η : X → Option Z}
    (l : Receiver.Lift k q η) (u : Axes.Inputs d E Z) (τ : qbar →+* ℂ)
    {b₀ : R₁ →+* k} (χ : k →+* qbar) (h : Sol b₀ N₁) (π : N₁ →+* R)
    (hp : q.comp π = χ.comp h.toRingHom)
    (x : J₁ → ℂ) (path : ℂ → Space g) (hpath : path 0 = x₀)
    (hsum : ∀ᶠ t in 𝓝 0,
      (((readPoint l u τ (t • x)).comp π).comp (algebraMap R₁ N₁)).comp (algebraMap O.R R₁) =
        chartValue O (pointAt hincl a ℓ (path t))) :
    (τ.comp χ).comp b₀ = ev.ρ hx x₀ := by
  have h₀ := hsum.self_of_nhds
  have hb : h.toRingHom.comp (algebraMap R₁ N₁) = b₀ := RingHom.ext h.commutes
  rw [hpath, ← hE _ hx, zero_smul, readPoint_zero l u τ (z := 0) (fun _ _ => rfl),
    RingHom.comp_assoc π q τ, hp, RingHom.comp_assoc (algebraMap R₁ N₁),
    RingHom.comp_assoc (algebraMap R₁ N₁), hb] at h₀
  apply IsLocalization.ringHom_ext (Submonoid.powers C.P.d)
  refine RingHom.ext fun r => ?_
  rw [RingHom.comp_apply (ev.ρ hx x₀), ev.ρ_algebraMap, ev.site_of_mem hx]
  exact RingHom.congr_fun h₀ r

end SectionConjecture.LogBound.TraceCharts
