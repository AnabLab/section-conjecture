import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Complex.Basic

/-!
# S4. Fibres of a `C¹` map `ℂ^g → ℂ^r`, `r < g`

If `Φ : U → ℂ^r` is `C¹` on a nonempty open `U ⊆ ℂ^g` and `r < g`, then some fibre of `Φ` is
not discrete: there are `z₀ ∈ U` and a continuous curve `γ` through `z₀` with `Φ ∘ γ`
constant and `γ s ≠ z₀` for `s ≠ 0`.

Proof: take `z₀` where the rank `k` of `DΦ` is maximal and a projection `π : ℂ^r → ℂ^k`
with `π ∘ DΦ(z₀)` surjective. Near `z₀`, `π ∘ DΦ` stays surjective, so
`ker (π ∘ DΦ) = ker DΦ` by maximality. The inverse function theorem for
`z ↦ (π (Φ z), q z)`, `q` a projection onto `ker (π ∘ DΦ(z₀))`, gives a curve in the fibre
of `π ∘ Φ`; along it `D(Φ ∘ γ) = 0`.
-/

open Filter Topology

namespace SectionConjecture.Masser

noncomputable section

namespace S4

variable {g r : ℕ}

local notation "𝔼" => Fin g → ℂ

/-- The rank of the derivative of `Φ` at `z`. -/
def derivRank (Φ : 𝔼 → Fin r → ℂ) (z : 𝔼) : ℕ :=
  Module.finrank ℂ (LinearMap.range (fderiv ℂ Φ z : 𝔼 →ₗ[ℂ] Fin r → ℂ))

theorem derivRank_le (Φ : 𝔼 → Fin r → ℂ) (z : 𝔼) : derivRank Φ z ≤ r := by
  refine (Submodule.finrank_le _).trans ?_
  simp

theorem exists_fiber_curve (hrg : r < g) {U : Set 𝔼} (hU : IsOpen U) (hne : U.Nonempty)
    {Φ : 𝔼 → Fin r → ℂ} (hΦ : ∀ z ∈ U, ContDiffAt ℂ 1 Φ z) :
    ∃ z₀ ∈ U, ∃ γ : ℂ → 𝔼, γ 0 = z₀ ∧ ∃ ε > 0, ∀ s : ℂ, ‖s‖ < ε →
      γ s ∈ U ∧ Φ (γ s) = Φ z₀ ∧ (s ≠ 0 → γ s ≠ z₀) ∧ ContinuousAt γ s := by
  classical
  -- a point of maximal rank
  set k := sSup (derivRank Φ '' U) with hkdef
  have hbdd : BddAbove (derivRank Φ '' U) := ⟨r, by rintro _ ⟨z, -, rfl⟩; exact derivRank_le Φ z⟩
  obtain ⟨z₀, hz₀U, hz₀k⟩ := Nat.sSup_mem (hne.image _) hbdd
  have hmax : ∀ z ∈ U, derivRank Φ z ≤ k := fun z hz => le_csSup hbdd ⟨z, hz, rfl⟩
  have hkr : k ≤ r := by rw [hkdef, ← hz₀k]; exact derivRank_le Φ z₀
  set L₀ : 𝔼 →ₗ[ℂ] Fin r → ℂ := (fderiv ℂ Φ z₀ : 𝔼 →ₗ[ℂ] Fin r → ℂ)
  set W := LinearMap.range L₀
  have hW : Module.finrank ℂ W = k := hz₀k
  -- a projection `π` injective on `W`
  set e : W ≃ₗ[ℂ] (Fin k → ℂ) := (Module.finBasisOfFinrankEq ℂ W hW).equivFun
  set ι' : (Fin k → ℂ) →ₗ[ℂ] Fin r → ℂ := W.subtype ∘ₗ e.symm.toLinearMap
  have hι' : LinearMap.ker ι' = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Subtype.val_injective.comp e.symm.injective
  obtain ⟨π, hπ⟩ := ι'.exists_leftInverse_of_injective hι'
  set πc : (Fin r → ℂ) →L[ℂ] Fin k → ℂ := LinearMap.toContinuousLinearMap π
  -- `π ∘ DΦ(z₀)` is onto
  have hsurj₀ : ∀ y : Fin k → ℂ, ∃ v : 𝔼, πc (fderiv ℂ Φ z₀ v) = y := by
    intro y
    obtain ⟨v, hv⟩ := (e.symm y).2
    refine ⟨v, ?_⟩
    have : fderiv ℂ Φ z₀ v = ι' y := hv
    simp only [πc, LinearMap.coe_toContinuousLinearMap', this]
    exact congrArg (fun f => f y) hπ
  choose v hv using fun i : Fin k => hsurj₀ (Pi.single i 1)
  -- near `z₀`, `π ∘ DΦ` is onto and has the same kernel as `DΦ`
  have hcont : ContinuousAt (fun z => fun i => πc (fderiv ℂ Φ z (v i))) z₀ := by
    have hd := (hΦ z₀ hz₀U).continuousAt_fderiv one_ne_zero
    exact continuousAt_pi.mpr fun i =>
      πc.continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℂ (Fin r → ℂ) (v i)).continuous.continuousAt.comp hd)
  have hli₀ : LinearIndependent ℂ (fun i => πc (fderiv ℂ Φ z₀ (v i))) := by
    have : (fun i => πc (fderiv ℂ Φ z₀ (v i))) = Pi.basisFun ℂ (Fin k) := by
      funext i
      rw [hv, Pi.basisFun_apply]
    rw [this]
    exact (Pi.basisFun ℂ (Fin k)).linearIndependent
  have hgood : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ ContDiffAt ℂ 1 Φ z ∧
      LinearIndependent ℂ (fun i => πc (fderiv ℂ Φ z (v i))) := by
    filter_upwards [hU.mem_nhds hz₀U, hcont.eventually hli₀.eventually] with z hz hli
    exact ⟨hz, hΦ z hz, hli⟩
  -- on good points, `ker (π ∘ DΦ) = ker DΦ`, and `π ∘ DΦ` is onto
  have hrange : ∀ z, LinearIndependent ℂ (fun i => πc (fderiv ℂ Φ z (v i))) →
      LinearMap.range ((πc : (Fin r → ℂ) →ₗ[ℂ] Fin k → ℂ) ∘ₗ
        (fderiv ℂ Φ z : 𝔼 →ₗ[ℂ] Fin r → ℂ)) = ⊤ := by
    intro z hli
    refine eq_top_iff.mpr ?_
    rw [← hli.span_eq_top_of_card_eq_finrank' (by simp)]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  have hfinker : ∀ z, LinearIndependent ℂ (fun i => πc (fderiv ℂ Φ z (v i))) →
      Module.finrank ℂ (LinearMap.ker ((πc : (Fin r → ℂ) →ₗ[ℂ] Fin k → ℂ) ∘ₗ
        (fderiv ℂ Φ z : 𝔼 →ₗ[ℂ] Fin r → ℂ))) = g - k := by
    intro z hli
    have h := LinearMap.finrank_range_add_finrank_ker ((πc : (Fin r → ℂ) →ₗ[ℂ] Fin k → ℂ) ∘ₗ
        (fderiv ℂ Φ z : 𝔼 →ₗ[ℂ] Fin r → ℂ))
    rw [hrange z hli, finrank_top] at h
    simp only [Module.finrank_fin_fun] at h
    omega
  have hker : ∀ z ∈ U, LinearIndependent ℂ (fun i => πc (fderiv ℂ Φ z (v i))) →
      ∀ w, πc (fderiv ℂ Φ z w) = 0 → fderiv ℂ Φ z w = 0 := by
    intro z hz hli w hw
    set Lz : 𝔼 →ₗ[ℂ] Fin r → ℂ := (fderiv ℂ Φ z : 𝔼 →ₗ[ℂ] Fin r → ℂ)
    have hle : LinearMap.ker Lz ≤ LinearMap.ker ((πc : (Fin r → ℂ) →ₗ[ℂ] Fin k → ℂ) ∘ₗ Lz) :=
      fun x hx => by simp [LinearMap.mem_ker.mp hx]
    have h1 := LinearMap.finrank_range_add_finrank_ker Lz
    have h2 : Module.finrank ℂ (LinearMap.range Lz) ≤ k := hmax z hz
    have h3 := hfinker z hli
    simp only [Module.finrank_fin_fun] at h1
    have heq := Submodule.eq_of_le_of_finrank_le hle (by
      rw [h3]
      calc g - k ≤ g - Module.finrank ℂ (LinearMap.range Lz) := Nat.sub_le_sub_left h2 g
        _ = Module.finrank ℂ (LinearMap.ker Lz) := by omega)
    have hw' : w ∈ LinearMap.ker ((πc : (Fin r → ℂ) →ₗ[ℂ] Fin k → ℂ) ∘ₗ Lz) := hw
    rw [← heq] at hw'
    exact hw'
  -- the inverse function theorem for `z ↦ (π (Φ z), q z)`
  set M₀ : 𝔼 →L[ℂ] Fin k → ℂ := πc.comp (fderiv ℂ Φ z₀)
  set K : Submodule ℂ 𝔼 := LinearMap.ker (M₀ : 𝔼 →ₗ[ℂ] Fin k → ℂ)
  have hKdim : Module.finrank ℂ K = g - k := hfinker z₀ hli₀
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
  set q : 𝔼 →ₗ[ℂ] K := K.projectionOnto C hC
  set qc : 𝔼 →L[ℂ] K := LinearMap.toContinuousLinearMap q
  set Θ : 𝔼 → (Fin k → ℂ) × K := fun z => (πc (Φ z), qc z)
  set Θ' : 𝔼 →L[ℂ] (Fin k → ℂ) × K := M₀.prod qc
  have hΘinj : Function.Injective Θ' := by
    intro a b hab
    have hw : a - b ∈ K := by
      have h1 := congrArg Prod.fst hab
      simp only [Θ', ContinuousLinearMap.prod_apply] at h1
      show M₀ (a - b) = 0
      rw [map_sub, h1, sub_self]
    have h2 := congrArg Prod.snd hab
    simp only [Θ', ContinuousLinearMap.prod_apply] at h2
    have h3 : q (a - b) = ⟨a - b, hw⟩ := Submodule.projectionOnto_apply_left hC ⟨a - b, hw⟩
    have h4 : q (a - b) = 0 := by
      rw [map_sub]
      have : q a = q b := h2
      rw [this, sub_self]
    have : (⟨a - b, hw⟩ : K) = 0 := h3.symm.trans h4
    exact sub_eq_zero.mp (congrArg Subtype.val this)
  have hΘsurj : Function.Surjective Θ' := by
    have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Θ' : 𝔼 →ₗ[ℂ] (Fin k → ℂ) × K)) (by
        rw [Module.finrank_prod, hKdim]
        simp only [Module.finrank_fin_fun]
        omega)).mp hΘinj
    exact this
  set Θe : 𝔼 ≃L[ℂ] (Fin k → ℂ) × K :=
    (LinearEquiv.ofBijective (Θ' : 𝔼 →ₗ[ℂ] (Fin k → ℂ) × K) ⟨hΘinj, hΘsurj⟩).toContinuousLinearEquiv
  have hΦ₀ := hΦ z₀ hz₀U
  have hΘd : HasFDerivAt Θ (Θe : 𝔼 →L[ℂ] (Fin k → ℂ) × K) z₀ := by
    have h := ((πc.hasFDerivAt).comp z₀ (hΦ₀.differentiableAt one_ne_zero).hasFDerivAt).prodMk
      qc.hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    rfl
  have hΘc : ContDiffAt ℂ 1 Θ z₀ :=
    (πc.contDiff.contDiffAt.comp z₀ hΦ₀).prodMk qc.contDiff.contDiffAt
  have hs := hΘc.hasStrictFDerivAt' hΘd one_ne_zero
  set G := hs.localInverse Θ Θe z₀
  have hGc : ContDiffAt ℂ 1 G (Θ z₀) := hΘc.to_localInverse hΘd one_ne_zero
  have hG0 : G (Θ z₀) = z₀ := hs.localInverse_apply_image
  have hright : ∀ᶠ y in 𝓝 (Θ z₀), Θ (G y) = y := hs.eventually_right_inverse
  have hGev : ∀ᶠ y in 𝓝 (Θ z₀), ContDiffAt ℂ 1 G y := hGc.eventually (by simp)
  -- the curve
  have hKne : K ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hKdim
    omega
  obtain ⟨w₀, hw₀K, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  set v₀ : K := ⟨w₀, hw₀K⟩
  have hv₀ : v₀ ≠ 0 := fun h => hw₀ (congrArg Subtype.val h)
  set β : ℂ → (Fin k → ℂ) × K := fun s => (πc (Φ z₀), qc z₀ + s • v₀)
  have hβ : Differentiable ℂ β := by fun_prop
  have hβ0 : β 0 = Θ z₀ := by simp [β, Θ]
  set γ : ℂ → 𝔼 := fun s => G (β s)
  have hγ0 : γ 0 = z₀ := by simp only [γ, hβ0, hG0]
  have hβt : Tendsto β (𝓝 0) (𝓝 (Θ z₀)) := hβ0 ▸ hβ.continuous.tendsto 0
  have hγt : Tendsto γ (𝓝 0) (𝓝 z₀) := hG0 ▸ hGc.continuousAt.tendsto.comp hβt
  have hev : ∀ᶠ s in 𝓝 (0 : ℂ), Θ (γ s) = β s ∧ ContDiffAt ℂ 1 G (β s) ∧
      (γ s ∈ U ∧ ContDiffAt ℂ 1 Φ (γ s) ∧
        LinearIndependent ℂ (fun i => πc (fderiv ℂ Φ (γ s) (v i)))) :=
    (hβt.eventually hright).and ((hβt.eventually hGev).and (hγt.eventually hgood))
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.mp hev
  have hP : ∀ s : ℂ, ‖s‖ < ε → _ := fun s hs => hεP (by simpa [dist_zero_right] using hs)
  refine ⟨z₀, hz₀U, γ, hγ0, ε, hε, fun s hs => ?_⟩
  obtain ⟨hΘγ, hGs, hγU, hΦs, hlis⟩ := hP s hs
  refine ⟨hγU, ?_, ?_, hGs.continuousAt.comp hβ.continuous.continuousAt⟩
  · -- `Φ ∘ γ` is constant on the ball
    set B := Metric.ball (0 : ℂ) ε
    have hB : ∀ t ∈ B, ‖t‖ < ε := fun t ht => by simpa [B, dist_zero_right] using ht
    have hdiff : ∀ t ∈ B, DifferentiableAt ℂ (fun t => Φ (γ t)) t := fun t ht => by
      obtain ⟨-, hGt, -, hΦt, -⟩ := hP t (hB t ht)
      exact (hΦt.differentiableAt one_ne_zero).comp t
        ((hGt.differentiableAt one_ne_zero).comp t (hβ t))
    have hderiv : Set.EqOn (deriv fun t => Φ (γ t)) 0 B := by
      intro t ht
      obtain ⟨-, hGt, hγtU, hΦt, hlit⟩ := hP t (hB t ht)
      have hγd : HasDerivAt γ (deriv γ t) t :=
        ((hGt.differentiableAt one_ne_zero).comp t (hβ t)).hasDerivAt
      have hΦd := (hΦt.differentiableAt one_ne_zero).hasFDerivAt
      have hf := hΦd.comp_hasDerivAt t hγd
      -- `π ∘ Φ ∘ γ` is constant near `t`
      have hconst : (fun t => πc (Φ (γ t))) =ᶠ[𝓝 t] fun _ => πc (Φ z₀) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
        have := congrArg Prod.fst (hP u (hB u hu)).1
        simpa [Θ, β] using this
      have h1 : HasDerivAt (fun t => πc (Φ (γ t))) 0 t :=
        (hasDerivAt_const t (πc (Φ z₀))).congr_of_eventuallyEq hconst
      have h2 := πc.hasFDerivAt.comp_hasDerivAt t hf
      have h3 : πc (fderiv ℂ Φ (γ t) (deriv γ t)) = 0 := h2.unique h1
      have h4 := hker (γ t) hγtU hlit _ h3
      simp only [Pi.zero_apply]
      rw [show (fun t => Φ (γ t)) = Φ ∘ γ from rfl, hf.deriv]
      exact h4
    have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) ε).isPreconnected
      (fun t ht => (hdiff t ht).differentiableWithinAt) hderiv
      (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hs)) (Metric.mem_ball_self hε)
    simpa [hγ0] using this
  · -- `γ s ≠ z₀` for `s ≠ 0`
    intro hs0 heq
    have h2 := congrArg Prod.snd hΘγ
    simp only [Θ, β, heq] at h2
    have : s • v₀ = 0 := by
      have := congrArg (fun x => x - qc z₀) h2
      simpa using this.symm
    exact hs0 ((smul_eq_zero.mp this).resolve_right hv₀)

end S4

end

end SectionConjecture.Masser
