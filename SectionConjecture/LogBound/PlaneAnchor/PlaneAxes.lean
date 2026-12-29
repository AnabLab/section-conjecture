import SectionConjecture.LogBound.PlaneAnchor.OrderedAxes
import OAI.NumberTheory.Transcendence.Geo.An.CP

/-!
# Read the ordered axes in the projective model

Use the middle chart, in the coordinate order of the joined plane curve.
The two parametrizations concern the actual points of the normalization
in trperiod, Lemma `lem:gen`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open AlgebraicGeometry PSpace Set Filter Topology Smoothing
open OAI.NumberTheory.Transcendence Analytic

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {F : Pencil S G}
    {s : S} {c : S → ℂ × ℂ}

/-- The two affine coordinates on the complement of the line at infinity. -/
def middle (z : CP (Fin 3)) := (normVec 1 z 2, normVec 1 z 0)

private theorem rep_middle {z : CP (Fin 3)} (hz : InChart z 1) :
    Rep z ![(middle z).2, 1, (middle z).1] := by
  have eq : ![(middle z).2, 1, (middle z).1] = normVec 1 z := by
    funext i
    fin_cases i
    · rfl
    · exact hz.normVec_self.symm
    · rfl
  rw [eq]
  exact hz.rep

/-- Use the same ordered branches at every value of the free coefficients.
The two normalized points may live on different components. -/
theorem Charts.projective_axes (A : Charts F s c)
    {D T N X E R : Type} [TopologicalSpace D] [Plots D]
    [TopologicalSpace T] [Plots T] [TopologicalSpace N] [T2Space N] [Finite R]
    [TopologicalSpace X] {a : R → E} {b : R → N} {i : E → X} {π : N → X}
    (sq : Excises a b i π) (hp : Continuous π)
    (p : C(D, N)) (q : C(T, N)) (ip : Function.Injective p) (iq : Function.Injective q)
    (x : D) (y : T) (dx : HasDim x 1) (dy : HasDim y 1)
    (ne : p x ≠ q y) (eq : π (p x) = π (q y))
    (j : X → CP (Fin 3)) (hj : Continuous j) (inj : Function.Injective j)
    (hx : HolAt (j ∘ π ∘ p) x) (hy : HolAt (j ∘ π ∘ q) y)
    (rep : Rep (j (π (p x))) ![(c s).2, 1, (c s).1])
    (van : ∀ u (z : ℂ × ℂ), Rep (j u) ![z.2, (1 : ℂ), z.1] → F.equation ((s, 0, 0), z) = 0) :
    ∃ (A' : Charts F s c) (u : BranchParam x) (v : BranchParam y),
      ∀ g : G, ∀ᶠ z in 𝓝 (0 : ℂ),
        let x₁ := (A'.chart g).xy ((s, g, 0), z, 0)
        let y₁ := (A'.chart g).xy ((s, g, 0), 0, z)
        Rep (j (π (p (u.map z)))) ![x₁.2, 1, x₁.1] ∧
        Rep (j (π (q (v.map z)))) ![y₁.2, 1, y₁.1] := by
  have h₀ : InChart (j (π (p x))) 1 := rep.inChart_iff.mpr (isUnit_one : IsUnit (1 : ℂ))
  have h₁ : HolAt middle (j (π (p x))) :=
    let hn := CP.regAt_normVec (k := .hol) h₀
    (hn.apply 2).prodMk (hn.apply 0)
  have start : middle (j (π (p x))) = c s := by
    have en : normVec 1 (j (π (p x))) = ![(c s).2, 1, (c s).1] := by
      simpa only [show ![(c s).2, (1 : ℂ), (c s).1] 1 = 1 from rfl, one_smul] using
        rep.smul_normVec h₀
    unfold middle
    rw [en]
    rfl
  let U := {w | InChart (j w) 1}
  have hu : U ∈ 𝓝 (π (p x)) := hj.continuousAt.eventually (CP.eventually_inChart h₀)
  have iu : InjOn (middle ∘ j) U := by
    intro w hw z hz h
    apply inj
    rw [← CP.proj_of_rep (rep_middle hw), ← CP.proj_of_rep (rep_middle hz)]
    change middle (j w) = middle (j z) at h
    rw [h]
  have hn : HolAt middle (j (π (q y))) := by rwa [← eq]
  have read {L : Type} [TopologicalSpace L] [Plots L] {m : L → CP (Fin 3)} {l : L}
      (hm : HolAt m l) (hc : HolAt middle (m l)) : HolAt (middle ∘ m) l := hc.comp hm
  obtain ⟨A', u, v, both⟩ := A.order_branches sq hp p q ip iq x y dx dy ne eq
    (middle ∘ j) start (h₁.continuousAt.comp hj.continuousAt) (read hx h₁) (read hy hn)
    hu iu (fun w hw => van w _ (rep_middle hw))
  refine ⟨A', u, v, fun g => ?_⟩
  have up : ∀ᶠ z in 𝓝 (0 : ℂ), π (p (u.map z)) ∈ U :=
    (hp.continuousAt.comp (p.continuous.continuousAt.comp u.iso.holAt.continuousAt)).eventually
      (show ∀ᶠ w in 𝓝 (π (p (u.map 0))), w ∈ U by rw [u.center]; exact hu)
  have down : ∀ᶠ z in 𝓝 (0 : ℂ), π (q (v.map z)) ∈ U :=
    (hp.continuousAt.comp (q.continuous.continuousAt.comp v.iso.holAt.continuousAt)).eventually
      (show ∀ᶠ w in 𝓝 (π (q (v.map 0))), w ∈ U by rw [v.center, ← eq]; exact hu)
  filter_upwards [up, down, both g] with z hu' hv' b
  dsimp only [Function.comp_apply] at b ⊢
  rw [← b.1, ← b.2]
  exact ⟨rep_middle hu', rep_middle hv'⟩

end SectionConjecture.LogBound.PlaneAnchor.Node
