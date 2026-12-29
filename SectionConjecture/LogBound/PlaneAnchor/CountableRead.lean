import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.Betti.Path

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Topology OAI.NumberTheory.Transcendence Analytic Betti

/-- Deleting countably many points still detects the marked classes in degree one. -/
theorem countable_read {X Y : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    [TopologicalSpace Y] (hd : ∀ x : X, 0 < cdim x)
    (j : C(Y, X)) (hj : IsInducing j) (hc : (Set.range j)ᶜ.Countable) :
    Function.Injective ((pull ℂ j).H 1) := by
  obtain ⟨hdense, -, hsurj⟩ := paths_removal hd j hj hc
  have := CManifold.lpc X
  intro a b hab
  refine loopValue_ext fun x p => ?_
  obtain ⟨q₀, hq₀⟩ := hdense.exists_mem_open (IsOpen.pathComponent x)
    ⟨x, mem_pathComponent_self x⟩
  let γ : Path (j q₀) x := (hq₀ : Joined x (j q₀)).somePath.symm
  rw [← loopValue_conj γ p]
  obtain ⟨r, hr⟩ := hsurj q₀ q₀ (Path.Homotopic.Quotient.mk ((γ.trans p).trans γ.symm))
  induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
  dsimp only at hr
  rw [← Path.Homotopic.Quotient.mk_map] at hr
  rw [← loopValue_homotopic (Path.Homotopic.Quotient.eq.mp hr), ← loopValue_pull,
    ← loopValue_pull, hab]

end SectionConjecture.LogBound.PlaneAnchor.Comb
