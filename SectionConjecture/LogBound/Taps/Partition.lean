import SectionConjecture.LogBound.Taps.Sum

/-!
# Transporting the partition taps

Lemma 21.4 (`lem:permfix`). Each partition is recorded on
its own leg. A permutation acting on all quotients gives the
required local operation even when some temperatures coincide.
The zero-site factor can include an arbitrary mode register.
-/

open Matrix

namespace SectionConjecture.LogBound.Taps

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped Classical Kronecker

/-- Labels at the common temperature and at the successive flag levels.
Only the recorded quotients and their positions are used below. -/
structure Flag (X : Type) where
  J : Type
  [idx : Fintype J]
  Q : J → Type
  [fin : ∀ j, Fintype (Q j)]
  [ne : ∀ j, Nonempty (Q j)]
  π : ∀ j, X → Q j
  base : ℝ
  site : J → ℝ

attribute [instance] Flag.idx Flag.fin Flag.ne

namespace Flag

variable {X Z : Type} (F : Flag X)

/-- Each partition has an induced permutation. -/
def Preserves (g : Equiv.Perm X) : Prop :=
  ∀ j, ∃ e : Equiv.Perm (F.Q j), ∀ x, e (F.π j x) = F.π j (g x)

variable [Fintype X] [Nonempty X]

/-- The heated part of the cloud, including the full label at the base. -/
abbrev layout : PortLayout where
  port := X × (∀ j, F.Q j)
  net := (Layout.atom F.base X).prod (Layout.pi fun j => Layout.atom (F.site j) (F.Q j))

/-- Attach all labels to the input, ignoring the mode. -/
def label (Z : Type) (u : X × Z) : F.layout.port :=
  (u.1, fun j => F.π j u.1)

/-- The tap radius is independent of the cardinalities and the number
of intermediate temperatures. -/
theorem radius {r : ℝ} (hb : |F.base| ≤ r) (hs : ∀ j, |F.site j| ≤ r) :
    F.layout.rad ≤ r := by
  rw [PortLayout.rad_le_iff]
  intro y hy
  rcases (PortLayout.mem_sites ..).mp hy with rfl | hy
  · rw [abs_zero]
    exact (abs_nonneg _).trans hb
  rcases Layout.supp_prod _ _ hy with h | h
  · have he : y = F.base := Layout.supp_atom _ _ h
    exact he.symm ▸ hb
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ h)
    have he : y = F.site j := Layout.supp_atom _ _ hj
    exact he.symm ▸ hs j

variable [DecidableEq X]

/-- The inverse permutation on every tap matches the source of
the permutation matrix on the hub. -/
theorem transport (g : Equiv.Perm X) (h : F.Preserves g) (B : Matrix Z Z ℂ) :
    ∃ s, F.layout.net.Local F.layout.net s ∧
      Carries (F.label Z) (g.pmat ℂ ⊗ₖ B) s := by
  choose q hq using h
  refine ⟨fun a => (g.symm a.1, fun j => (q j).symm (a.2 j)), ?_, ?_⟩
  · intro t a b e
    exact ⟨fun h => congrArg g.symm (e.1 h), fun j h => congrArg (q j).symm (e.2 j h)⟩
  · rintro ⟨x, z⟩ ⟨y, w⟩ hn
    have hxy : g.symm x = y := by
      by_contra hne
      simp [kroneckerMap_apply, Equiv.pmat_apply, hne] at hn
    subst y
    refine Prod.ext rfl (funext fun j => ?_)
    exact (q j).symm_apply_eq.mpr (by simp [label, hq])

/-- Arbitrary integral mode coefficients on a sum of partition
permutations give an expansion of the tapped generator. -/
theorem expand [HasFullValueGroup] [Fintype Z] [Nonempty Z] {Γ : Type} [Fintype Γ]
    (g : Γ → Equiv.Perm X) (B : Γ → Matrix Z Z ℂ)
    (hg : ∀ i, F.Preserves (g i)) (hb : ∀ i, EntrywiseNormBound (B i) 1) :
    Expansion (F.label Z) (∑ i, (g i).pmat ℂ ⊗ₖ B i) Γ := by
  choose s hs hcar using fun i => F.transport (g i) (hg i) (B i)
  refine ⟨_, s, rfl, fun i => ⟨?_, hs i, hcar i⟩⟩
  have he : (g i).pmat ℂ = probe (g i).symm := by
    ext a b
    rw [Equiv.pmat_apply, probe_apply]
  rw [he]
  simpa using (integral_probe (g i).symm).kronecker (hb i)

end Flag

end
end SectionConjecture.LogBound.Taps
