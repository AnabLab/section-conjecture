import SectionConjecture.LogBound.Scales.Stages
import SectionConjecture.LogBound.Markings.Increase

/-!
# The full packet conclusion at the same scales as (12.2)

Use the return-bound window before restricting its requests to analytic
sheets. This gives the complete-fibre count for a finite type domain
over the fixed ground field, with the original approximation sequence.
-/

open Filter SAV
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound

noncomputable section

variable {p : ℕ} [Fact p.Prime]

namespace Approximation.Centres

open Inputs.SplitSheets

variable {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} (s : Centres x)

/-- The uniform bound before choosing a model or a set of requests. -/
def affinePackets (j : ℕ) (γ : ℝ) : Prop :=
  let K : ℝ := s.scale j
  ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2 < K ^ (1 - γ) * ρ ∧
    OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Packets (omega s.base K)
      (K ^ (1 - γ) * ρ) ρ

theorem affinePackets.toPacketAt {s : Centres x} {j : ℕ} {γ : ℝ}
    (h : s.affinePackets j γ) : s.PacketAt j γ 1 := by
  obtain ⟨ρ, hp, hu, hl, hg⟩ := h
  exact ⟨ρ, hp, hu, hl, fun _ _ _ C => C.good_of_packets hg⟩

/-- Use the same dyadic ball test as `Centres.packets` with the
desired smaller exponent directly in the window theorem. -/
theorem affinePackets_eventually
    (hx : ∀ i, x i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p]))
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < s.family.ξ / 4 / 2) :
    ∀ᶠ j in atTop, s.affinePackets j γ := by
  let δ := s.family.ξ / 4 / 2
  have hδ : δ < 1 := by unfold δ; linarith [s.family.hξ.2]
  have : Nonempty (Fin s.m) := ⟨⟨0, s.pos⟩⟩
  have halg : ∀ i, IsAlgebraic ℚ_[p] (s.base i) := by
    intro i
    obtain ⟨v, hv⟩ := s.base_local hx i
    rw [← hv]
    exact IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])
      (Algebra.IsAlgebraic.isAlgebraic v)
  have hw := padicWindows p _ s.base halg δ ⟨hγ.trans hγ', hδ⟩ γ ⟨hγ, hγ'⟩
  have ht : Tendsto (fun j => (s.scale j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp s.scales
  filter_upwards [dyadic_bound s.family, ht.eventually hw] with j hj hwj
  have hb : OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.BallBound
      s.base δ (s.scale j) := by
    have h := Subsingleton.elim (UniformSpace.Completion.algebra (PadicAlgCl p) ℤ)
      (Ring.toIntAlgebra ℂ_[p])
    intro d hd P hP hdP hc
    obtain ⟨z, hz, he⟩ := hj d hd P hP hdP hc
    rw [h] at he
    exact ⟨z, by simpa only [omega, neg_mul, base, scale] using hz, he⟩
  obtain ⟨ρ, hρ, hl, hwin⟩ := hwj hb
  exact ⟨ρ, hρ.1, hρ.2, hl, PacketBridge.holds _ ℂ_[p] _ _ _ hwin⟩

end Approximation.Centres

namespace Counterexample.Coordinates.Prepared.Stages

open AV Scales

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ}

/-- The affine packet property along the chosen subsequence. -/
def Affine (r : Stages f C₁) : Prop :=
  r.c₀ = 1 ∧ ∀ i, b.model.centres.affinePackets (r.round.index i) r.window.γ

theorem Affine.increase {r : Stages f C₁} (h : r.Affine) (d : ℕ) :
    (r.increase d).Affine := h

/-- Choose the window and the subsequence once, before increasing the
Kummer index or specifying a field of coefficients. -/
theorem choose_affine [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (f : b.Fixed) (C₁ : ℕ) (ha : m ≤ f.π.a) : ∃ r : Stages f C₁, r.Affine := by
  let s := b.model.centres
  have hh : 2 ≤ 2 * f.π.a := by have := x.positive; omega
  obtain ⟨w, hw⟩ := Scales.Window.choose (2 * f.π.a) C₁ hh
    (γ := s.family.ξ / 4 / 2) (by linarith [s.family.hξ.1]) (by linarith [s.family.hξ.2])
  have h := s.affinePackets_eventually (b.model.appended_local (c.input_local u))
    w.gamma.1 hw
  obtain ⟨r⟩ := Rounded.choose s.scales w.alpha_pos (f.good.and_eventually h)
  exact ⟨⟨w, 1, zero_lt_one, { r with
    good := fun i => ⟨(r.good i).1, (r.good i).2.toPacketAt⟩ }⟩,
      rfl, fun i => (r.good i).2⟩

end Counterexample.Coordinates.Prepared.Stages

end
end SectionConjecture.LogBound
