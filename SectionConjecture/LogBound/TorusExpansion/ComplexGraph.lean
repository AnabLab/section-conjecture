import OAI.NumberTheory.ShaAV.Analytic.At
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Evaluating the logarithm graph on a complex disc

Trperiod 946–969 and 1019–1026. Start with the identity of series
at the origin. Evaluate it on the whole time disc on which the
endpoint stays inside the polydisc of the logarithm. Take the
Taylor series of each displacement at the sampled time.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open OAI.NumberTheory.RankCircuits.EC MvPowerSeries

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

namespace ComplexGraph

variable {V : Type} {h : ℕ} (δ : V → PowerSeries ℂ)
  (slots : (Fin h ⊕ Fin h) ↪ V)
  (log : Fin h → MvPowerSeries (Fin h) ℂ)
  (t : Unit → ℂ)

/-- Value of the point displacement at the sample. -/
def value (i : V) : ℂ := w∞.sum (δ i) t

/-- The displacements for the jets at the sample. -/
def shift (i : V) : PowerSeries ℂ :=
  w∞.seriesAt (w∞.sum (δ i)) t - C (value δ t i)

/-- Subtract the Lie value in this branch at the sampled point. -/
def shiftedLog (j : Fin h) : MvPowerSeries (Fin h) ℂ :=
  w∞.seriesAt (w∞.sum (log j)) (fun i => value δ t (slots (.inl i))) -
    C (value δ t (slots (.inr j)))

variable {r : ℝ} {s : Fin h → ℝ}

theorem shift_zero (hc : ∀ i, w∞.Converges (fun _ : Unit => r) (δ i))
    (ht : t ∈ w∞.disc (fun _ => r)) (i : V) : constantCoeff (shift δ t i) = 0 := by
  rw [shift, map_sub, ((hc i).analytic.analyticAt ht).constantCoeff_seriesAt,
    constantCoeff_C, value, sub_self]

/-- The logarithm identity is valid on the whole prescribed disc,
without making the radius depend on the particular sample. -/
theorem on_disc (hc : ∀ i, w∞.Converges (fun _ : Unit => r) (δ i))
    (h₀ : ∀ i, constantCoeff (δ i) = 0) (hl : ∀ j, w∞.Converges s (log j))
    (hs : ∀ x ∈ w∞.disc (fun _ => r), (fun i => value δ x (slots (.inl i))) ∈ w∞.disc s)
    (he : ∀ j, subst (fun i => δ (slots (.inl i))) (log j) = δ (slots (.inr j)))
    (ht : t ∈ w∞.disc (fun _ => r)) (j : Fin h) :
    w∞.sum (log j) (fun i => value δ t (slots (.inl i))) = value δ t (slots (.inr j)) := by
  have eq := (hl j).sum_subst (fun i => hc (slots (.inl i)))
    (fun i => h₀ (slots (.inl i))) hs ht
  rw [he] at eq
  exact eq.symm

/-- D5. The time variable has one coordinate. The endpoint and Lie
displacements and the shifted logarithm have zero constant term.
The substitution identity holds for the entire series at the sample. -/
def Recenters : Prop :=
  ∀ {h : ℕ} (U : Set (Unit → ℂ)) (_ : IsOpen U) (t : Unit → ℂ) (_ : t ∈ U)
    (u Z : Fin h → (Unit → ℂ) → ℂ) (log : Fin h → (Fin h → ℂ) → ℂ)
    (_ : ∀ s ∈ U, ∀ i, w∞.AnalyticAt (u i) s)
    (_ : ∀ s ∈ U, ∀ j, w∞.AnalyticAt (Z j) s)
    (_ : ∀ s ∈ U, ∀ j, w∞.AnalyticAt (log j) (fun i => u i s))
    (_ : ∀ s ∈ U, ∀ j, log j (fun i => u i s) = Z j s),
    let x : Fin h → ℂ := fun i => u i t
    let du : Fin h → MvPowerSeries Unit ℂ := fun i => w∞.seriesAt (u i) t - C (x i)
    let dZ : Fin h → MvPowerSeries Unit ℂ := fun j => w∞.seriesAt (Z j) t - C (Z j t)
    let dlog : Fin h → MvPowerSeries (Fin h) ℂ :=
      fun j => w∞.seriesAt (log j) x - C (Z j t)
    (∀ i, constantCoeff (du i) = 0) ∧
      (∀ j, constantCoeff (dZ j) = 0) ∧
      (∀ j, constantCoeff (dlog j) = 0) ∧
      ∀ j, MvPowerSeries.subst du (dlog j) = dZ j

/-- Recenter the identity of the digit tower. The new Lie displacement
and the new logarithm both have the same constant removed. -/
theorem sample (recenter : Recenters)
    (ho : IsOpen (w∞.disc (fun _ : Unit => r)))
    (hc : ∀ i, w∞.Converges (fun _ : Unit => r) (δ i))
    (h₀ : ∀ i, constantCoeff (δ i) = 0) (hl : ∀ j, w∞.Converges s (log j))
    (hs : ∀ x ∈ w∞.disc (fun _ => r), (fun i => value δ x (slots (.inl i))) ∈ w∞.disc s)
    (he : ∀ j, subst (fun i => δ (slots (.inl i))) (log j) = δ (slots (.inr j)))
    (ht : t ∈ w∞.disc (fun _ => r)) :
    (∀ i, constantCoeff (shift δ t i) = 0) ∧
      (∀ j, constantCoeff (shiftedLog δ slots log t j) = 0) ∧
      ∀ j, subst (fun i => shift δ t (slots (.inl i))) (shiftedLog δ slots log t j) =
        shift δ t (slots (.inr j)) := by
  have h := recenter _ ho t ht
    (fun i => w∞.sum (δ (slots (.inl i)))) (fun j => w∞.sum (δ (slots (.inr j))))
    (fun j => w∞.sum (log j))
    (fun _ hx _ => (hc _).analytic.analyticAt hx)
    (fun _ hx _ => (hc _).analytic.analyticAt hx)
    (fun x hx j => (hl j).analytic.analyticAt (hs x hx))
    (fun x hx => on_disc δ slots log x hc h₀ hl hs he hx)
  exact ⟨shift_zero δ t hc ht, h.2.2⟩

end ComplexGraph
end
end SectionConjecture.LogBound.TorusExpansion
