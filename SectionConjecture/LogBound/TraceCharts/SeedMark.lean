import SectionConjecture.LogBound.TraceCharts.SeedDiscs
import SectionConjecture.LogBound.TraceCharts.ContinuedRay
import SectionConjecture.LogBound.TraceCharts.BlockWindow

/-!
# Continuation on a seed line with a prescribed central sheet

The two sampled arguments determine the endpoint of the continuation.
The ambient sets of slots and the radii need not agree.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport


namespace SeedLine

variable [IsAlgClosed k] [IsDomain T] {c₀ : T} (R : SeedLine C p q P Q c₀)
    {F : SeedFrames R.cage.W} {b₁ : ℕ} {e₀ : ℕ+}
    (he : Nat.card (GL F.I (ZMod (2 ^ b₁))) ∣ e₀.val) (j : J)
    {χ : C.P.Cover B.ring →+* ℂ} (δ : Sol χ (R.seedSheet he j))

local notation "r" => R.seedRoom he j

variable {Λ Λ' : Type} [Fintype Λ] [Fintype Λ'] {e : Λ → ℕ+} {W : Λ → ℝ}
  {e' : Λ' → ℕ+} {W' : Λ' → ℝ} {iσ iκ : Λ} {jσ jκ : Λ'} {H₀ L₀ ρ ρ' : ℝ}

/-- The endpoint on the chosen sheet. Only a cusp has a nonzero rotation. -/
def seedSample (b : ℂ → R.M.D.R →+* ℂ)
    (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ)
    (ζ : Circle) (θ : Λ → Circle) (q₀ : (R.seedLevel F b₁).A →+* ℂ) :
    (R.seedLevel F b₁).A →+* ℂ :=
  let rot : ℂ := if R.M.centre j ∈ R.M.line.holes then ζ else 0
  let t := fun w => rot * scale e W iκ w
  let P := RoomMarks.baseFamily r (b ∘ scale e W iσ) t (χ.comp (R.seedCentreMap he j))
  RoomMarks.continued r P ρ (δ.toRingHom.comp (R.seedRes he j)) q₀ (ray θ 1)

/-- Compare two slot layouts by the actual arguments, without identifying
the other slots or extending the law by a choice of branch. -/
theorem seedSample_congr (b : ℂ → R.M.D.R →+* ℂ)
    (hb : R.seedDiscAt H₀ L₀ χ b)
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hρ' : 1 < ρ')
    (hr' : ∀ z ∈ ball (0 : Λ' → ℂ) ρ', ∀ l, H₀ * (1 + L₀) < W' l →
      ‖scale e' W' l z‖ ^ (e' l).val < exp (-H₀ * (1 + L₀)))
    (hσ' : e' jσ = 1) (hs' : H₀ * (1 + L₀) < W' jσ) (hk' : H₀ * (1 + L₀) < W' jκ)
    (hκ : (e iκ).val = e₀.val)
    (hκ' : (e' jκ).val = e₀.val)
    (ζ : Circle) (θ : Λ → Circle) (θ' : Λ' → Circle)
    (hsame : tint e W θ iσ = tint e' W' θ' jσ) (ht : tint e W θ iκ = tint e' W' θ' jκ)
    (q₀ : (R.seedLevel F b₁).A →+* ℂ) :
    R.seedSample he j δ b e W iσ iκ ρ ζ θ q₀ =
      R.seedSample he j δ b e' W' jσ jκ ρ' ζ θ' q₀ := by
  have h := R.seedSampled_room he j δ hb.1
    (fun s h => (hb.2 s h).2) hρ hr hσ hκ hs hk ζ
  have h' := R.seedSampled_room he j δ hb.1
    (fun s h => (hb.2 s h).2) hρ' hr' hσ' hκ' hs' hk' ζ
  refine RoomMarks.continued_ray_congr r h.2.2.2.1.some h'.2.2.2.1.some
    hρ hρ' (δ.toRingHom.comp (R.seedRes he j)) h.2.2.2.2.1 h'.2.2.2.2.1 q₀ θ θ' ?_
  intro t _
  simp only [RoomMarks.baseFamily, Function.comp_apply, scale_ray, hsame, ht]

end SeedLine
end SectionConjecture.LogBound.TraceCharts
