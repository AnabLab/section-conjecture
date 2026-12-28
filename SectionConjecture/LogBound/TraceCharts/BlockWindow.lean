import SectionConjecture.LogBound.TraceCharts.SeedVertices
import SectionConjecture.LogBound.TraceCharts.MovingWindow

/-!
# The sampled bidisk of each room on the frame tower

Trmark 189–209 and 437–466. The angular variables at the actual
depths give one open polydisk around all samples. The room reads
the moving root at cusp vertices and zero elsewhere.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock

open SampleDisc VolumeComparison Puiseux Metric
open Real (exp)
open scoped Classical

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

variable [IsAlgClosed k] [IsDomain T]
  {c₀ : T} (R : SeedLine C p q P Q c₀)
  {F : SeedFrames R.cage.W} {b : ℕ} {e₀ : ℕ+}
  (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e₀.val)
  (j : J) {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

local notation "r" => R.seedRoom he j

local notation "N₁" => C.P.Cover B.ring

/-- The central map of the room at the selected seed vertex. -/
abbrev seedCentreMap := SheetAlgebras.central r (R.seedClear F b j)

theorem seedRoom_domain : IsDomain (r).D := by
  have := R.M.D.isDomain
  exact SheetAlgebras.isDomain r

theorem seedRes_above {Ω : Type} [CommRing Ω] {ψ : N₁ →+* Ω} (δ : Sol ψ (R.seedSheet he j)) :
    (δ.toRingHom.comp (R.seedRes he j)).comp (algebraMap (r).D (r).E) =
      ψ.comp (R.seedCentreMap he j) := by
  refine RingHom.ext fun d => ?_
  change δ (R.seedRes he j (algebraMap (r).D (r).E d)) = ψ (R.seedCentreMap he j d)
  rw [show R.seedRes he j = SheetAlgebras.res r (R.seedClear F b j) from rfl,
    SheetAlgebras.res_algebraMap, Sol.commutes]

/-- Simultaneously supply the denominator, the analytic family,
the central lift, and the nonzero peg at each sample. -/
theorem seedSampled_room {χ : N₁ →+* ℂ} (δ : Sol χ (R.seedSheet he j))
    {a : ℂ → R.M.D.R →+* ℂ} (ha₀ : a 0 = χ.comp R.coverBase)
    (ha : ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) →
      (∀ t, AnalyticAt ℂ (fun z => a z t) s) ∧
        VertexBounds R.M.centre R.M.line.holes H₀ L₀ (a s))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ i, H₀ * (1 + L₀) < W i →
      ‖scale e W i z‖ ^ (e i).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hκ : (e iκ).val = e₀.val)
    (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ) (ζ : Circle) :
    let u := a ∘ scale e W iσ
    let rot : ℂ := if R.M.centre j ∈ R.M.line.holes then ζ else 0
    let t := fun z => rot * scale e W iκ z
    let P := RoomMarks.baseFamily r u t (χ.comp (R.seedCentreMap he j))
    (∀ z ∈ ball 0 ρ, (shade R.M.line (R.M.centre j) (R.seedOrder e₀ j)).eval₂ (u z) (t z) ≠ 0) ∧
    (∀ f, ContinuousOn (fun z => u z f) (ball 0 ρ)) ∧
    (∀ f, AnalyticOnNhd ℂ (fun z => P z f) (ball 0 ρ)) ∧
    Nonempty (DiskSheets (r).E 0 ρ P) ∧
    (∀ x, δ (R.seedRes he j (algebraMap (r).D (r).E x)) = P 0 x) ∧
    ∀ θ : Λ → Circle, ∀ pt : (r).E →+* ℂ,
      (∀ x, pt (algebraMap (r).D (r).E x) = P (ray θ 1) x) → pt (r).peg ≠ 0 := by
  intro u rot t P
  have hrot : ‖rot‖ ≤ 1 := by unfold rot; split <;> simp
  have hd : rot = 0 ∨ R.seedOrder e₀ j = e iκ := by
    by_cases hj : R.M.centre j ∈ R.M.line.holes
    · right
      have h : R.M.centre j = R.M.cusp := (R.spread (F.level b)).centre_eq_cusp _ hj
      apply Subtype.ext
      simp only [seedOrder, h]
      exact hκ.symm
    · left
      simp [rot, hj]
  obtain ⟨hshade, hu, hp⟩ := RoomMarks.scaled_base r ha hr hσ hs hk hrot hd
    (χ.comp (R.seedCentreMap he j))
  have := R.seedRoom_domain he j
  refine ⟨hshade, hu, hp, RoomMarks.nonempty_sheets r (zero_lt_one.trans hρ) hp,
    fun x => ?_, fun θ pt hpt => ?_⟩
  · have h₀ : P 0 = χ.comp (R.seedCentreMap he j) :=
      RoomSheets.baseFamily_central r (R.seedClear F b j) u t _ χ
        (by simpa [u, scale_zero] using ha₀) (by simp [t, scale_zero])
    rw [h₀]
    exact RingHom.congr_fun (R.seedRes_above he j δ) x
  · have hn := hshade _ (maps_ray θ hρ (show (1 : ℂ) ∈ closedBall 0 1 by simp))
    refine RoomMarks.peg_ne_zero_of_above r (ht := hn) (fun x => ?_) (fun hj => ?_)
    · rw [hpt, show P (ray θ 1) = _ from RoomMarks.baseFamily_of_ne r u t _ hn]
    · change rot * scale e W iκ (ray θ 1) ≠ 0
      rw [scale_ray, one_mul]
      apply mul_ne_zero
      · simp [rot, hj]
      exact norm_pos_iff.mp ((rad_pos e W iκ).trans_eq (norm_tint e W θ iκ).symm)

end SeedLine

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c} {f : Pass R.cage.W (chart c).U}
  (F : BlockFrames R.cage a f)

local notation "N₁" => C.P.Cover B.ring
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))

variable (b : ℕ) (j : J) {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

local notation "r" => R.room F b j

/-- Simultaneously supply the denominator, the analytic family,
the central lift, and the nonzero peg at each sample. -/
theorem sampled_room {χ : N₁ →+* ℂ} (δ : Sol χ (R.sheet F b j))
    {a : ℂ → R.M.D.R →+* ℂ} (ha₀ : a 0 = χ.comp R.coverBase)
    (ha : ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) →
      (∀ t, AnalyticAt ℂ (fun z => a z t) s) ∧
        VertexBounds R.M.centre R.M.line.holes H₀ L₀ (a s))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ i, H₀ * (1 + L₀) < W i →
      ‖scale e W i z‖ ^ (e i).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hκ : (e iκ).val = Nat.card (Γ b))
    (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ) (ζ : Circle) :
    let u := a ∘ scale e W iσ
    let rot : ℂ := if R.M.centre j ∈ R.M.line.holes then ζ else 0
    let t := fun z => rot * scale e W iκ z
    let P := RoomMarks.baseFamily r u t (χ.comp (R.centreMap F b j))
    (∀ z ∈ ball 0 ρ, (shade R.M.line (R.M.centre j) (R.order b j)).eval₂ (u z) (t z) ≠ 0) ∧
    (∀ f, ContinuousOn (fun z => u z f) (ball 0 ρ)) ∧
    (∀ f, AnalyticOnNhd ℂ (fun z => P z f) (ball 0 ρ)) ∧
    Nonempty (DiskSheets (r).E 0 ρ P) ∧
    (∀ x, δ (R.res F b j (algebraMap (r).D (r).E x)) = P 0 x) ∧
    ∀ θ : Λ → Circle, ∀ pt : (r).E →+* ℂ,
      (∀ x, pt (algebraMap (r).D (r).E x) = P (ray θ 1) x) → pt (r).peg ≠ 0 :=
  R.toSeedLine.seedSampled_room (F := F.toSeedFrames)
    (e₀ := F.toSeedFrames.order b) dvd_rfl j δ ha₀ ha hρ hr hσ hκ hs hk ζ

end BlockModel
end SectionConjecture.LogBound.TraceCharts
