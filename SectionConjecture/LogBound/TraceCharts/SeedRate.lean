import SectionConjecture.LogBound.TraceCharts.SampledGate
import SectionConjecture.LogBound.TraceCharts.GateCloud
import SectionConjecture.LogBound.TraceCharts.SamplePath
import SectionConjecture.LogBound.TraceCharts.VertexGates

/-!
# A sample bound for a seed at a prescribed root order

Trmark 465–483 and trmean 217–250. All vertices of the walk are read
at the same point of the translated cover. The only use of the root
order is the power in the cusp coordinate and the chart of the seed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows
open Schanuel.ThermalPrice Groups FourierGates Arith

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
  {F : SeedFrames R.cage.W} {b b₀ : ℕ} {e₀ : ℕ+}
  (hord : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e₀.val)
  (h₀ : 1 ≤ b₀) (hi : b₀ ≤ b) (v : R.M.D.R →+* qbar)
  {H₀ L₀ : ℝ}

local notation "N₁" => C.P.Cover B.ring
local notation "group₀" => GL F.I (ZMod (2 ^ b))
local notation "lev₀" => R.seedLevel F b
local notation "M₀" => R.seedMarked hord h₀ hi v

/-- One bound on both signs, independent of the representation and the walk. -/
theorem sample_op {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} (hP : Growth P₀)
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ), 1 < ρ →
      (∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ j, H₀ * (1 + L₀) < W j →
        ‖scale e W j z‖ ^ (e j).val < exp (-H₀ * (1 + L₀))) →
      e iσ = 1 → H₀ * (1 + L₀) < W iσ → W iκ = K₀ →
      (e iκ).val = e₀.val →
      ∀ (χ : N₁ →+* ℂ) (δ : ∀ j, Sol χ (R.seedSheet hord j))
        (disc : ℂ → R.M.D.R →+* ℂ),
      R.seedDiscAt H₀ L₀ χ disc →
      (∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (disc s)) →
      ∀ {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀] {l : ℕ}
        (v' : R.M.D.R →+* qbar) (pr : Fin (l + 1) → J) (g : J → group₀)
        (q₀ : (lev₀).A →+* ℂ)
        (τ : qbar →+* ℂ) (act : (group₀) → Equiv.Perm Y₀)
        (d m : ℕ) (shear : Fin (l + 1) → Equiv.Perm Y₀) (ω : Circle)
        (θ : Λ → Circle) {N₀ d₀ : ℕ} (a : Fin N₀) (r : Fin d₀),
      let V := gate (M := R.seedMarked hord h₀ hi v') τ act d m shear fun j =>
        (lev₀).push (g (pr j)) (R.seedSample hord (pr j) (δ (pr j)) disc e W iσ iκ ρ
          (ω ^ r.val) (angles iσ a θ) q₀)
      let B := 8 * vertexRate M₀ τ d m B₀ (vertexBound H₀ L₀ K₀) ^ (3 * l)
      Op V.val B ∧ Op V⁻¹.val B := by
  let : IsDomain (R.M.D.bottom R.M.line R.M.cusp (F.level b₀)).A := R.M.D.isDomain
  obtain ⟨B₀, hB₀, h⟩ := vertex_gates M₀ R.M.centre hP hH hL hK.le
  refine ⟨B₀, hB₀, ?_⟩
  intro Λ _ _ e W iσ iκ ρ hρ hr hσ hs hk hκ χ δ disc hb hQ
    Y₀ _ _ l v' pr g q₀ τ act d m shear ω θ N₀ d₀ a r
  subst K₀
  let θ' := angles iσ a θ
  let ζ := ω ^ r.val
  let γ := fun j => (lev₀).push (g (pr j))
    (R.seedSample hord (pr j) (δ (pr j)) disc e W iσ iκ ρ ζ θ' q₀)
  have ht : ‖tint e W θ' iσ‖ < exp (-H₀ * (1 + L₀)) := by
    rw [norm_tint, rad, hσ]
    simpa [neg_mul] using hs
  have he (j) := R.seedSample_base_line hord (pr j) (δ (pr j)) disc hb
    hρ hr hσ hs hK hκ ζ θ' q₀
  refine h τ act d m shear pr γ _ (hQ _ ht) (hb.2 _ ht).2.2
    (fun _ => ((ζ : ℂ) * tint e W θ' iκ) ^ (e iκ).val) ?_ ?_ ?_
  · intro j _
    rw [norm_pow, norm_mul, Circle.norm_coe, one_mul, norm_tint, rad,
      ← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ (by exact_mod_cast (e iκ).pos.ne')]
  · intro j
    change ∀ x : R.M.D.R, γ j (Jet.origin R.M.line (lev₀) x) = disc (tint e W θ' iσ) x
    intro x
    unfold γ
    rw [Torsor.push_apply, Jet.origin, RingHom.comp_apply,
      ((lev₀).act (g (pr j))⁻¹).commutes]
    exact (he j).1 x
  · intro j
    change γ j (Jet.coord R.M.line (lev₀)) = _
    unfold γ
    rw [Torsor.push_apply, Jet.coord, ((lev₀).act (g (pr j))⁻¹).commutes]
    exact (he j).2

include v in
/-- The frame constant is absorbed before the day and replica are chosen. -/
theorem sample_cloud {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} (hP : Growth P₀)
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    {κ C₀ V₀ : ℝ} (hk : 2 ≤ κ) (hl : L₀ ≤ κ) (hC : 0 ≤ C₀) (hk' : K₀ ≤ C₀ * κ)
    (hV : 0 ≤ V₀) (l : ℕ) :
    ∀ᶠ b₁ in atTop, ∀ j {D₁ T₁ G₁ : ℝ}, PriceBounds.Orders κ b₁ j D₁ T₁ G₁ → G₁ ≤ κ ^ 8 →
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ), 1 < ρ →
      (∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ j, H₀ * (1 + L₀) < W j →
        ‖scale e W j z‖ ^ (e j).val < exp (-H₀ * (1 + L₀))) →
      e iσ = 1 → H₀ * (1 + L₀) < W iσ → W iκ = K₀ →
      (e iκ).val = e₀.val →
      ∀ (χ : N₁ →+* ℂ) (δ : ∀ j, Sol χ (R.seedSheet hord j))
        (disc : ℂ → R.M.D.R →+* ℂ),
      R.seedDiscAt H₀ L₀ χ disc →
      (∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (disc s)) →
      ∀ {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
        (v' : R.M.D.R →+* qbar) (pr : Fin (l + 1) → J) (g : J → group₀)
        (q₀ : (lev₀).A →+* ℂ)
        (τ : qbar →+* ℂ) (act : (group₀) → Equiv.Perm Y₀)
        (d m : ℕ) (shear : Fin (l + 1) → Equiv.Perm Y₀) (ω : Circle)
        (θ : Λ → Circle) {N₀ d₀ : ℕ} (a : Fin N₀) (r : Fin d₀),
      (d + m : ℝ) ≤ V₀ * (D₁ + T₁) →
      let V := gate (M := R.seedMarked hord h₀ hi v') τ act d m shear fun j =>
        (lev₀).push (g (pr j)) (R.seedSample hord (pr j) (δ (pr j)) disc e W iσ iκ ρ
          (ω ^ r.val) (angles iσ a θ) q₀)
      let B := exp (movingRate H₀ C₀ V₀ l * (units hk b₁ j).R / (units hk b₁ j).lam)
      Op V.val B ∧ Op V⁻¹.val B := by
  obtain ⟨B₀, hB₀, h⟩ := R.sample_op hord h₀ hi v hP hH hL hK
  have hK₀ : 0 ≤ K₀ := le_trans (by positivity) hK.le
  filter_upwards [vertexRate_cloud (M₀)
    hB₀ hH hL hk hl hC hK₀ hk' hV l] with b₁ hb₁
  intro j D₁ T₁ G₁ o hG Λ _ _ e W iσ iκ ρ hρ hr hσ hs he hκ χ δ disc hb hQ
    Y₀ _ _ v' pr g q₀ τ act d m shear ω θ N₀ d₀ a r hd
  obtain ⟨h₁, h₂⟩ :=
    h e W iσ iκ ρ hρ hr hσ hs he hκ χ δ disc hb hQ v' pr g q₀ τ act d m shear ω θ a r
  have h₃ := hb₁ j o hG τ d m hd
  exact ⟨h₁.mono h₃, h₂.mono h₃⟩

end SeedLine
end SectionConjecture.LogBound.TraceCharts
