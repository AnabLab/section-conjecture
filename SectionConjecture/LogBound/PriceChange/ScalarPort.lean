import SectionConjecture.LogBound.PriceChange.PagePort

/-!
# Both leaf ports of one physical row

Trsync 35–49 and trwindow 209–221. On the scalar branch the
first angle is fixed and the cusp uses the private root with its
shift evaluated at that same angle. Match both branches at the
coefficient embedding and the arguments of a single issued row.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison HodgeBounds HodgeBounds.FourierGates
open BoundaryCosts JointPlan LeafLinks
open ArchOutput PriceRows InternalSheets RowLaws SignedSamples
open scoped Classical

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

namespace Program

variable {k η T ε : ℝ} (v : Program k η T ε)
    {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q : ℝ} {c : Parameters}
    {ρ : Type} (G : MarkedRows hk b j n q (c.ordinary + c.privateDim))
    (x : PriceRows.Arch c b ρ) (ξ : Bool ↪ G.L) (χ : v.K →+* qbar)
    {t : ℕ} (r : Roots c.privateDim t) (l : Fin t) (ω : Circle)
    (z : UnitAddTorus (Fin c.privateDim))

/-- The scalar input to `pairedUnits_eval`. The embedding needs to
agree on the scalar field and the radius uses its own root order. -/
theorem scalarPort_issued (hz : x.2 = z) (hχ : v.place = x.1.1.2.comp χ)
    (hr : ∀ u, v.ℓ.S u / (v.ℓ.e u : ℕ) = G.S (ξ u) / (G.e (ξ u) : ℕ))
    (hω : ω = (palette G x).2 (ξ true))
    (hs : G.slot (ξ false) = finSumFinEquiv (.inr (r.slot l)))
    (hw : G.wind (ξ false) = r.wind l) (ht : G.shift (ξ false) = r.shift ω l) :
    v.ℓ.port v.place (angles r l (z, ω)) =
      ⟨x.1.1.2.comp χ, (issuedPort G x).z ∘ ξ⟩ := by
  have h : angles r l (z, ω) = (palette G x).2 ∘ ξ := by
    subst z
    funext u
    cases u with
    | true => exact hω
    | false =>
      rw [Function.comp_apply, palette_apply, hs, hw, ht, RowLaws.join_right]
      rfl
  rw [h, hχ]
  refine congrArg (Port.mk (f := .arch) (x.1.1.2.comp χ)) ?_
  funext u
  simp only [issuedPort, Port.tinted, Puiseux.tint, Puiseux.rad, Function.comp_apply, hr]

end Program

namespace ArchSlice.Paired

open OAI.AlgebraicGeometry.ZilberPink Schanuel Filter
open Presentation CAT Circuit HodgeBounds.DiagramBounds
open Construction Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance scalarPortSky : InterpolationSystem := recovery.sky

variable [OriginalSpaceLaws] {k η T ε t H : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {price : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {s : ThermalSamples.Sample k U τ price} [s.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws s.c.fuel.C)]
    {I : s.c.fuel.SynchronizedShift s.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {M : ℕ} (v : ArchSlice.Paired s ι I w η T ε t H M)
    {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q : ℝ} {c : Parameters}
    {ρ : Type} (G : MarkedRows hk b j n q (c.ordinary + c.privateDim))
    (x : PriceRows.Arch c b ρ) (ψ : v.moving.Variables ↪ G.L)
    (ξ : Bool ↪ G.L) (χ : v.scalar.K →+* qbar)
    {o m t' : ℕ} {Y : Type}
    (a : RowLaws.Angles o c.privateDim m) (e : Fin m ≃ Y) (f : Bool → Y)
    (p : Bool → Fin c.privateDim) (r : Roots c.privateDim t') (l : Fin t') (ω : Circle)
    (z : UnitAddTorus (Fin c.privateDim)) (i : ℕ)

local notation "φ" => privatePhases a e f p r l ω

/-- The three port identities for the actual moving and scalar readings
on one page. Both pull back the arguments of the very same row. -/
theorem issued_ports
    (hz : x.2 = z) (hσ : v.moving.σ = x.1.1.2) (hχ : v.scalar.place = x.1.1.2.comp χ)
    (hr : ∀ u, v.moving.commonDepths u / (v.moving.commonOrders u : ℕ) =
      G.S (ψ u) / (G.e (ψ u) : ℕ))
    (hs : ∀ b, G.slot (ψ (.inl b)) = finSumFinEquiv (.inr (p b)))
    (hw : ∀ b, G.wind (ψ (.inl b)) = a.wind (e.symm (f b)))
    (ht : ∀ b, G.shift (ψ (.inl b)) = a.shift (e.symm (f b)))
    (hb : ∀ j (u : v.moving.Passive j),
      (v.moving.r j).phase u.val = (palette G x).2 (ψ (.inr ⟨j, u⟩)))
    (hr' : ∀ u, v.scalar.ℓ.S u / (v.scalar.ℓ.e u : ℕ) = G.S (ξ u) / (G.e (ξ u) : ℕ))
    (hω : ω = (palette G x).2 (ξ true))
    (hs' : G.slot (ξ false) = finSumFinEquiv (.inr (r.slot l)))
    (hw' : G.wind (ξ false) = r.wind l) (ht' : G.shift (ξ false) = r.shift ω l) :
    (issuedPort G x).σ = x.1.1.2.comp G.ι ∧
      v.moving.commonPort (angles (φ).u (φ).j (z, (φ).α z * (φ).τ i)) =
        ⟨x.1.1.2.comp (RingHom.id qbar), (issuedPort G x).z ∘ ψ⟩ ∧
      v.scalar.ℓ.port v.scalar.place (angles (φ).u' (φ).j' (z, (φ).θ)) =
        ⟨x.1.1.2.comp χ, (issuedPort G x).z ∘ ξ⟩ := by
  obtain ⟨hp, hx⟩ := v.moving.commonPort_issued G x ψ a e f p r l ω z i hz hσ hr hs hw ht hb
  exact ⟨hp, hx, v.scalar.scalarPort_issued G x ξ χ r l ω z hz hχ hr' hω hs' hw' ht'⟩

end ArchSlice.Paired

end
end SectionConjecture.LogBound.SeedEstimates
