import SectionConjecture.LogBound.PriceChange.CommonPort
import SectionConjecture.LogBound.LeafLinks.Match
import SectionConjecture.LogBound.ArchOutput.IssuedWindow

/-!
# The common moving port on the issued row

Trsync 35–49 and trwindow 209–221. Match the two shared private
coordinates to the actual slots of the page. Each passive coordinate
uses the angle of its own wire. Only the ratio of depth to order
enters the radius of the complex argument.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving

noncomputable section

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison HodgeBounds HodgeBounds.FourierGates
open BoundaryCosts JointPlan LeafLinks
open scoped Classical

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k T ε : ℝ} (v : Moving ι k T ε)

section Page

variable {J L : Type} [Field L] (p₀ : Port J L .arch) (ψ : v.Variables ↪ J)
    (σ : qbar →+* ℂ) (E : J → ℕ+) (S : J → ℝ)

/-- The coefficient map of the moving unit is the identity on
the algebraic numbers. Pull back the arguments along its embedding
in the variables of the row. -/
theorem commonPort_pullback (θ : Spin) (y : J → Circle)
    (hσ : v.σ = σ) (hp : p₀.z = Puiseux.tint E S y)
    (hr : ∀ u, v.commonDepths u / (v.commonOrders u : ℕ) = S (ψ u) / (E (ψ u) : ℕ))
    (ha : ∀ b, θ b = y (ψ (.inl b)))
    (hb : ∀ j (x : v.Passive j), (v.r j).phase x.val = y (ψ (.inr ⟨j, x⟩))) :
    v.commonPort θ = ⟨σ.comp (RingHom.id qbar), p₀.z ∘ ψ⟩ := by
  have ht : v.commonPhase θ = y ∘ ψ := by
    funext u
    cases u with
    | inl b => exact ha b
    | inr x => exact hb x.1 x.2
  rw [commonPort, hσ, hp, ht]
  refine congrArg (Port.mk (f := .arch) σ) ?_
  funext u
  simp only [Puiseux.tint, Puiseux.rad, Function.comp_apply, hr]

variable {o o' d m m' n : ℕ} {H : Type}
    (a : RowLaws.Angles o d m) (e : Fin m ≃ H) (f : Bool → H)
    (p : Bool → Fin d) (r : Roots d n) (l : Fin n) (ω : Circle)
    (a' : RowLaws.Angles o' d m') (e' : Fin m' ≃ J)
    (x : UnitAddTorus (Fin o')) (z : UnitAddTorus (Fin d)) (i : ℕ)

local notation "φ" => privatePhases a e f p r l ω

/-- At every sample the two active angles on the original belt are
the angles at the two indicated private slots of this page. -/
theorem commonPort_page
    (hσ : v.σ = σ) (hp : p₀.z = Puiseux.tint E S (a'.tint e' (x, z)))
    (hr : ∀ u, v.commonDepths u / (v.commonOrders u : ℕ) = S (ψ u) / (E (ψ u) : ℕ))
    (hs : ∀ b, a'.slot (e'.symm (ψ (.inl b))) = finSumFinEquiv (.inr (p b)))
    (hw : ∀ b, a'.wind (e'.symm (ψ (.inl b))) = a.wind (e.symm (f b)))
    (ht : ∀ b, a'.shift (e'.symm (ψ (.inl b))) = a.shift (e.symm (f b)))
    (hb : ∀ j (u : v.Passive j),
      (v.r j).phase u.val = a'.tint e' (x, z) (ψ (.inr ⟨j, u⟩))) :
    v.commonPort (angles (φ).u (φ).j (z, (φ).α z * (φ).τ i)) =
      ⟨σ.comp (RingHom.id qbar), p₀.z ∘ ψ⟩ := by
  let axes : Bool ↪ J := ⟨fun b => ψ (.inl b), fun _ _ h => Sum.inl.inj (ψ.injective h)⟩
  exact v.commonPort_pullback p₀ ψ σ E S _ _ hσ hp hr
    (congrFun (page_angles a e f p r l ω a' e' axes hs hw ht x z i)) hb

end Page

section Issued

open ArchOutput PriceRows InternalSheets RowLaws SignedSamples

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q : ℝ} {c : Parameters}
    {ρ : Type} (G : MarkedRows hk b j n q (c.ordinary + c.privateDim))
    (x : PriceRows.Arch c b ρ) (ψ : v.Variables ↪ G.L)
    {o m t : ℕ} {H : Type}
    (a : RowLaws.Angles o c.privateDim m) (e : Fin m ≃ H) (f : Bool → H)
    (p : Bool → Fin c.privateDim) (r : Roots c.privateDim t) (l : Fin t) (ω : Circle)
    (z : UnitAddTorus (Fin c.privateDim)) (i : ℕ)

local notation "φ" => privatePhases a e f p r l ω

/-- The moving port and coefficient identities of `Columns.Charts.motion_eval`
at the issued row. The private angle can be supplied independently
of the ordinary angles. On the retained sample, `LeafLinks.sample_angle`
identifies it with `Planning.angle`. -/
theorem commonPort_issued
    (hz : x.2 = z) (hσ : v.σ = x.1.1.2)
    (hr : ∀ u, v.commonDepths u / (v.commonOrders u : ℕ) = G.S (ψ u) / (G.e (ψ u) : ℕ))
    (hs : ∀ b, G.slot (ψ (.inl b)) = finSumFinEquiv (.inr (p b)))
    (hw : ∀ b, G.wind (ψ (.inl b)) = a.wind (e.symm (f b)))
    (ht : ∀ b, G.shift (ψ (.inl b)) = a.shift (e.symm (f b)))
    (hb : ∀ j (u : v.Passive j),
      (v.r j).phase u.val = (palette G x).2 (ψ (.inr ⟨j, u⟩))) :
    (issuedPort G x).σ = x.1.1.2.comp G.ι ∧
      v.commonPort (angles (φ).u (φ).j (z, (φ).α z * (φ).τ i)) =
        ⟨x.1.1.2.comp (RingHom.id qbar), (issuedPort G x).z ∘ ψ⟩ := by
  subst z
  refine ⟨rfl, v.commonPort_page (issuedPort G x) ψ x.1.1.2 G.e G.S a e f p r l ω
    (Angles.ofVars G.slot G.wind G.shift) (Fintype.equivFin G.L).symm
    x.1.2.1 x.2 i hσ rfl hr ?_ ?_ ?_ hb⟩
  · simpa [Angles.ofVars] using hs
  · simpa [Angles.ofVars] using hw
  · simpa [Angles.ofVars] using ht

end Issued

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Moving
