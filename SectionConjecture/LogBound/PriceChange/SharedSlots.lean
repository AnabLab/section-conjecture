import SectionConjecture.LogBound.PriceChange.ArrayRouting
import SectionConjecture.LogBound.PriceChange.ProfileSlots

/-!
# Sharing ordinary coordinates across wires

Trsync 35–49 and trchoice 199–207. Use one ordinary coordinate for
the scalar auxiliary and a bounded number for each passive profile.
An embedding separates arguments within one wire. Different wires
and markings may reuse the same coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit CAT VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink
open JointPlan LeafLinks RowLaws
open scoped Grid Alphabet Classical

local instance sharedSky : InterpolationSystem := recovery.sky
local instance sharedRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry) (i : Request h d × Test)

open Plant.Readings (count)

namespace SharedSlots

/-- Order, positive depth and the ordinary argument on the root circle. -/
abbrev Profile := ℕ+ × {s : ℝ // 0 < s} × Circle

variable (profiles : Finset Profile) (cap : ℕ)

/-- The extra ordinary slot is the scalar auxiliary. -/
abbrev Ordinary := Option (↥profiles × Fin cap)

/-- The three private coordinates are the scalar cusp, moving cusp and sample. -/
abbrev Coordinates := Option Bool ⊕ Ordinary profiles cap

theorem card_ordinary : Fintype.card (Ordinary profiles cap) = profiles.card * cap + 1 := by
  change Fintype.card (Option (↥profiles × Fin cap)) = _
  rw [Fintype.card_option, ProfileSlots.card]

theorem card : Fintype.card (Coordinates profiles cap) = 4 + profiles.card * cap := by
  change Fintype.card (Option Bool ⊕ Ordinary profiles cap) = _
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, card_ordinary]
  omega

/-- The passive data of the actual wire at a marking. -/
def profile (j : Fin (count Γ m i)) (t) (x : (v.pairAt i j).moving.Passive t) : Profile :=
  let w := (v.pairAt i j).moving
  ⟨(w.r t).e x.val, ⟨(w.r t).W x.val,
    w.commonDepths_pos_of_priced (v.pairAt i j).move.price t (.inr ⟨t, x⟩)⟩,
    (w.r t).phase x.val⟩

variable (hmem : ∀ j t x, profile v i j t x ∈ profiles)
    (hcap : ∀ j t, ∀ p ∈ profiles, Fintype.card {x // profile v i j t x = p} ≤ cap)

/-- A per-wire bound on the original arity suffices for the occurrence bound. -/
theorem cap_of_arity (h : ∀ j t, Fintype.card ((v.pairAt i j).moving.r t).A ≤ cap + 2)
    (j : Fin (count Γ m i)) (t) (p : Profile) :
    Fintype.card {x // profile v i j t x = p} ≤ cap := by
  apply ProfileSlots.occurrences_le cap (profile v i j) _ t p
  intro u
  rw [(v.pairAt i j).moving.card_passive]
  exact Nat.sub_le_iff_le_add.mpr (h j u)

/-- Number repeated arguments within this wire, leaving the scalar slot free. -/
def passive (j : Fin (count Γ m i)) (t) :
    (v.pairAt i j).moving.Passive t ↪ Ordinary profiles cap :=
  (ProfileSlots.assign profiles cap (profile v i j) (hmem j) (hcap j) t).trans
    Function.Embedding.some

theorem passive_ne_none (j : Fin (count Γ m i)) (t) (x : (v.pairAt i j).moving.Passive t) :
    passive v i profiles cap hmem hcap j t x ≠ none := by
  exact Option.some_ne_none _

def moving : Bool ↪ Coordinates profiles cap :=
  Function.Embedding.some.trans Function.Embedding.inl

def scalar : Bool ↪ Coordinates profiles cap where
  toFun
    | false => .inl none
    | true => .inr none
  inj' := by rintro (_ | _) (_ | _) h <;> first | rfl | cases h

/-- The ordinary arguments can be read before any private phase is chosen. -/
def phase (ω : Circle) : Ordinary profiles cap → Circle
  | none => ω
  | some (p, _) => p.val.2.2

theorem passive_phase (ω : Circle) (j : Fin (count Γ m i)) (t)
    (x : (v.pairAt i j).moving.Passive t) :
    phase profiles cap ω (passive v i profiles cap hmem hcap j t x) =
      ((v.pairAt i j).moving.r t).phase x.val := rfl

variable {v i} (c : v.CommonCusps i) (δ : {s : ℝ // 0 < s})

def orders : Coordinates profiles cap → ℕ+
  | .inl none => c.es
  | .inl (some false) => c.em
  | .inl (some true) => 1
  | .inr none => 1
  | .inr (some (p, _)) => p.val.1

def depths : Coordinates profiles cap → ℝ
  | .inl none => c.Ss
  | .inl (some false) => c.Sm
  | .inl (some true) => k ^ e i.1 i.2
  | .inr none => δ.val
  | .inr (some (p, _)) => p.val.2.1.val

theorem positive : ∀ y, 0 < depths profiles cap c δ y
  | .inl none => c.pos'
  | .inl (some false) => c.pos
  | .inl (some true) => Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_two.trans_le a.c.large)) _
  | .inr none => δ.property
  | .inr (some (p, _)) => p.val.2.1.property

theorem moving_orders (j : Fin (count Γ m i)) :
    orders profiles cap c ∘ moving profiles cap = (v.pairAt i j).moving.ℓ.e := by
  funext b
  cases b
  · exact (c.order j).symm
  · rfl

theorem moving_depths (j : Fin (count Γ m i)) :
    depths profiles cap c δ ∘ moving profiles cap = (v.pairAt i j).moving.ℓ.S := by
  funext b
  cases b
  · exact (c.height j).symm
  · exact (v.pairAt i j).power.symm

theorem scalar_orders (j : Fin (count Γ m i)) :
    orders profiles cap c ∘ scalar profiles cap = (v.pairAt i j).scalar.ℓ.e := by
  funext b
  cases b
  · exact (c.order' j).symm
  · rfl

theorem scalar_depths (j : Fin (count Γ m i)) (h : (v.pairAt i j).scalar.ℓ.S true = δ.val) :
    depths profiles cap c δ ∘ scalar profiles cap = (v.pairAt i j).scalar.ℓ.S := by
  funext b
  cases b
  · exact (c.height' j).symm
  · exact h.symm

theorem passive_orders (j : Fin (count Γ m i)) (t) (x : (v.pairAt i j).moving.Passive t) :
    orders profiles cap c (.inr (passive v i profiles cap hmem hcap j t x)) =
      ((v.pairAt i j).moving.r t).e x.val := rfl

theorem passive_depths (j : Fin (count Γ m i)) (t) (x : (v.pairAt i j).moving.Passive t) :
    depths profiles cap c δ (.inr (passive v i profiles cap hmem hcap j t x)) =
      ((v.pairAt i j).moving.r t).W x.val := rfl

end SharedSlots

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
