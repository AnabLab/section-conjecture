import SectionConjecture.LogBound.PriceChange.Routing
import SectionConjecture.LogBound.PriceChange.ScalarPort

/-!
# The variables shared by all markings of a test

Trsync 35–49 and trwindow 209–221. The sampling variable and the
two cusp roots occupy three private slots. A marking retains a
separate ordinary variable for its scalar auxiliary angle and one
for each passive wire coordinate. The winds and shifts belong to
the slots of the bank, so every use of a shared root agrees.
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

local instance routingSky : InterpolationSystem := recovery.sky
local instance routingRecentering : GlobalRecentering := GlobalRecentering.holds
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

open Plant.Readings (count count_pos)

/-- A scalar auxiliary variable and all passive wire variables of each marking. -/
abbrev Ordinary := Σ j, Option (Σ t, (v.pairAt i j).moving.Passive t)

/-- The three private variables are the scalar cusp, the moving cusp
and the moving sampling variable, indexed by none, some false and some true. -/
abbrev layout := Option Bool ⊕ v.Ordinary i

/-- Only the two moving axes are shared across markings. -/
def movingMap (j : Fin (count Γ m i)) : (v.pairAt i j).moving.Variables ↪ v.layout i :=
  Function.Embedding.some.sumMap
    (Function.Embedding.some.trans (Function.Embedding.sigmaMk
      (β := fun l => Option (Σ t, (v.pairAt i l).moving.Passive t)) j))

/-- The scalar cusp is common, and its auxiliary variable is local. -/
def scalarMap (j : Fin (count Γ m i)) : Bool ↪ v.layout i where
  toFun
    | false => .inl none
    | true => .inr ⟨j, none⟩
  inj' := by rintro (_ | _) (_ | _) h <;> first | rfl | cases h

theorem card_ordinary :
    Fintype.card (v.Ordinary i) =
      ∑ j, ((∑ t, (Fintype.card ((v.pairAt i j).moving.r t).A - 2)) + 1) := by
  change Fintype.card (Σ j, Option (Σ t, (v.pairAt i j).moving.Passive t)) = _
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.card_option, Fintype.card_sigma]
  exact congrArg (· + 1) (Finset.sum_congr rfl fun t _ =>
    (v.pairAt i j).moving.card_passive t)

theorem card_layout : Fintype.card (v.layout i) = 3 + Fintype.card (v.Ordinary i) := by
  change Fintype.card (Option Bool ⊕ v.Ordinary i) = _
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_bool]

/-- The two orders and positive depths needed for the common cusps.
The moving sampling order is one and its depth is fixed by the request. -/
structure CommonCusps where
  em : ℕ+
  es : ℕ+
  Sm : ℝ
  Ss : ℝ
  pos : 0 < Sm
  pos' : 0 < Ss
  order : ∀ j, (v.pairAt i j).moving.ℓ.d = em
  order' : ∀ j, (v.pairAt i j).scalar.ℓ.d = es
  height : ∀ j, (v.pairAt i j).moving.ℓ.S false = Sm
  height' : ∀ j, (v.pairAt i j).scalar.ℓ.S false = Ss

namespace CommonCusps

variable {v i} (c : CommonCusps v i)

def orders : v.layout i → ℕ+
  | .inl none => c.es
  | .inl (some false) => c.em
  | .inl (some true) => 1
  | .inr ⟨_, none⟩ => 1
  | .inr ⟨j, some x⟩ => (v.pairAt i j).moving.commonOrders (.inr x)

def depths : v.layout i → ℝ
  | .inl none => c.Ss
  | .inl (some false) => c.Sm
  | .inl (some true) => k ^ e i.1 i.2
  | .inr ⟨j, none⟩ => (v.pairAt i j).scalar.ℓ.S true
  | .inr ⟨j, some x⟩ => (v.pairAt i j).moving.commonDepths (.inr x)

theorem positive : ∀ y, 0 < c.depths y
  | .inl none => c.pos'
  | .inl (some false) => c.pos
  | .inl (some true) => Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_two.trans_le a.c.large)) _
  | .inr ⟨j, none⟩ => (v.pairAt i j).scalar_depth_pos true
  | .inr ⟨j, some x⟩ => (v.pairAt i j).moving.commonDepths_pos_of_priced
      (v.pairAt i j).move.price x.1 (.inr x)

theorem moving_orders (j : Fin (count Γ m i)) :
    c.orders ∘ v.movingMap i j = (v.pairAt i j).moving.commonOrders := by
  funext x
  rcases x with (_ | _) | x
  · exact (c.order j).symm
  · rfl
  · rfl

theorem scalar_orders (j : Fin (count Γ m i)) :
    c.orders ∘ v.scalarMap i j = (v.pairAt i j).scalar.ℓ.e := by
  funext x
  cases x
  · exact (c.order' j).symm
  · rfl

theorem moving_depths (j : Fin (count Γ m i)) :
    c.depths ∘ v.movingMap i j = (v.pairAt i j).moving.commonDepths := by
  funext x
  rcases x with (_ | _) | x
  · exact (c.height j).symm
  · exact (v.pairAt i j).power.symm
  · rfl

theorem scalar_depths (j : Fin (count Γ m i)) :
    c.depths ∘ v.scalarMap i j = (v.pairAt i j).scalar.ℓ.S := by
  funext x
  cases x
  · exact (c.height' j).symm
  · rfl

theorem moving_ratio (j : Fin (count Γ m i)) (u : (v.pairAt i j).moving.Variables) :
    (v.pairAt i j).moving.commonDepths u / ((v.pairAt i j).moving.commonOrders u : ℕ) =
      c.depths (v.movingMap i j u) / (c.orders (v.movingMap i j u) : ℕ) := by
  rw [← c.moving_depths j, ← c.moving_orders j]
  rfl

theorem scalar_ratio (j : Fin (count Γ m i)) (u : Bool) :
    (v.pairAt i j).scalar.ℓ.S u / ((v.pairAt i j).scalar.ℓ.e u : ℕ) =
      c.depths (v.scalarMap i j u) / (c.orders (v.scalarMap i j u) : ℕ) := by
  rw [← c.scalar_depths j, ← c.scalar_orders j]
  rfl

end CommonCusps

open PriceRows

/-- Private slots are shared across the markings of this test. The
remaining slots are distinct ordinary coordinates. -/
structure Slots (o n : ℕ) where
  ordinary : v.Ordinary i ↪ Fin o
  active : Option Bool ↪ Fin n
  wind : v.layout i → ℕ+
  shift : v.layout i → Circle

variable {o n : ℕ}

/-- Allocate distinct slots whenever the two products of circles have
enough coordinates. The three shared variables require three private slots. -/
def slotsOfCard (ho : Fintype.card (v.Ordinary i) ≤ o) (hn : 3 ≤ n)
    (wind : v.layout i → ℕ+) (shift : v.layout i → Circle) : Slots v i o n where
  ordinary := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ho)
  active := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by rw [Fintype.card_option, Fintype.card_bool]; exact hn))
  wind := wind
  shift := shift

namespace Slots

variable {v i} (s : Slots v i o n)

/-- The private coordinates occupy the right summand in the product of tori. -/
def slot : v.layout i ↪ Fin (o + n) :=
  ((s.active.sumMap s.ordinary).trans (Equiv.sumComm _ _).toEmbedding).trans
    finSumFinEquiv.toEmbedding

abbrev angles := Angles.ofVars (o := o) (d := n) s.slot s.wind s.shift

abbrev scalarRoot : Roots n 1 :=
  privateRoot s.angles (Fintype.equivFin _ (.inl none)) (s.active none)

/-- Read a local coordinate at the original ordinary arguments. -/
def read (x : UnitAddTorus (Fin o)) (l : v.Ordinary i) :=
  s.shift (.inr l) * ((x (s.ordinary l)).toCircle ^ (s.wind (.inr l) : ℕ))

abbrev tint (x : UnitAddTorus (Fin o)) (z : UnitAddTorus (Fin n)) :=
  s.angles.tint (Fintype.equivFin _).symm (x, z)

theorem tint_ordinary (x : UnitAddTorus (Fin o)) (z : UnitAddTorus (Fin n))
    (l : v.Ordinary i) : s.tint x z (.inr l) = s.read x l := by
  have h := s.angles.tint_apply (Fintype.equivFin _).symm (x, z)
    (Fintype.equivFin (v.layout i) (.inr l))
  simp only [angles, Angles.ofVars, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Equiv.symm_apply_apply, Function.comp_apply] at h
  rw [show s.slot (.inr l) = finSumFinEquiv (.inl (s.ordinary l)) from rfl, join_left] at h
  exact h

theorem tint_private (x : UnitAddTorus (Fin o)) (z : UnitAddTorus (Fin n))
    (l : Option Bool) :
    s.tint x z (.inl l) = s.angles.shift (Fintype.equivFin _ (.inl l)) *
      ((z (s.active l)).toCircle ^ (s.angles.wind (Fintype.equivFin _ (.inl l)) : ℕ)) := by
  have h := s.angles.tint_apply (Fintype.equivFin _).symm (x, z)
    (Fintype.equivFin (v.layout i) (.inl l))
  have hslot : s.angles.slot (Fintype.equivFin _ (.inl l)) =
      finSumFinEquiv (.inr (s.active l)) := by
    simp only [angles, Angles.ofVars, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    rfl
  rw [Equiv.symm_apply_apply, hslot, join_right] at h
  exact h

theorem moving_slot (j : Fin (count Γ m i)) (b : Bool) :
    s.slot (v.movingMap i j (.inl b)) = finSumFinEquiv (.inr (s.active (some b))) := rfl

theorem moving_wind (j : Fin (count Γ m i)) (b : Bool) :
    s.wind (v.movingMap i j (.inl b)) =
      s.angles.wind (Fintype.equivFin _ (.inl (some b))) := by
  simp [angles, Angles.ofVars]
  rfl

theorem moving_shift (j : Fin (count Γ m i)) (b : Bool) :
    s.shift (v.movingMap i j (.inl b)) =
      s.angles.shift (Fintype.equivFin _ (.inl (some b))) := by
  simp [angles, Angles.ofVars]
  rfl

theorem scalar_slot (j : Fin (count Γ m i)) :
    s.slot (v.scalarMap i j false) = finSumFinEquiv (.inr (s.scalarRoot.slot 0)) := rfl

theorem scalar_wind (j : Fin (count Γ m i)) :
    s.wind (v.scalarMap i j false) = s.scalarRoot.wind 0 := by
  simp [scalarRoot, privateRoot, angles, Angles.ofVars]
  rfl

theorem scalar_shift (j : Fin (count Γ m i)) (ω : Circle) :
    s.shift (v.scalarMap i j false) = s.scalarRoot.shift ω 0 := by
  simp [scalarRoot, privateRoot, angles, Angles.ofVars]
  rfl

end Slots

variable (s : Slots v i o n)

/-- The scalar auxiliary angle is read once, before the private phases vary. -/
def phases (x : UnitAddTorus (Fin o)) (j : Fin (count Γ m i)) : Phases n :=
  privatePhases s.angles (Fintype.equivFin _).symm (fun b => .inl (some b))
    (fun b => s.active (some b)) s.scalarRoot 0 (s.read x ⟨j, none⟩)

theorem phases_fixed (x : UnitAddTorus (Fin o)) (j : Fin (count Γ m i)) :
    let φ := v.phases i s x j
    ∀ u t, φ.u.shift u φ.j = φ.u.shift t φ.j := fun _ _ => rfl

variable (c : v.CommonCusps i)

/-- The same port as the colours of the marked rows, expressed
before selecting a window or a strike. -/
abbrev bankPort {K : Type} [Field K] (φ : K →+* qbar) (σ : qbar →+* ℂ)
    (x : UnitAddTorus (Fin o)) (z : UnitAddTorus (Fin n)) : Port (v.layout i) K .arch :=
  Port.tinted (σ.comp φ) c.orders c.depths (s.tint x z)

set_option maxHeartbeats 400000 in
/-- Restrict the palette at both preparations. Only the ordinary
angles appear in the passive readings. All private phases, rotations
of the board and choices of the common shifts are allowed. -/
theorem bankPort_reads {K : Type} [Field K] (φ : K →+* qbar) (σ : qbar →+* ℂ)
    (x : UnitAddTorus (Fin o)) (z : UnitAddTorus (Fin n))
    (j : Fin (count Γ m i)) (day : ℕ)
    (hσ : (v.pairAt i j).moving.σ = σ)
    (hχ : (v.pairAt i j).scalar.place = σ.comp (v.pairAt i j).scalar.φ)
    (hp : ∀ t (u : (v.pairAt i j).moving.Passive t),
      ((v.pairAt i j).moving.r t).phase u.val = s.read x ⟨j, some ⟨t, u⟩⟩) :
    let p := v.bankPort i s c φ σ x z
    let F := v.phases i s x j
    let w := v.pairAt i j
    p.σ = σ.comp φ ∧
      w.moving.commonPort (BoundaryCosts.angles F.u F.j (z, F.α z * F.τ day)) =
        ⟨σ.comp (RingHom.id qbar), p.z ∘ v.movingMap i j⟩ ∧
      w.scalar.ℓ.port w.scalar.place (BoundaryCosts.angles F.u' F.j' (z, F.θ)) =
        ⟨σ.comp w.scalar.φ, p.z ∘ v.scalarMap i j⟩ := by
  intro p F w
  refine ⟨rfl, ?_, ?_⟩
  · refine w.moving.commonPort_page p (v.movingMap i j) σ c.orders c.depths
      s.angles (Fintype.equivFin _).symm (fun b => .inl (some b))
      (fun b => s.active (some b)) s.scalarRoot 0 (s.read x ⟨j, none⟩)
      s.angles (Fintype.equivFin _).symm x z day hσ rfl (c.moving_ratio j)
      ?_ ?_ ?_ ?_
    · simpa [Slots.angles, Angles.ofVars] using s.moving_slot j
    · simpa [Slots.angles, Angles.ofVars] using s.moving_wind j
    · simpa [Slots.angles, Angles.ofVars] using s.moving_shift j
    · exact fun t u => (hp t u).trans (s.tint_ordinary x z _).symm
  · have ha : BoundaryCosts.angles F.u' F.j' (z, F.θ) = s.tint x z ∘ v.scalarMap i j := by
      funext b
      cases b with
      | true => exact (s.tint_ordinary x z ⟨j, none⟩).symm
      | false => exact (s.tint_private x z none).symm
    change (v.pairAt i j).scalar.ℓ.port (v.pairAt i j).scalar.place _ = _
    rw [ha, hχ]
    refine congrArg (Port.mk (f := .arch) (σ.comp (v.pairAt i j).scalar.φ)) ?_
    funext b
    simp only [p, Port.tinted, Puiseux.tint, Puiseux.rad, Function.comp_apply,
      c.scalar_ratio j]

section Routing

variable {K : Type} [Field K] [NumberField K]

/-- All physical banks at this test use the same two cusp variables.
The ordinary and private slots are fixed before selecting a day. -/
def routing (φ : K →+* qbar) (cover : v.FieldCover i φ) (c : v.CommonCusps i)
    (s : Slots v i o n) : Installation.Routing v i (v.layout i) K (o + n) where
  φ := φ
  cover := cover
  p := c.orders
  ψ := v.movingMap i
  χ := v.scalarMap i
  he := c.moving_orders
  he' := c.scalar_orders
  S := c.depths
  depth := c.positive
  x := .inl (some false)
  y := .inl none
  hx _ := rfl
  hy _ := rfl
  hr j := c.moving_ratio j (.inl false)
  hr' j := c.scalar_ratio j false
  slot := s.slot
  wind := s.wind
  shift := s.shift

variable {v i}

/-- Sharing the two poles forces the cusp profile. In particular,
agreeing only on the ratios would not ensure equality of the orders. -/
def Installation.Routing.cusps {Y : Type} (r : Installation.Routing v i Y K o) :
    v.CommonCusps i := by
  have hm (j : Fin (count Γ m i)) : (v.pairAt i j).moving.ℓ.d = r.p r.x := by
    rw [← r.hx j]
    exact (congrFun (r.he j) (.inl false)).symm
  have hs (j : Fin (count Γ m i)) : (v.pairAt i j).scalar.ℓ.d = r.p r.y := by
    rw [← r.hy j]
    exact (congrFun (r.he' j) false).symm
  refine ⟨r.p r.x, r.p r.y, r.S r.x, r.S r.y, r.depth _, r.depth _, hm, hs, ?_, ?_⟩
  · intro j
    have h := r.hr j
    change (v.pairAt i j).moving.ℓ.S false / ((v.pairAt i j).moving.ℓ.d : ℕ) = _ at h
    rwa [hm j, div_left_inj' (by positivity)] at h
  · intro j
    have h := r.hr' j
    change (v.pairAt i j).scalar.ℓ.S false / ((v.pairAt i j).scalar.ℓ.d : ℕ) = _ at h
    rwa [hs j, div_left_inj' (by positivity)] at h

end Routing

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
