import SectionConjecture.LogBound.PriceChange.RoleSlots
import SectionConjecture.LogBound.PriceChange.MovingChart
import SectionConjecture.LogBound.SeedEstimates.IssuedWire

/-!
# Issued wires on the common and arc alphabets

Trsync 33–49 and trchoice 6–10. Install the same ordinary arguments
on every issued wire. The corrected chart adjoins time and the errors.
The moving wires do not need the ramp or the scalar coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open HodgeBounds.FourierGates
open HodgeBounds.CompositeHeights (Airy)
open Transport VolumeComparison Puiseux MarkedCharts MovingGates
open TorusCharts TraceCharts SAV AV Vertical
open PriceRows RowLaws
open scoped Classical

namespace PriceChange.RoleSlots

variable {Δ : Type} {o n : ℕ}

/-- Positive cusp and auxiliary depths and the coefficients of the
linear and time depths. The sampling exponent is supplied per test. -/
structure Depths where
  Sm : {r : ℝ // 0 < r}
  Ss : {r : ℝ // 0 < r}
  auxiliary : {r : ℝ // 0 < r}
  deep : {r : ℝ // 0 < r}
  delta : {r : ℝ // 0 < r}
  error : {r : ℝ // 0 < r}
  time : {r : ℝ // 0 < r}
  a : ℝ

namespace Depths

variable (d : Depths) (k s : ℝ)

def common : Common Δ → ℝ
  | .inl none => d.Ss
  | .inl (some false) => d.Sm
  | .inl (some true) => k ^ s
  | .inr (.inl _) => d.delta.val * k
  | .inr (.inr (.inl false)) => d.deep.val * k
  | .inr (.inr (.inl true)) => k ^ s
  | .inr (.inr (.inr _)) => d.auxiliary

def arc : Arc Δ → ℝ
  | .inl none => d.time.val * k ^ d.a
  | .inl (some _) => d.error.val * k
  | .inr y => d.common k s y

theorem common_pos (hk : 0 < k) : ∀ y : Common Δ, 0 < d.common k s y
  | .inl none => d.Ss.property
  | .inl (some false) => d.Sm.property
  | .inl (some true) => Real.rpow_pos_of_pos hk _
  | .inr (.inl _) => mul_pos d.delta.property hk
  | .inr (.inr (.inl false)) => mul_pos d.deep.property hk
  | .inr (.inr (.inl true)) => Real.rpow_pos_of_pos hk _
  | .inr (.inr (.inr _)) => d.auxiliary.property

theorem arc_pos (hk : 0 < k) : ∀ y : Arc Δ, 0 < d.arc k s y
  | .inl none => mul_pos d.time.property (Real.rpow_pos_of_pos hk _)
  | .inl (some _) => mul_pos d.error.property hk
  | .inr y => d.common_pos k s hk y

/-- The last hypothesis of `issuedWire_issued` for the common substitution. -/
theorem common_passive {c : ℝ} (hc : c ≤ d.delta.val)
    (T : Option Nat.Primes → Finset (Bool ⊕ Δ)) :
    ∀ j, j ≠ wireAxes.sigma → j ≠ wireAxes.cusp →
      d.common k s (wire j) = k ^ s ∨ (∃ b ≥ c, d.common k s (wire j) = b * k) ∨
        (∃ b ≥ c, d.common k s (wire j) = b * k ^ d.a) ∨
          j ∈ T none ∧ 0 < d.common k s (wire j) := by
  rintro ((_ | _) | j) h₁ h₂
  · exact (h₂ rfl).elim
  · exact (h₁ rfl).elim
  · exact Or.inr (Or.inl ⟨_, hc, rfl⟩)

/-- The same classification after adding the actual time and error slots. -/
theorem arc_passive {c : ℝ} (hc : c ≤ d.delta.val) (he : c ≤ d.error.val)
    (ht : c ≤ d.time.val) (T : Option Nat.Primes → Finset (Option Δ ⊕ Bool ⊕ Δ)) :
    let a := (wireAxes (Δ := Δ)).right (Option Δ)
    ∀ j, j ≠ a.sigma → j ≠ a.cusp →
      d.arc k s (arcWire j) = k ^ s ∨ (∃ b ≥ c, d.arc k s (arcWire j) = b * k) ∨
        (∃ b ≥ c, d.arc k s (arcWire j) = b * k ^ d.a) ∨
          j ∈ T none ∧ 0 < d.arc k s (arcWire j) := by
  intro a
  rintro ((_ | j) | ((_ | _) | j)) h₁ h₂
  · exact Or.inr (Or.inr (Or.inl ⟨_, ht, rfl⟩))
  · exact Or.inr (Or.inl ⟨_, he, rfl⟩)
  · exact (h₂ rfl).elim
  · exact (h₁ rfl).elim
  · exact Or.inr (Or.inl ⟨_, hc, rfl⟩)

end Depths

namespace Slots

variable (s : Slots Δ o n) (wind : Arc Δ → ℕ+) (shift : Arc Δ → Circle)
    (x : UnitAddTorus (Fin o))

/-- The two active axes are overwritten by `Wire.palette`. Keep all
ordinary inputs at their original arguments on the fixed torus. -/
def phase : Arc Δ → Circle
  | .inl j => s.read wind shift x (.inl j)
  | .inr (.inl _) => 1
  | .inr (.inr j) => s.read wind shift x (.inr j)

theorem phase_ordinary (j : R₁ Δ) :
    s.phase wind shift x (ordinaryRole j) = s.read wind shift x j := by
  cases j <;> rfl

theorem phase_arc [Fintype Δ] (z : UnitAddTorus (Fin n)) (j : R₁ Δ) :
    (Angles.ofVars (o := o) (d := n) s.arc wind shift).tint
      (Fintype.equivFin _).symm (x, z) (ordinaryRole j) =
        s.phase wind shift x (ordinaryRole j) :=
  (s.tint_ordinary wind shift x z j).trans (s.phase_ordinary wind shift x j).symm

theorem phase_common [Fintype Δ] (z : UnitAddTorus (Fin n)) (j : R₀ Δ) :
    (Angles.ofVars (o := o) (d := n) s.common (wind ∘ shared) (shift ∘ shared)).tint
      (Fintype.equivFin _).symm (x, z) (.inr j) =
        s.phase wind shift x (shared (.inr j)) :=
  (s.tint_shared wind shift (x, z) (.inr j)).symm.trans (s.phase_arc wind shift x z (.inr j))

end Slots
end PriceChange.RoleSlots

namespace SeedEstimates.ArchSlice

open PriceChange.RoleSlots

/-- Keep the original coordinate indexing of an issued wire after
it has been placed in an arbitrary dependent family. -/
structure Wire.OnAxes {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (p : Wire L ℓ σ) {A : Type} (d : Axes A)
    (e : A → ℕ+) (D : A → ℝ) (θ : A → Circle) where
  index : p.A ≃ A
  active : ∀ b, index (p.axis b) = cond b d.sigma d.cusp
  orders : e ∘ index = p.e
  depths : D ∘ index = p.W
  passive : ∀ x, x ∉ Set.range p.axis → θ (index x) = p.phase x

section Issued

variable {k₀ : Type} [Field k₀] {G : AbVar k₀} {d₀ N : ℕ} {V : Universal G d₀}
  {U : ScalarOpen V.family} {K K' : Type} [Field K] [Field K']
  [Algebra (MvPolynomial (Fin d₀) U.C.R) K] [Algebra K K']
  {F : Centre U N K K'} {J Y Z : Type} {P : F.Paths J Y Z}
  {σ₀ : k₀ →+* ℂ} {O : OriginChart G} {r : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {Q : P.OnCover r z σ₀}
  (X : OverSpread S W Q) {M : MarkedChart S} {l : ℕ}
  (pr : Fin (l + 1) → J) (hr : (X.route pr (fun _ => Equiv.refl Unit)).Fit M)
  (g : J → M.G) (laws : M.frame.Laws) (w : MovingGates.Ink W.Var)
  (lit : ∀ γ : (X.route pr (fun _ => Equiv.refl Unit)).Markings M W,
    Lit w (X.route pr (fun _ => Equiv.refl Unit)) γ)
  {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] {d : Axes A}
  {E : IntermediateField ℚ qbar} (u : Axes.Inputs d E I) (f : Axes.Increments W I)
  (e : A → ℕ+) (C B : Airy qbar) (n : ℕ) (T : Option Nat.Primes → Finset A)
  (hf : (u.plug f).Fits (rootOrders M W) e none w ((u.plug f).after I w C B n T))
  {ℓ : PrescribedBranch ℂ} (σ : qbar →+* ℂ) (hd : M.e = ℓ.d)
  (depth : A → ℝ) (hs : depth d.sigma = ℓ.S true) (hc : depth d.cusp = ℓ.S false)
  (phase : A → Circle) (jets : ℕ) {L : TensorBand}
  (ρ : ∀ a i, M.G →* Equiv.Perm (L.area a i))
  (shear : ∀ a i, Fin (l + 1) → Equiv.Perm (L.area a i))

/-- The actual constructor takes all four coordinate data literally.
Changing the vertex assignment or the representations preserves these roles. -/
def issuedWire_onAxes :
    (issuedWire X pr hr g laws w lit u f e C B n T hf σ hd depth hs hc phase jets ρ shear).OnAxes
      d e depth phase where
  index := Equiv.refl _
  active _ := rfl
  orders := rfl
  depths := rfl
  passive _ _ := rfl

end Issued

namespace Moving

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k J ε : ℝ} (v : Moving ι k J ε) {Δ : Type}

section General

variable {A Y : Type} (d : Axes A) (f : A ↪ Y) (axis : Bool ↪ Y)
    (h : ∀ b : Bool, f (cond b d.sigma d.cusp) = axis b)
    (e : Y → ℕ+) (D : Y → ℝ) (θ : Y → Circle)
    (u : ∀ j, (v.r j).OnAxes d (e ∘ f) (D ∘ f) (θ ∘ f))

/-- Apply one prescribed placement to the original indexing of every
wire. Repetitions of the same argument always read the same bank slot. -/
def roleChart : v.Chart Y where
  wire j := (u j).index.toEmbedding.trans f
  axis := axis
  e := e
  S := D
  phase := θ
  active j b := (congrArg f ((u j).active b)).trans (h b)
  orders j := (u j).orders
  depths j := (u j).depths
  passive j x hx := (u j).passive x hx

end General

variable (q : Orders) (D : Depths) (s : ℝ) (θ : Arc Δ → Circle)

/-- Data supplied by `issuedWire_onAxes` for a common substitution. -/
abbrev CommonRoles :=
  ∀ j, (v.r j).OnAxes wireAxes (q.common ∘ wire) (D.common k s ∘ wire)
    (θ ∘ shared ∘ wire)

/-- Data supplied by `issuedWire_onAxes` with `Axes.right` for the arc. -/
abbrev ArcRoles :=
  ∀ j, (v.r j).OnAxes ((wireAxes (Δ := Δ)).right (Option Δ))
    (q.arc ∘ arcWire) (D.arc k s ∘ arcWire) (θ ∘ arcWire)

def commonChart (u : v.CommonRoles q D s θ) : v.Chart (Common Δ) :=
  v.roleChart wireAxes wire moving (by rintro (_ | _) <;> rfl)
    q.common (D.common k s) (θ ∘ shared) u

def arcChart (u : v.ArcRoles q D s θ) : v.Chart (Arc Δ) :=
  v.roleChart (wireAxes.right (Option Δ)) arcWire (moving.trans shared)
    (by rintro (_ | _) <;> rfl) q.arc (D.arc k s) θ u

theorem commonChart_wire (u : v.CommonRoles q D s θ) (j) (x : (v.r j).A) :
    (v.commonChart q D s θ u).wire j x = wire ((u j).index x) := rfl

theorem arcChart_wire (u : v.ArcRoles q D s θ) (j) (x : (v.r j).A) :
    (v.arcChart q D s θ u).wire j x = arcWire ((u j).index x) := rfl

theorem commonChart_ordinary (u : v.CommonRoles q D s θ) (j) (x : (v.r j).A)
    (hx : x ∉ Set.range (v.r j).axis) :
    ∃ r : R₀ Δ, (v.commonChart q D s θ u).wire j x = .inr r := by
  rw [commonChart_wire]
  rcases h : (u j).index x with b | y
  · have hb : (u j).index ((v.r j).axis b) = .inl b := by
      cases b <;> exact (u j).active _
    exact (hx ⟨b, (u j).index.injective (hb.trans h.symm)⟩).elim
  · exact ⟨.inl y, rfl⟩

theorem arcChart_ordinary (u : v.ArcRoles q D s θ) (j) (x : (v.r j).A)
    (hx : x ∉ Set.range (v.r j).axis) :
    ∃ r : R₁ Δ, (v.arcChart q D s θ u).wire j x = ordinaryRole r := by
  rw [arcChart_wire]
  rcases h : (u j).index x with y | b | y
  · exact ⟨.inl y, rfl⟩
  · have hb : (u j).index ((v.r j).axis b) = .inr (.inl b) := by
      cases b <;> exact (u j).active _
    exact (hx ⟨b, (u j).index.injective (hb.trans h.symm)⟩).elim
  · exact ⟨.inr (.inl y), rfl⟩

variable [Fintype Δ] {o n : ℕ} (slots : Slots Δ o n) (wind : Arc Δ → ℕ+)
    (shift : Arc Δ → Circle) (x : UnitAddTorus (Fin o)) (z : UnitAddTorus (Fin n))

/-- The passive part of the moving port at any private angle. -/
theorem commonChart_read (u : v.CommonRoles q D s (slots.phase wind shift x))
    (j) (y : (v.r j).A) (hy : y ∉ Set.range (v.r j).axis) :
    let p := v.commonChart q D s (slots.phase wind shift x) u
    (Angles.ofVars (o := o) (d := n) slots.common (wind ∘ shared) (shift ∘ shared)).tint
      (Fintype.equivFin _).symm (x, z) (p.wire j y) = p.phase (p.wire j y) := by
  intro p
  obtain ⟨r, hr⟩ := v.commonChart_ordinary q D s _ u j y hy
  change p.wire j y = _ at hr
  rw [hr]
  exact slots.phase_common wind shift x z r

theorem arcChart_read (u : v.ArcRoles q D s (slots.phase wind shift x))
    (j) (y : (v.r j).A) (hy : y ∉ Set.range (v.r j).axis) :
    let p := v.arcChart q D s (slots.phase wind shift x) u
    (Angles.ofVars (o := o) (d := n) slots.arc wind shift).tint
      (Fintype.equivFin _).symm (x, z) (p.wire j y) = p.phase (p.wire j y) := by
  intro p
  obtain ⟨r, hr⟩ := v.arcChart_ordinary q D s _ u j y hy
  change p.wire j y = _ at hr
  rw [hr]
  exact slots.phase_arc wind shift x z r

end Moving
end SeedEstimates.ArchSlice

end
end SectionConjecture.LogBound
