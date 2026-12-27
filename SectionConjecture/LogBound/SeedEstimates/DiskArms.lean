import SectionConjecture.LogBound.SeedEstimates.CuspWindow
import SectionConjecture.LogBound.SeedEstimates.MarkedCap
import SectionConjecture.LogBound.SeedEstimates.PlacedCap

/-!
# Both projected arms on one family of lifted horizontal disks

Trmark 155–174 and 187–220. First choose the compact set of inputs and
lift the full horizontal disk. The ordered passes give the same squares
at the stationary point and at every displacement in the window.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix GeneratingLine
open CuspLine (cap rooted projection passive DiskLift)
open Polynomial Filter Topology
open scoped unitInterval

variable {n : Type} [Fintype n] [DecidableEq n] {F : SeedFamily n} (a₁ a₂ : Arc F.B)
    {L : IntermediateField ℚ ℂ} {c v : Option F.ι ⊕ Option F.ι → L}
    {Q : Formula c v} {J : Hall} {C : Cage J} {hF : L ≤ J.E}
    {b : Option F.ι ⊕ Option F.ι → J.A} (D : Projections F.B C Q b hF)
    (hc : C.cusp)
    {R : Type} [CommRing R] [Algebra R[X] J.A] (ev : J.A →+* R)

local notation "O" => VariationTuple.join (F.limb a₁) (F.limb a₂)
local notation "Idx" => Option F.ι ⊕ Option F.ι

/-- The vertical perturbation is common to both arms. The affine
coefficients are in the arithmetic chart used to lift the disk. -/
structure DiskArms (K : Set (Idx → ℂ)) (r δ : ℝ) (d : ℕ+) where
  A : ∀ j, Arm (rooted C hc d) ((O).B j) d
  left : (projection C hc d).comp D.left.ψ = (A (.inl ())).sq.openMap
  right : (projection C hc d).comp D.right.ψ = (A (.inr ())).sq.openMap
  read : ∀ {χ : R →+* ℂ} (B : DiskLift ev C b χ K δ)
    {φ s τ} (f : (O).RayLift φ s τ) (hs : ‖s‖ ≤ δ) (hτ : ‖Puiseux.q τ‖ ≤ δ),
    ‖Puiseux.q τ‖ ≤ r →
    (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ →
    ∀ (base slope : ∀ j, ((O).t j).ι → R),
      (∀ j i, b (side a₁ a₂ j (some i)) = algebraMap R[X] J.A
        (Polynomial.C (base j i) + X * Polynomial.C (slope j i))) →
      (∀ j i, χ (base j i) = φ (((O).a j).b i)) →
      (∀ j i, χ (slope j i) = φ (((O).a j).slope i)) →
      let h := B.path hc d hs hτ
      Clear f (onRay A h.ray) r ∧
      AlongCap (rooted C hc d) f (onRay A h.ray) (Puiseux.q τ) h.x h.ray
        (fun j => (A j).sq) d ∧
      ∀ y : C.W.Mark, h.u.comp (projection C hc d) = (C.W.loc y).toRingHom →
      ∃ endpt : End f (onRay A h.ray) (Puiseux.q τ),
        endpt.mark = across a₁ a₂ D.left D.right y

variable [Algebra.Etale R[X] J.A] {κ : Type} [Fintype κ]

/-- The radii are fixed on the template before choosing either of the
two actual marked rays or the order of the root. -/
theorem disk_arms_all (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (x : (κ → ℂ) → R →+* ℂ) (Z : Set (κ → ℂ))
    (compact : IsCompact Z) (hx : ∀ z ∈ Z, ∀ᶠ w in 𝓝 z, ∀ r, AnalyticAt ℂ (fun z => x z r) w)
    (good : ∀ z ∈ Z, ∀ j, (fun i => x z (ev (b (side a₁ a₂ j (some i))))) ∈
      ((O).B j).face.good)
    (bl : b (.inl none) = 0) (br : b (.inr none) = 0)
    (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (sl : ∀ i, v (.inl (some i)) = 0) (sr : ∀ i, v (.inr (some i)) = 0) :
    ∃ (K : Set (Idx → ℂ)) (δ r : ℝ), IsCompact K ∧ 0 < δ ∧ 0 < r ∧
      (∀ z ∈ Z, Nonempty (DiskLift ev C b (x z) K δ)) ∧
      ∀ l₁ l₂ : Arc F.B, ∀ d, Nonempty (DiskArms l₁ l₂ D hc ev K r δ d) := by
  obtain ⟨K, hk, sub, δ, pos, lifts⟩ :=
    CuspLine.window_for_arms ev hev x Z compact hx C hc b (O) (side a₁ a₂) good
  obtain ⟨r, hr, run⟩ := marked_caps_all a₁ a₂ Q K hk
    (fun t ht => sub t ht (.inl ())) (fun t ht => sub t ht (.inr ())) vl vr sl sr
  refine ⟨K, δ, r, hk, pos, hr, lifts, fun l₁ l₂ d => ?_⟩
  obtain ⟨A, l, g, read⟩ := run l₁ l₂ D hc d bl br
  refine ⟨A, l, g, ?_⟩
  intro χ B φ s τ f hs hτ small fixed base slope hb hbase hslope
  have line := B.path_line (VariationTuple.join (F.limb l₁) (F.limb l₂))
    (side l₁ l₂) hc d hs hτ φ base slope hb hbase hslope
  have coord (t : I) (z : J.A) := (CuspLine.cap_base C hc d (B.along_continuous hs)
    (B.clear hs hτ) t z).symm
  refine read f (B.along s) (B.along_continuous hs) (B.clear hs hτ) small ?_ ?_ ?_ ?_
  · intro t
    have eq := B.path_field hc d hs hτ fixed t
    ext i
    exact (coord t _).trans (RingHom.congr_fun eq i)
  · intro t
    have eq : B.along s t ∘ b = (B.path hc d hs hτ).ray.point t ∘ passive C hc d ∘ b :=
      funext fun i => coord t (b i)
    rw [eq]
    exact B.path_mem hc d hs hτ t
  · intro t i
    exact (coord t _).trans (line (.inl ()) t i)
  · intro t i
    exact (coord t _).trans (line (.inr ()) t i)

/-- No order, root or angle enters the choice of the compact family,
the horizontal disk radius or the admissible vertical price radius. -/
theorem disk_arms (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (x : (κ → ℂ) → R →+* ℂ) (Z : Set (κ → ℂ))
    (compact : IsCompact Z) (hx : ∀ z ∈ Z, ∀ᶠ w in 𝓝 z, ∀ r, AnalyticAt ℂ (fun z => x z r) w)
    (good : ∀ z ∈ Z, ∀ j, (fun i => x z (ev (b (side a₁ a₂ j (some i))))) ∈
      ((O).B j).face.good)
    (bl : b (.inl none) = 0) (br : b (.inr none) = 0)
    (vl : v (.inl none) = 1) (vr : v (.inr none) = 1)
    (sl : ∀ i, v (.inl (some i)) = 0) (sr : ∀ i, v (.inr (some i)) = 0) :
    ∃ (K : Set (Idx → ℂ)) (δ r : ℝ), IsCompact K ∧ 0 < δ ∧ 0 < r ∧
      (∀ z ∈ Z, Nonempty (DiskLift ev C b (x z) K δ)) ∧
      ∀ d, Nonempty (DiskArms a₁ a₂ D hc ev K r δ d) := by
  obtain ⟨K, δ, r, hk, hδ, hr, lifts, all⟩ :=
    disk_arms_all a₁ a₂ D hc ev hev x Z compact hx good bl br vl vr sl sr
  exact ⟨K, δ, r, hk, hδ, hr, lifts, all a₁ a₂⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
