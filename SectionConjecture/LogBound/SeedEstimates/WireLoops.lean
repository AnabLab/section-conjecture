import SectionConjecture.LogBound.PadicMatch.Equivariance
import SectionConjecture.LogBound.SeedEstimates.ArchSlice
import SectionConjecture.LogBound.SeedEstimates.WrittenSteps

/-!
# Sampled circuits on a full moving wire

Trcal 289–312. Compare each arithmetic page with the same tour in
both directions. The marked vertex maps have already been evaluated
with the passive arguments fixed. Only the length, action, shears,
jet count and evaluated maps are needed in the comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open scoped Grid Alphabet UpperHalfPlane

namespace CircuitPath

variable [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {η : ℝ} {t : Therm} {D ε : ℝ}
    {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]
    {L : ℕ} {x z : F.A X} (c : CircuitPath F η t D ε L x z)
    (σ : Equiv.Perm X) (n : ℕ) (i : F.ι)
    {S : Bottom} {M : MarkedChart S} {m : ℕ}
    (ρ : M.G →* Equiv.Perm (Joint (pageLen F.B n i) X X))
    (shear : Fin (m + 1) → Equiv.Perm (Joint (pageLen F.B n i) X X))
    (jets : ℕ) (C : qbar →+* ℂ) (γ : Fin (m + 1) → M.F.A →+* ℂ)

local notation "modes" => parts F η n i

/-- Compare the labels and the two directed rectangular steps at
each vertex without a two-variable model over a number field. -/
structure MatchesGate : Prop where
  length : c.m = m
  labels (j : Fin (c.m+1)) : arithmeticShear (pageLen F.B n i) σ (c.shear j) =
    shear (Fin.cast (congrArg Nat.succ length) j)
  out (j : Fin c.m) : onPage F η σ n i ((c.cut j).op false) =
    step C ρ modes (jets * modes)
      (γ (Fin.cast length j).castSucc) (γ (Fin.cast length j).succ)
  ret (j : Fin c.m) : onPage F η σ n i ((c.cut j).op true) =
    step C ρ modes (jets * modes)
      (γ (Fin.cast length j).succ) (γ (Fin.cast length j).castSucc)

/-- Exact equality as units, including for singular rectangular
steps. No comparison of the completed products is an input. -/
theorem render_gate (h : c.MatchesGate σ n i ρ shear jets C γ) :
    render σ (fun rev => c.legs.play rev n i) =
      gate C ρ modes (jets * modes) shear γ := by
  let a : Itinerary (Beat (pageLen F.B n i) modes X X) m :=
    { hit := fun b j => shearMat modes (if b then (shear j)⁻¹ else shear j)
      leg := fun b j => if b then step C ρ modes (jets * modes) (γ j.succ) (γ j.castSucc)
        else step C ρ modes (jets * modes) (γ j.castSucc) (γ j.succ) }
  have comp : ∀ rev, onPage F η σ n i (c.legs.play rev) = a.play rev := by
    apply c.legs.play_map a _ h.length
    · intro b j
      cases b <;> simp only [legs, a, Bool.false_eq_true, ↓reduceIte, onPage_shear,
        arithmeticShear_inv, h.labels]
    · intro b j
      cases b
      · exact h.out j
      · exact h.ret j
  exact congrArg₂ CompositeHeights.double (comp false) (comp true)

end CircuitPath

namespace ChartCover.Tour

variable [Digit] {S : Bottom} {M : MarkedChart S}
    {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}
    {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {t : Therm} {D ε : ℝ} {L : ℕ}
    {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]
    {x z : F.A X} {c : ChartCover M p X} (u : c.Tour t D ε L x z)
    (s : Equiv.Perm X) (n : ℕ) (i : F.ι) {m : ℕ}
    (ρ : M.G →* Equiv.Perm (Joint (pageLen F.B n i) X X))
    (shear : Fin (m + 1) → Equiv.Perm (Joint (pageLen F.B n i) X X))
    (jets : ℕ) (γ : Fin (m + 1) → M.F.A →+* ℂ)

/-- The geometric inputs on a page are identities of labels and
evaluations of individual lifts. They make no reference to matrices. -/
structure AtGate : Prop where
  length : u.m = m
  action : ρ = c.arithmetic s (pageLen F.B n i)
  labels (j : Fin (u.m + 1)) : arithmeticShear (pageLen F.B n i) s (u.shear j) =
    shear (Fin.cast (congrArg Nat.succ length) j)
  count : jets = c.C
  reads (j : Fin (u.m + 1)) : γ (Fin.cast (congrArg Nat.succ length) j) =
    c.u.eval ((u.v j).lift n i)

/-- Both directions use the same marked lifts and the same action. -/
theorem matches_gate (σ : qbar →+* ℂ) (η : ℝ) (h : u.AtGate s n i ρ shear jets γ) :
    (u.circuit σ η).MatchesGate s n i ρ shear jets σ γ := by
  obtain ⟨rfl, rfl, hs, rfl, hv⟩ := h
  simp only [Fin.cast_refl, id_eq] at hv
  have hγ := funext hv
  subst γ
  refine ⟨rfl, hs, ?_, ?_⟩
  · intro j
    exact c.onPage_eq σ s η (u.v j.castSucc) (u.v j.succ) n i
  · intro j
    exact c.onPage_eq σ s η (u.v j.succ) (u.v j.castSucc) n i


/-- The analytic tour and the issued wire can use different frames
at the interior vertices. Both ends use the chosen cusp frame. The
push of each marking and the conjugation of its shear use the same
torsor element. -/
def AtIssued : Prop :=
  ∃ (g : Fin (m+1) → M.G) (a : Fin (m+1) → Equiv.Perm (Joint (pageLen F.B n i) X X))
    (d : Fin (m+1) → M.F.A →+* ℂ),
    g 0 = 1 ∧ g (Fin.last m) = 1 ∧
    u.AtGate s n i ρ a jets d ∧
    shear = (fun j => ρ (g j) * a j * (ρ (g j))⁻¹) ∧
    γ = fun j => M.F.push (g j) (d j)

/-- Literal agreement is the case of trivial translations. -/
theorem AtGate.issued (h : u.AtGate s n i ρ shear jets γ) :
    u.AtIssued s n i ρ shear jets γ := by
  exact ⟨fun _ => 1, shear, γ, rfl, rfl, h, by simp,
    by simp only [MarkedSystems.Torsor.push_one]⟩

/-- Apply the change of frame to the full doubled gate. Both
endpoint matrices disappear before taking any averages. -/
theorem render_issued (σ : qbar →+* ℂ) (η : ℝ) (h : u.AtIssued s n i ρ shear jets γ) :
    (render s (fun rev => (u.circuit σ η).legs.play rev n i)).val =
      (gate σ ρ (parts F η n i) (jets * parts F η n i) shear γ).val := by
  obtain ⟨g, a, d, h₀, h₁, h, rfl, rfl⟩ := h
  rw [(u.circuit σ η).render_gate s n i ρ a jets σ d
    (u.matches_gate s n i ρ a jets d σ η h)]
  rw [PadicMatch.gate_push σ _ _ ρ.map_mul a d g]
  simp only [h₀, h₁, map_one, inv_one, PadicMatch.turn_one, one_mul, mul_one]

end ChartCover.Tour

namespace ArchSlice

open HodgeState Transport.PeriodCalibration

variable {k : ℝ} {a : ThermalData k} {t : Therm} {J e H r : ℝ}
    {B : Type} [Fintype B] {ι : B → Type}
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {η D δ : ℝ} {L : ℕ}
    {z : B × Fin N}

local notation "span" => Transport.TensorBand.span
local notation "freq" => Transport.TensorBand.tone k η

/-- One tour through the marked lifts of the moving wire. The endpoint
tests concern the home state before shifting. The labels and vertex
matches are required only on the sampled pages of each replica. -/
structure Traversal (W : GridW a t) (v : Marks ι R) (r η : ℝ) (L : ℕ) (D δ : ℝ)
    (z : B × Fin N) (w : Wire (band ι p z) ℓ σ) (hw : w.Wet) (θ : Spin) where
  low : t.width * √(width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.high 0))) ≤
    dist (home W (selected p v z θ) (p.bin z).r) (a.c.fuel.A.anchor _ t.l) +
      t.width * (r * √(Real.log k))
  high : t.width * √(width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.low 0))) ≤
    dist (home W (selected p v z θ) (p.bin z).r) (a.c.fuel.A.anchor _ t.u) +
      t.width * (r * √(Real.log k))
  U : TopologicalSpace.Opens ℂ
  π : ℍ → U
  cover : ChartCover w.M π (p.M ι z)
  tour : cover.Tour t D (δ*η) L
    (home W (selected p v z θ) (p.bin z).r) (witness (band ι p z) W)
  marked (n : ℕ) : ∀ᶠ (i : ℕ) in a.c.pod.b.U,
    tour.AtIssued (labels (selected p v z θ) (p.bin z).r).toEquiv n i
      (w.ρ (span n) i) (w.shear (span n) i) w.C (evalMarkings σ (w.palette θ) (hw θ))

attribute [local instance] instAddCommGroupXRegister instAddCommGroupLRegister
  instAddCommGroupHRegister instAlphabetLRegister instAlphabetHRegister

variable [OriginalSpaceLaws] [Arena.Facts] {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {W : GridW a t} {v : Marks ι R}
    {w : Family ι p ℓ σ} (g : ∀ z, (w z).Slice)

/-- On the sampled pages the doubled render of the tour is exactly
the moving signal used in the two-variable seed calibration. -/
theorem marked_loops (wet : (w z).Wet)
    (hJ : 0 ≤ J) (hj : J ≤ H) (size : width (p.M ι z) ≤ H * Real.log k)
    (banked : bank (band ι p z) W J ≤ e/5 * √(Real.log k))
    (rate : 0 ≤ r) (small : t.width * (2 * H + t.width) * (2 * √H * r) ≤ (e/2)^2)
    (walk : ∀ θ, Nonempty (Traversal W v r η L D δ z (w z) wet θ)) :
    ∀ θ, ∃ u : AverageRule a.c.fuel η (p.M ι z) (p.M ι z),
      Nonempty (CalibratedSides.Pair (register ℓ (RingHom.id ℂ)
        (fleet w g k η) I (songs W v) J t.width z) θ t L D e δ u) ∧
      ∀ n, ∀ᶠ i in a.c.pod.b.U, (w z).actual θ (span n) i (freq n i) = (u n i).val := by
  intro θ
  obtain ⟨q⟩ := walk θ
  let route := q.tour.circuit σ η
  let label := labels (selected p v z θ) (p.bin z).r
  let u : AverageRule a.c.fuel η (p.M ι z) (p.M ι z) :=
    fun n i => render label.toEquiv (fun rev => route.legs.play rev n i)
  have hc := route.caps
  have hk : 1 < k := lt_of_lt_of_le (by norm_num) a.c.large
  obtain ⟨cost, low, high, energy⟩ := normalized hc.1 hk hj size
    (width_nonneg _) (width_nonneg _) (band ι p z).rack.width_low_high rate small q.low q.high
  refine ⟨u, ⟨⟨_, _, label.toEquiv, cost, ⟨hc.1, low, ?_⟩, energy,
    ?_, hc.2, near_marker _ W hJ banked, route.legs.play, route.trails,
    fun _ => .of_forall fun _ => rfl⟩⟩, ?_⟩
  · have hwidth := (band ι p z).rack.width_low_high
    rw [← add_sub_cancel_right (width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.low 0))) (width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.high 0))), ← hwidth] at high
    exact high
  · change thaw I.G J (recenter (selected p v z θ) W (p.bin z).r) = _
    rw [home_eq]
    exact thaw_debut I.G hJ label hc.1
  · intro n
    filter_upwards [q.marked n] with i hi
    rw [(w z).reads wet]
    exact (q.tour.render_issued label.toEquiv n i _ _ _ _ σ η hi).symm

end ArchSlice

end
end SectionConjecture.LogBound.SeedEstimates
