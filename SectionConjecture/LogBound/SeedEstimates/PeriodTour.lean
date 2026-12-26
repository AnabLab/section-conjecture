import SectionConjecture.LogBound.SeedEstimates.WrittenSteps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Palette
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IntegerWire
import OAI.NumberTheory.Transcendence.PeriodBounds.Vec.SpeedProofs

/-!
# A tour for the marked period family

Construct the roof from the equivariant marking on the half-plane.
Use the grid speed and energy estimates on the main field before
inserting the external state. Charge each integral shear at the
vertex where its column has Hodge type zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open Grid PeriodBounds Schanuel Circuit HodgeBounds
open ShearCalibration SurfaceMetric Arena
open Transport Transport.PeriodCalibration MarkedCharts Filter
open MumfordTate.Spec Matrix ArithmeticLayout
open scoped Alphabet UpperHalfPlane Topology

variable {U : TopologicalSpace.Opens ℂ} {p : ℍ → U} {S : Bottom} {M : MarkedChart S}
    {b : TensorBand} {k : ℝ} {a : ThermalData k} {t : Therm} {W : GridW a t}
    {D ε : ℝ} {N L : ℕ} {B : Pairing b.n}

/-- Continuous marking over the given base, with the action on
one main register at the chosen binary level. -/
structure MarkedLine (M : MarkedChart S) (p : ℍ → U) (b : TensorBand) where
  cover : SurfaceMetric.Fleet .hyp p
  base : S.A →+* ℂ
  δ : deck p →* M.G
  β : ℍ → M.F.A →+* ℂ
  act (γ : deck p) (x : ℍ) : M.F.push (δ γ) (β x) = β (γ.val x)
  fixed (x : ℍ) : (β x).comp (Jet.origin S.C M.F) = base
  coord (x : ℍ) : β x (Jet.coord S.C M.F) = p x
  holes (w : ℂ) : w ∈ U ↔ ∀ h ∈ S.C.holes, w ≠ base h
  cont (f : M.F.A) : Continuous (fun x => β x f)
  action : M.G →* Equiv.Perm b.X
  C : ℕ

namespace MarkedLine

variable (m : MarkedLine M p b)

/-- Identify the action and all evaluations, so the choice of
the kernel roof does not enter the sampled comparisons. -/
structure Realizes (c : ChartCover M p b.X) : Prop where
  cost : c.C = m.C
  rep : c.ρ = (left b).comp m.action
  eval (x : ℍ) : c.u.eval (c.r.q x) = m.β x
  descends (γ) : c.u.ι (c.r.ψ γ) = m.δ γ

theorem realize : ∃ c, m.Realizes c := by
  have := Hoist.holds
  have := Hull.holds
  let : IsSurface ℍ := inferInstanceAs (IsSurface Kind.hyp.Plane)
  have reg : SurfaceMetric.Reg p := Hull.model_reg m.cover.toModel
  obtain ⟨r, u, h₁, h₂⟩ := Jet.buoy_of_equivariance reg (show Hol p from m.cover.hol)
    m.cover.cap m.δ m.β m.act m.fixed m.coord m.holes m.cont
  exact ⟨⟨m.base, r, u, (left b).comp m.action, m.C⟩, rfl, rfl, h₁, h₂⟩

variable {m} {c : ChartCover M p b.X}

theorem Realizes.monodromy (h : m.Realizes c) :
    c.monodromy = (left b).comp (m.action.comp m.δ) := by
  ext γ : 1
  change c.ρ (c.u.ι (c.r.ψ γ)) = _
  rw [h.rep, h.descends]
  rfl

/-- Charge the main field only. The constant auxiliary state
remains the marker used in the endpoint comparison. -/
theorem Realizes.oval (h : m.Realizes c)
    (cost : PairingBounds b B W D ε N)
    (fin : (U : Set ℂ)ᶜ.Finite) (two : 2 ≤ (U : Set ℂ)ᶜ.ncard)
    (num : (U : Set ℂ)ᶜ.ncard ≤ N)
    {ρ : deck p →* GL b.n ℤ} (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp ρ)
    {f : ℂ → Filtration b.n} (family : Vec.PeriodFamily (fun g => (ρ g).val) B f) :
    Oval t k D ε p c.monodromy (fun x => lamp b B W (f x) ⊠ witness b W) := by
  exact main_oval (h.monodromy.trans (congrArg ((left b).comp) rep))
    (cost.oval fin two num m.cover ρ family) W

end MarkedLine

namespace VertexShear

variable {F : Filtration b.n} {M : ℝ} {v : b.n → ℤ}

attribute [local instance] Vec.Speed.holds Vec.MoreSpeed.holds StateSpace.TensorFacts.holds
  StateSpace.ComplexFacts.holds StateSpace.CoreFacts.holds StateSpace.CoreLaw.holds
  StateSpace.IntegerLaw.holds StateSpace.ContragredientLaw.holds Vec.Variations.holds
  Arena.Facts.holds

/-- Displacement in the joint metric itself. We need the
`Last` witness before building either trail. The estimate is
the type-zero column calculation of OAI's `GridPath.plink`. -/
theorem column (cost : PairingBounds b B W D ε N)
    (frame : FrameBound B F v M) (rev : Bool) (j : b.n) :
    Last t (radius b.I t.width M) (lamp b B W F ⊠ witness b W)
      (lamp b B W F ⊠ witness b W) (flick b rev j v) := by
  have cap := (caps_lamp (B := B) (F := F) (W := W)).pack (caps_witness b W)
  refine ⟨cap, cap, ?_, ?_⟩
  · intro x y
    simp [flick, duet_apply, tip_add]
    abel
  refine (duet_cost b.R _ _ _ _ rfl rfl (StateSpace.lipschitz_restrict _)
    (fun _ _ => StateSpace.restrict_wire_int ..) false rev j _).trans ?_
  obtain ⟨q, g, u, hf, hv, support, size⟩ := frame
  have coords : frameCoords false g (fun i => (v i : ℂ)) = u := by
    simp only [frameCoords, Bool.false_eq_true, ↓reduceIte, hv, mulVec_mulVec,
      nonsing_inv_mul g ((isUnit_iff_isUnit_det _).mp hf.isUnit), one_mulVec]
  rw [Vec.Variations.assignment.choice hf.positive (cost.coins hf.positive) hf,
    impact_frame _ _ _ _ _ hf.isUnit, coords, pluck_single,
    radius, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  have shear := Vec.Speed.atA.localized_shear (cost.maxwell 0 (by simp)) cost.localized
  apply (impact_sum ..).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases h : q i = 0
  · refine (impact_letter StateSpace.ctensor_cfamily
      (fun _ _ _ => Vec.MoreSpeed.atA.family_move _) shear _ i j (by simp [h]) _ _).trans
        (mul_le_mul_of_nonneg_left ?_ shear.1)
    cases rev <;> simpa using size i
  · rw [support _ h, neg_zero, ite_self, single_zero, impact_zero]
    exact mul_nonneg shear.1 ((norm_nonneg _).trans (size i))

/-- Price the actual product used at a vertex. Identity shears
are allowed at ordinary subdivision points. -/
inductive Allowed (b : TensorBand) (B : Pairing b.n) (F : Filtration b.n) (t : Therm) :
    ℝ → Equiv.Perm (b.X × b.X) → Prop where
  | skip : Allowed b B F t 0 1
  | unit {v : b.n → ℤ} {r : ℝ} (h : FrameBound B F v r) (rev : Bool) (j : b.n) :
      Allowed b B F t (radius b.I t.width r) (flick b rev j v)
  | inv {d s} : Allowed b B F t d s → Allowed b B F t d s⁻¹
  | mul {d e s u} : Allowed b B F t d s → Allowed b B F t e u →
      Allowed b B F t (d + e) (s * u)
  | mono {d e s} : Allowed b B F t d s → d ≤ e → Allowed b B F t e s

theorem Allowed.last {d : ℝ} {s : Equiv.Perm (b.X × b.X)}
    (h : Allowed b B F t d s) (cost : PairingBounds b B W D ε N) :
    Last t d (lamp b B W F ⊠ witness b W) (lamp b B W F ⊠ witness b W) s := by
  induction h with
  | skip =>
    have cap := (caps_lamp (B := B) (F := F) (W := W)).pack (caps_witness b W)
    refine ⟨cap, cap, fun _ _ => rfl, ?_⟩
    change dist (run idG _) _ ≤ _
    rw [run_id, dist_self]
  | unit h rev j => exact column cost h rev j
  | inv _ ih => exact ih.symm
  | @mul d e s u _ _ hs hu =>
    refine ⟨hs.capsX, hs.capsY, ?_, ?_⟩
    · intro a b
      simp only [Equiv.Perm.mul_apply, hu.sum, hs.sum]
    · let x := lamp b B W F ⊠ witness b W
      have seq : run (s * u) x = run s (run u x) := run_seq u s x
      rw [seq]
      refine (dist_triangle _ (run s x) _).trans ?_
      rw [dist_run, add_comm d]
      exact add_le_add hu.dist_le hs.dist_le
  | mono _ h ih => exact ⟨ih.capsX, ih.capsY, ih.sum, ih.dist_le.trans h⟩

end VertexShear

namespace MarkedLine

/-- Use the chosen lift on the half-plane. These choices are
made before passing to any kernel roof. -/
structure Visit (a : ThermalData k) where
  center : ℍ
  sample : ℕ → ℕ → ℍ
  tends (n : ℕ) : Tendsto (sample n) a.c.pod.b.U (𝓝 center)

/-- Project every sampled point on the same lift. -/
def Visit.vertex (v : Visit a) (c : ChartCover M p b.X) : c.Vertex a.c.fuel where
  base := v.center
  lift n := c.r.q ∘ v.sample n
  tends n := (c.r.q_hol.continuous.tendsto _).comp (v.tends n)

/-- Inputs on the half-plane and on the scalar grid. The depth,
line and action are shared across *all* replica counts. -/
structure Trip (m : MarkedLine M p b) (B : Pairing b.n) (W : GridW a t)
    (F₀ : Filtration b.n) (D ε : ℝ) (L : ℕ) where
  N : ℕ
  finite : (U : Set ℂ)ᶜ.Finite
  two : 2 ≤ (U : Set ℂ)ᶜ.ncard
  holes : (U : Set ℂ)ᶜ.ncard ≤ N
  cost : PairingBounds b B W D ε N
  ρ : deck p →* GL b.n ℤ
  rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp ρ
  f : ℂ → Filtration b.n
  family : Vec.PeriodFamily (fun g => (ρ g).val) B f
  pos : 1 ≤ m.C
  size : (m.C : ℝ) ≤ D
  n : ℕ
  bound : 2*n+1 ≤ L
  v : Fin (n+1) → Visit a
  edge (j : Fin n) : Edges U (p (v j.castSucc).center) (p (v j.succ).center) D k
  start : f (v 0).center = F₀
  stop : f (v (Fin.last n)).center = F₀
  shear : Fin (n+1) → Equiv.Perm (b.X × b.X)
  allowed (j) : VertexShear.Allowed b B (f (v j).center) t D (shear j)

namespace Trip

variable {m : MarkedLine M p b} {F₀ : Filtration b.n}
    (u : m.Trip B W F₀ D ε L) {c : ChartCover M p b.X}

/-- Construct the priced geometric tour on any realization of
the marking, including the two endpoint equalities. -/
def tour (h : m.Realizes c) :
    c.Tour t D ε L (lamp b B W F₀) (witness b W) where
  pos := h.cost.symm ▸ u.pos
  size := by rw [h.cost]; exact u.size
  m := u.n
  bound := u.bound
  f x := lamp b B W (u.f x) ⊠ witness b W
  oval := h.oval u.cost u.finite u.two u.holes u.rep u.family
  v j := (u.v j).vertex c
  edge := u.edge
  start := by simp only [Visit.vertex, u.start]
  stop := by simp only [Visit.vertex, u.stop]
  shear := u.shear
  add j := ((u.allowed j).last u.cost).sum
  move j := ((u.allowed j).last u.cost).dist_le

/-- A joint choice of cover and tour, retaining the actual
arithmetic lift evaluations. -/
theorem exists_tour :
    ∃ (c : ChartCover M p b.X) (h : m.Realizes c),
      ∀ j n i, c.u.eval (((u.tour h).v j).lift n i) = m.β ((u.v j).sample n i) := by
  obtain ⟨c, h⟩ := m.realize
  exact ⟨c, h, fun _ _ _ => h.eval _⟩

open VolumeComparison AnnularComparison HodgeBounds.FourierGates
open Adapter Puiseux MovingGates

variable {P : Pool} {o : Extras} {d : ℕ}

/-- The unreplicated representation is put in arithmetic labels
and then amplified to the whole page. -/
def names (l : ℕ) (s : Equiv.Perm b.X)
    (ρ : M.G →* Equiv.Perm (b.X × b.X)) (g : M.G) : Equiv.Perm (Joint l b.X b.X) :=
  let e := s.prodCongr (Equiv.refl b.X)
  pageBoth id (e⁻¹ * ρ g * e) l

/-- Match the specified page data independently of how the
lifted points, representation and depth were obtained. -/
inductive Page (s : Equiv.Perm b.X) (n i : ℕ)
    (ρ : M.G →* Equiv.Perm (b.X × b.X)) (C : ℕ)
    (pt : Fin (u.n+1) → (M.F.A →+* ℂ)) :
    (y : MarkedPath P o d (b.area (TensorBand.span n) i)) →
      (Fin (y.n+1) → (y.M.F.A →+* ℂ)) → Prop where
  | mk {depth γ forth back} : Page s n i ρ C pt
      ⟨S, M, names (TensorBand.span n i) s ρ, u.n, depth,
        fun j => arithmeticShear (TensorBand.span n i) s (u.shear j),
        γ, C, forth, back⟩ pt

/-- The sampled comparison in the original coordinates. No
roof or choice of analytic frames occurs in the predicate. -/
abbrev Sample (s : Equiv.Perm b.X) (n i : ℕ)
    (y : MarkedPath P o d (b.area (TensorBand.span n) i))
    (γ : Fin (y.n+1) → (y.M.F.A →+* ℂ)) :=
  u.Page s n i ((left b).comp m.action) m.C (fun j => m.β ((u.v j).sample n i)) y γ

theorem atPage (h : m.Realizes c) (s : Equiv.Perm b.X) (n i : ℕ)
    (y : MarkedPath P o d (b.area (TensorBand.span n) i))
    (γ : Fin (y.n+1) → (y.M.F.A →+* ℂ)) (sample : u.Sample s n i y γ) :
    (u.tour h).AtPage s n i y γ := by
  have lift : (fun j => m.β ((u.v j).sample n i)) =
      fun j => c.u.eval (((u.tour h).v j).lift n i) :=
    funext fun _ => (h.eval _).symm
  unfold Sample at sample
  rw [← h.rep, ← h.cost, lift] at sample
  cases sample
  exact .mk

/-- Feed the sampled markings into the circuit. The state
identity allows the caller to name the selected block directly.
The page condition refers only to the original marking. -/
theorem circuit {x : a.c.fuel.A b.X} (hx : lamp b B W F₀ = x)
    (σ : qbar →+* ℂ) (s : Equiv.Perm b.X) (η : ℝ)
    (path : MarkedPath.Family P o d b) {scale : Bool → ℝ}
    (hr : MarkedPath.Converges path σ scale) (θ : Spin)
    (sample : ∀ n, ∀ᶠ (i : ℕ) in a.c.pod.b.U, u.Sample s n i (path (TensorBand.span n) i)
      (evalMarkings σ (P.tint scale θ) (hr θ (TensorBand.span n) i))) :
    ∃ q : CircuitPath a.c.fuel η t D ε L x (witness b W),
      ∀ n, ∀ᶠ (i : ℕ) in a.c.pod.b.U, q.Matches s n i (path (TensorBand.span n) i) σ
        (evalMarkings σ (P.tint scale θ) (hr θ (TensorBand.span n) i)) := by
  subst x
  obtain ⟨c, h⟩ := m.realize
  refine ⟨(u.tour h).circuit σ η, fun n => ?_⟩
  filter_upwards [sample n] with i hi
  exact (u.tour h).matches_page σ η s n i _ _ (u.atPage h s n i _ _ hi)

end Trip

end MarkedLine

/-- The reference state for the period family is the home
reading of the selected Hodge block. -/
theorem lamp_eq_home (v : Smooth b.n) (W : GridW a t) :
    lamp b v.B W v.F = HodgeState.home W v b.R := rfl

end
end SectionConjecture.LogBound.SeedEstimates
