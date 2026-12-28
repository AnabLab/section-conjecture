import SectionConjecture.LogBound.TraceCharts.SampledGate
import SectionConjecture.LogBound.TraceCharts.SamplePath
import SectionConjecture.LogBound.TraceCharts.SampleContinuous

/-!
# The moving gate along a displaced graph reading

Trmean 243–250. Start with the room lift at the algebraic centre and
the fixed Fourier sample. The base coordinates and cusp argument
identify the formal vertex reading at each point of the graph path.
Evaluate the substituted gate wherever its majorant converges.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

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

private theorem depth_of_tint_lt {Λ J : Type} {e : Λ → ℕ+} {W : Λ → ℝ}
    {d : J → ℕ+} {H : J → ℝ} {θ : Λ → Circle} {i : Λ} {j : J}
    (he : d j = e i) (h : ‖tint e W θ i‖ < rad d H j) : H j < W i := by
  have hi : 0 < ((e i).val : ℝ) := by exact_mod_cast (e i).pos
  rwa [norm_tint, rad, rad, he, Real.exp_lt_exp, neg_lt_neg_iff, div_lt_div_iff_of_pos_right hi]
    at h

namespace SeedLine

variable [IsAlgClosed k] [IsDomain T] {c₀ : T} (R : SeedLine C p q P Q c₀)
    {F : SeedFrames R.cage.W} {b₁ : ℕ} {e₀ : ℕ+}
    (he : Nat.card (GL F.I (ZMod (2 ^ b₁))) ∣ e₀.val)
    {A : Type} [CommRing A] [Algebra (C.P.Cover B.ring) A]
    (inc : ∀ j, R.seedSheet he j →ₐ[C.P.Cover B.ring] A)

local notation "N₁" => C.P.Cover B.ring
local notation "lev" => R.seedLevel F b₁
local notation "xb" v => RingHom.comp v (algebraMap N₁ A)

open Arith LocalSplitting FullRows Specialize EndpointBase

/-- Restrict a point of a simultaneous cover to one chosen vertex sheet. -/
def onSheet {Ω : Type} [CommRing Ω] (u : A →+* Ω) (j : J) :
    Sol (u.comp (algebraMap (C.P.Cover B.ring) A)) (R.seedSheet he j) :=
  ⟨u.comp (inc j).toRingHom, fun x => congrArg u ((inc j).commutes x)⟩

variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}
  {Y₀ : Type} {l b₀ : ℕ}
  (u : A →+* qbar) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ b₁)
  (pr : Fin (l + 1) → J) (g : J → GL F.I (ZMod (2 ^ b₁)))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "M₀" => R.seedMarked he h₀ hi (RingHom.comp (xb u) R.coverBase)
local notation "X₀" => R.spread (F.level b₀)
local notation "sheet" j => R.onSheet he inc u j
local notation "lift" j => R.seedRoomLift he j h₀ hi (xb u) (sheet j)

/-- Translate along the actual list of visits, keeping the same sheet at repeated visits. -/
def onRoute (shear : Fin (l + 1) → Equiv.Perm Y₀) :
    ((X₀).route pr shear).Markings M₀ U₀ :=
  fun j =>
    let m := R.seedSampledVertex he (pr j) h₀ hi (xb u) (sheet (pr j))
    ⟨(lev).push (g (pr j)) m.1, m.2.push (g (pr j))⟩

local notation "routeAt" sh => R.onRoute he inc u h₀ hi pr g sh

variable [Fintype Y₀] [DecidableEq Y₀]

set_option maxHeartbeats 400000 in
/-- The pushed markings of the joint graph evaluate the substituted
gate along a connected displacement. The ordinary arguments can be
nonzero away from the starting point. -/
theorem displacedGate_eval {P₀ : Type} [TopologicalSpace P₀] {D₀ : Set P₀}
    (τ : qbar →+* ℂ) (hD : IsPreconnected D₀) (graph : P₀ → A →+* ℂ)
    {y₀ : P₀} (hy₀ : y₀ ∈ D₀) (hstart : graph y₀ = τ.comp u)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (b : (A →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.seedDiscAt H₀ L₀ (xb (graph y)) (b (graph y)))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = e₀.val)
    {ink : Ink (U₀).Var}
    (hlit : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₀ U₀), Lit ink ((X₀).route j shear) γ)
    (hsmall : ∀ j, ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ t, ‖z t‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series (lift j) x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z ((lift j).marking f)))
    (ζ : Circle) (θ : Λ → Circle) (q₀ : (lev).A →+* ℂ)
    (act : (GL F.I (ZMod (2 ^ b₁))) → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀)
    {Z : Type} [Fintype Z] [DecidableEq Z]
    (s : Subst (U₀).Var Z qbar) (z : P₀ → Z → ℂ) (hkeep : none ∉ s.moved)
    (hw : ContinuousOn (fun y => subPt s τ (z y)) D₀)
    (hlt : ∀ y ∈ D₀, ∀ j, ‖subPt s τ (z y) j‖ <
      rad (rootOrders M₀ U₀) (ink.h (Emb.ofCompleted none τ)) j)
    (hroot : ∀ y ∈ D₀, subPt s τ (z y) none = (ζ : ℂ) * tint e W θ iκ)
    (hcoords : ∀ y ∈ D₀, ∀ j, b (graph y) (tint e W θ iσ) ((U₀).u j) =
      τ ((M₀).q ((U₀).u j)) + subPt s τ (z y) (some j)) :
    let γ := routeAt shear
    let hγ := fun j f => (hlit pr shear γ j).2.rooted s hkeep f
    let G := gate (M := M₀) HahnSeries.C act d m shear fun j =>
      substMarking s (γ j).1 (hγ j)
    ∀ y ∈ D₀, (∀ j f, RunConv s τ (z y) ((γ j).1 f)) →
      ∃ hg : AbsoluteGate τ (z y) G,
        (gate (M := M₀) τ act d m shear fun j =>
          (lev).push (g (pr j)) (R.seedSample he (pr j) (R.onSheet he inc (graph y) (pr j))
            (b (graph y)) e W iσ iκ ρ ζ θ q₀)) =
        evalUnit τ (z y) G hg := by
  intro γ hγ G y hy hconv
  have hd := hb y₀ hy₀
  have h0 : b (graph y₀) 0 = τ.comp (M₀).q := by
    rw [hstart] at hd ⊢
    exact hd.1
  have hw₀ : subPt s τ (z y₀) =
      increments U₀ (tint e W θ iσ) ((ζ : ℂ) * tint e W θ iκ) := by
    funext a
    rcases a with _ | a
    · exact hroot _ hy₀
    have hm := hr _ (maps_ray θ hρ (show (1 : ℂ) ∈ closedBall 0 1 by simp)) _ hs
    rw [hσ, show (1 : ℕ+).val = 1 from rfl, pow_one, scale_ray, one_mul] at hm
    have hj := along_sigma R.M.D (hd.2 _ hm).1
      (hd.2 0 (by rw [norm_zero]; exact Real.exp_pos _)).1 a
    rw [h0] at hj
    exact add_left_cancel ((hcoords y₀ hy₀ a).symm.trans hj)
  have hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ := by
    have h := hlt _ hy₀ (some 0)
    rw [hw₀] at h
    exact depth_of_tint_lt (i := iσ) (θ := θ) hσ.symm h
  have hk' : ink.h (Emb.ofCompleted none τ) none < W iκ := by
    have h := hlt _ hy₀ none
    rw [hroot _ hy₀, norm_mul, Circle.norm_coe, one_mul] at h
    exact depth_of_tint_lt (Subtype.ext hκ.symm) h
  have hg : AbsoluteGate τ (z y) G :=
    ⟨absoluteM_gate_subst τ (M := M₀) act d m shear s (γ := fun j => (γ j).1) hγ hconv,
      absoluteM_gate_inv_subst τ (M := M₀) act d m shear s (γ := fun j => (γ j).1) hγ hconv⟩
  refine ⟨hg, (evalUnit_gate_subst (M := M₀) s act d m shear (γ := fun j => (γ j).1) hγ
    τ (z y) (hconv 0 0).U (fun j f => (hconv j f).reg) (fun j f => (hconv j f).maj)
    hg _ ?_).symm⟩
  intro j
  let χ := fun y => (graph y).comp (algebraMap N₁ A)
  let δ := fun y => R.onSheet he inc (graph y) (pr j)
  have hcont := R.continuousOn_seedSample he (pr j) χ δ
    (fun x => hgraph (algebraMap N₁ A x))
    (fun x => hgraph (inc (pr j) (R.seedRes he (pr j) x)))
    (fun y => b (graph y)) hb hρ hr hσ hs hk hκ ζ θ q₀
  refine R.seedSample_along he (pr j) h₀ hi ((xb u).comp R.coverBase) hD χ δ
    (fun y => b (graph y)) hb hρ hr hσ hs hk hκ ζ θ q₀ (g (pr j))
    hcont τ (γ j).1 (γ j).2 (hlit pr shear γ j).2 (fun t => subPt s τ (z t))
    hw hlt hroot hcoords hy₀ ?_ y hy
  intro f
  dsimp only [δ, χ]
  rw [hstart, hw₀]
  rw [hstart] at hd
  exact (R.seedContinued_sample he (pr j) h₀ hi (xb u) (sheet (pr j))
    τ hd.1 hd.2 hρ hr hσ hκ hs hk ζ θ hlit hs' hk' (hsmall (pr j)) q₀
      ((lev).act (g (pr j))⁻¹ f)).2

end SeedLine

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))
local notation "levelAt" i => R.lineLevel (frames i) (levels i)
variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

variable [DecidableEq J] {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {l b₀ : ℕ}

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))
local notation "sample" => R.sampleMark allPaths allFrames allLevels Prod.snd

open Arith LocalSplitting FullRows Specialize EndpointBase

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

variable (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (i : Λ₀) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
  (pr : Fin (l + 1) → J) (g : J → GL (Ix × Ix) (ZMod (2 ^ levels i)))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "M₀" => R.marked (frames i) h₀ hi (RingHom.comp (xb u) R.coverBase)
local notation "X₀" => R.spread (BlockFrames.level (frames i) b₀)
local notation "sheet" j => R.sampledSheet paths frames levels u i j
local notation "lift" j => R.roomLift (frames i) (levels i) j h₀ hi (xb u) (sheet j)

local notation "routeAt" sh => R.sampledRoute paths frames levels u i h₀ hi pr g sh

set_option maxHeartbeats 400000 in
/-- The pushed markings of the joint graph evaluate the substituted
gate along a connected displacement. The ordinary arguments can be
nonzero away from the starting point. -/
theorem displacedGate_eval {P₀ : Type} [TopologicalSpace P₀] {D₀ : Set P₀}
    (τ : qbar →+* ℂ) (hD : IsPreconnected D₀) (graph : P₀ → Towers →+* ℂ)
    {y₀ : P₀} (hy₀ : y₀ ∈ D₀) (hstart : graph y₀ = τ.comp u)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (graph y))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    {ink : Ink (U₀).Var}
    (hlit : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₀ U₀), Lit ink ((X₀).route j shear) γ)
    (hsmall : ∀ j, ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ t, ‖z t‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series (lift j) x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z ((lift j).marking f)))
    (ζ : Circle) (θ : Λ → Circle) (q₀ : (levelAt i).A →+* ℂ)
    (act : (Γ (levels i)) → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀)
    {Z : Type} [Fintype Z] [DecidableEq Z]
    (s : Subst (U₀).Var Z qbar) (z : P₀ → Z → ℂ) (hkeep : none ∉ s.moved)
    (hw : ContinuousOn (fun y => subPt s τ (z y)) D₀)
    (hlt : ∀ y ∈ D₀, ∀ j, ‖subPt s τ (z y) j‖ <
      rad (rootOrders M₀ U₀) (ink.h (Emb.ofCompleted none τ)) j)
    (hroot : ∀ y ∈ D₀, subPt s τ (z y) none = (ζ : ℂ) * tint e W θ iκ)
    (hcoords : ∀ y ∈ D₀, ∀ j, b (graph y) (tint e W θ iσ) ((U₀).u j) =
      τ ((M₀).q ((U₀).u j)) + subPt s τ (z y) (some j)) :
    let γ := routeAt shear
    let hγ := fun j f => (hlit pr shear γ j).2.rooted s hkeep f
    let G := gate (M := M₀) HahnSeries.C act d m shear fun j =>
      substMarking s (γ j).1 (hγ j)
    ∀ y ∈ D₀, (∀ j f, RunConv s τ (z y) ((γ j).1 f)) →
      ∃ hg : AbsoluteGate τ (z y) G,
        (gate (M := M₀) τ act d m shear fun j =>
          (levelAt i).push (g (pr j)) (sample b e W iσ iκ ρ (i, pr j) ζ θ q₀ (graph y))) =
        evalUnit τ (z y) G hg := by
  let inc (j : J) : R.sheet (frames i) (levels i) j →ₐ[N₁] Towers :=
    PiTensorProduct.singleAlgHom (R := N₁)
      (A := fun t : Λ₀ × J => R.sheet (frames t.1) (levels t.1) t.2) (i, j)
  have fromLine := R.toSeedLine.displacedGate_eval (A := Towers)
    (l := l) (b₀ := b₀) (Y₀ := Y₀) (P₀ := P₀) (D₀ := D₀) (y₀ := y₀) (Z := Z)
    (F := (frames i).toSeedFrames) (b₁ := levels i)
    (e₀ := (frames i).toSeedFrames.order (levels i)) (e := e) (W := W)
    (iσ := iσ) (iκ := iκ) (H₀ := H₀) (L₀ := L₀) (ρ := ρ) (ink := ink)
    dvd_rfl
  exact fromLine inc u h₀ hi pr g τ hD graph hy₀ hstart hgraph b hb hρ hr hσ hs hk hκ
    hlit hsmall ζ θ q₀ act d m shear s z hkeep hw hlt hroot hcoords

end BlockModel
end SectionConjecture.LogBound.TraceCharts
