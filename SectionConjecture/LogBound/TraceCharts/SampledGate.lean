import SectionConjecture.LogBound.TraceCharts.BlockReadingRay
import SectionConjecture.LogBound.TraceCharts.RouteSample
import SectionConjecture.LogBound.TraceCharts.LeafWindow
import SectionConjecture.LogBound.MovingGates.AllMarkings
import SectionConjecture.LogBound.LocalSplitting.Substitution

/-!
# Reading the moving gate from the sampled sheets

Trmean 190–255. Use a single joint marking at the endpoint. At every
visit to a vertex translate its formal marking and the reading of the
continued sheet by the same frame element. The cusp root is shared
by the route. At ordinary vertices its phase does not enter.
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

namespace SampleDisc

open Specialize LocalSplitting Schanuel.Window

variable {Λ Z : Type} [DecidableEq Λ] [Fintype Z] [DecidableEq Z]
  {S : Bottom} {U : Coords S} (s : Subst U.Var Z qbar)
  (τ : qbar →+* ℂ) (ψ : Z ↪ Λ) (js jc : Λ)
  {n d : ℕ} (ω : Circle) (a : Fin n) (b : Fin d)

/-- The branch phase is carried separately on the rooted variable. -/
def angles (θ : Λ → Circle) : Λ → Circle := fun j =>
  θ j * if j = js then sample a else 1

omit [DecidableEq Z] in
/-- Fourier phasing leaves the majorant and regularity conditions
unchanged. -/
theorem read_converges (w : Λ → ℂ) (f : Puiseux U.Var qbar)
    (h : RunConv s τ (w ∘ ψ) f) :
    RunConv s τ (FourierPump.read js jc ω w a b ∘ ψ) f := by
  refine h.of_norm (fun j => ?_)
  simp only [Function.comp_apply, FourierPump.read, norm_mul]
  split_ifs <;> simp

/-- The substituted point at a Fourier sample. Only the two kept
axes pick up phases, since moved series use neither axis. -/
theorem read_subPt (hs : some 0 ∉ s.moved) (hc : none ∉ s.moved)
    (hs' : ψ (s.ι (some 0)) = js) (hc' : ψ (s.ι none) = jc)
    (e : Λ → ℕ+) (W : Λ → ℝ) (θ : Λ → Circle) :
    let z := FourierPump.read js jc ω (tint e W θ) a b ∘ ψ
    let θ' := angles js a θ
    subPt s τ z none = ((ω ^ b.val : Circle) : ℂ) * tint e W θ' jc ∧
    ∀ i, subPt s τ z (some i) = if i = 0 then tint e W θ' js
      else subPt s τ (tint e W θ ∘ ψ) (some i) := by
  intro z θ'
  have hj : jc ≠ js := fun h => (Option.some_ne_none 0).symm
    (s.ι_inj _ _ hc hs (ψ.injective (hc'.trans (h.trans hs'.symm))))
  refine ⟨?_, fun i => ?_⟩
  · simp [subPt, z, hc, FourierPump.read, hc', hj, Puiseux.tint, θ', angles, mul_comm]
  by_cases hi : i = 0
  · subst i
    simp [subPt, z, hs, FourierPump.read, hs', Puiseux.tint, θ', angles, mul_assoc]
  have hz (k : Z) (h₁ : k ≠ s.ι none) (h₂ : k ≠ s.ι (some 0)) :
      z k = tint e W θ (ψ k) := by
    have hσ : ψ k ≠ js := fun h => h₂ (ψ.injective (h.trans hs'.symm))
    have hκ : ψ k ≠ jc := fun h => h₁ (ψ.injective (h.trans hc'.symm))
    simp [z, FourierPump.read, hσ, hκ]
  rw [ite_eq_right hi, subPt, subPt]
  split_ifs with hm
  · apply tsum_congr
    intro m
    by_cases ha : m ∈ (s.U (some i)).support
    · rw [term, term, mon, mon]
      refine congrArg (_ * ·) (Finset.prod_congr rfl (fun k _ => ?_))
      by_cases hk : k ∈ s.new
      · rw [hz k (fun h => s.new_ι _ hc (h ▸ hk)) (fun h => s.new_ι _ hs (h ▸ hk))]
        rfl
      simp [(s.U_supp _ hm _ ha).2.2 _ hk]
    have h : (s.U (some i)).coeff m = 0 := not_not.mp ha
    simp [term, h]
  exact hz _ (fun h => Option.some_ne_none i (s.ι_inj _ _ hm hc h))
    (fun h => hi (Option.some.inj (s.ι_inj _ _ hm hs h)))

end SampleDisc

private theorem eval_vertex_congr {S : Bottom} {M : MarkedChart S} {U : Coords S}
    (L : M.RoomLift U) (τ : qbar →+* ℂ) {v w : U.Var → ℂ}
    (hu : ∀ i, v (some i) = w (some i)) (hr : S.c ∈ S.C.holes → v none = w none)
    (f : M.F.A) :
    eval τ v (EndpointBase.vertexMarking L f) = eval τ w (EndpointBase.vertexMarking L f) := by
  rw [← one_smul ℂ v, ← one_smul ℂ w, EndpointBase.eval_vertexMarking,
    EndpointBase.eval_vertexMarking]
  simp only [one_smul, hu]
  by_cases h : S.c ∈ S.C.holes
  · rw [ite_eq_left h, ite_eq_left h, hr h]
  rw [ite_eq_right h, ite_eq_right h]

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

/-- Restrict the joint algebraic marking to the central sheet of
the given vertex of the given level. -/
def sampledSheet (u : Towers →+* qbar) (i : Λ₀) (j : J) :
    Sol (xb u) (R.sheet (frames i) (levels i) j) :=
  let inc : R.sheet (frames i) (levels i) j →ₐ[N₁] Towers :=
    PiTensorProduct.singleAlgHom (R := N₁)
      (A := fun t : Λ₀ × J => R.sheet (frames t.1) (levels t.1) t.2) (i, j)
  ⟨u.comp inc.toRingHom, fun x => congrArg u (inc.commutes x)⟩

variable (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (i : Λ₀) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
  (pr : Fin (l + 1) → J) (g : J → GL (Ix × Ix) (ZMod (2 ^ levels i)))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "M₀" => R.marked (frames i) h₀ hi (RingHom.comp (xb u) R.coverBase)
local notation "X₀" => R.spread (BlockFrames.level (frames i) b₀)
local notation "sheet" j => R.sampledSheet paths frames levels u i j
local notation "lift" j => R.roomLift (frames i) (levels i) j h₀ hi (xb u) (sheet j)

/-- The sampled markings of this route, translated by the chosen frames. -/
def sampledRoute (shear : Fin (l + 1) → Equiv.Perm Y₀) :
    ((X₀).route pr shear).Markings M₀ U₀ :=
  fun j => ⟨(levelAt i).push (g (pr j))
    (R.sampledVertex (frames i) (levels i) (pr j) h₀ hi (xb u) (sheet (pr j))).1,
    (R.sampledVertex (frames i) (levels i) (pr j) h₀ hi (xb u)
    (sheet (pr j))).2.push (g (pr j))⟩

local notation "routeAt" sh => R.sampledRoute paths frames levels u i h₀ hi pr g sh

/-- At the algebraic endpoint the pushed formal route gives the
complex gate of the continued sheets. The hypotheses on the
substituted point leave the phases at ordinary vertices free. -/
theorem sampledGate_eval
    (τ : qbar →+* ℂ) (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (τ.comp u))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    {ink : Ink (U₀).Var}
    (hlit : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₀ U₀), Lit ink ((X₀).route j shear) γ)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hsmall : ∀ j, ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ t, ‖z t‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series (lift j) x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z ((lift j).marking f)))
    (ζ : Fin (l + 1) → Circle) (θ : Λ → Circle) (q₀ : (levelAt i).A →+* ℂ)
    (act : (Γ (levels i)) → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀)
    {Z : Type} [Fintype Z] [DecidableEq Z]
    (s : Subst (U₀).Var Z qbar) (w : Z → ℂ) (hkeep : none ∉ s.moved)
    (hpt : ∀ a, subPt s τ w (some a) = if a = 0 then tint e W θ iσ else 0)
    (hroot : ∀ j, R.M.centre (pr j) ∈ R.M.line.holes →
      subPt s τ w none = (ζ j : ℂ) * tint e W θ iκ)
    (hconv : ∀ j y, RunConv s τ w (((routeAt shear) j).1 y)) :
    let γ := routeAt shear
    let hγ := fun j y => ((hlit pr shear γ j).2.rooted s hkeep y)
    let G := gate (M := M₀) HahnSeries.C act d m shear fun j =>
      substMarking s (γ j).1 (hγ j)
    ∃ hg : AbsoluteGate τ w G,
      (gate (M := M₀) τ act d m shear fun j =>
        (levelAt i).push (g (pr j)) (sample b e W iσ iκ ρ (i, pr j) (ζ j) θ q₀ (τ.comp u))) =
      evalUnit τ w G hg := by
  intro γ hγ G
  have hg : AbsoluteGate τ w G :=
    ⟨absoluteM_gate_subst τ (M := M₀) act d m shear s (γ := fun j => (γ j).1) hγ hconv,
      absoluteM_gate_inv_subst τ (M := M₀) act d m shear s (γ := fun j => (γ j).1) hγ hconv⟩
  refine ⟨hg, (evalUnit_gate_subst (M := M₀) s act d m shear (γ := fun j => (γ j).1) hγ
    τ w (hconv 0 0).U (fun j y => (hconv j y).reg) (fun j y => (hconv j y).maj)
    hg _ ?_).symm⟩
  intro j y
  let x := (levelAt i).act (g (pr j))⁻¹ y
  have hc := R.continued_sample (frames i) (levels i) (pr j) h₀ hi (xb u) (sheet (pr j))
    τ hb.1 hb.2 hρ hr hσ hκ hs hk (ζ j) θ hlit hs' hk'
    (hsmall (pr j)) q₀ x
  exact hc.2.trans (eval_vertex_congr (lift (pr j)) τ (w := subPt s τ w)
    (fun a => (hpt a).symm) (fun h => (hroot j h).symm) x)

/-- The moving-gate equality in a leaf window at every Fourier
sample and branch. Price, the germ and convergence are checked
before the phases. This version assumes the ordinary increments
vanish at the unphased point. -/
theorem sampledGate_read [DecidableEq Λ] {N₀ d₀ : ℕ}
    (τ : qbar →+* ℂ) (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (τ.comp u))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    {ink : Ink (U₀).Var}
    (hlit : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₀ U₀), Lit ink ((X₀).route j shear) γ)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hsmall : ∀ j, ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ t, ‖z t‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series (lift j) x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z ((lift j).marking f)))
    (ω : Circle) (θ : Λ → Circle) (q₀ : (levelAt i).A →+* ℂ)
    (act : (Γ (levels i)) → Equiv.Perm Y₀) (d m : ℕ)
    (shear : Fin (l + 1) → Equiv.Perm Y₀)
    {Z : Type} [Fintype Z] [DecidableEq Z]
    (s : Subst (U₀).Var Z qbar) (ψ : Z ↪ Λ)
    (hkeep : none ∉ s.moved) (hkeep' : some 0 ∉ s.moved)
    (hψ : ψ (s.ι (some 0)) = iσ) (hψ' : ψ (s.ι none) = iκ)
    (hpt : ∀ x, x ≠ 0 → subPt s τ (tint e W θ ∘ ψ) (some x) = 0)
    (hconv : ∀ j y, RunConv s τ (tint e W θ ∘ ψ) (((routeAt shear) j).1 y)) :
    let γ := routeAt shear
    let hγ := fun j y => (hlit pr shear γ j).2.rooted s hkeep y
    let G := gate (M := M₀) HahnSeries.C act d m shear fun j =>
      substMarking s (γ j).1 (hγ j)
    AbsoluteGate τ (tint e W θ ∘ ψ) G ∧ ∀ a : Fin N₀, ∀ r : Fin d₀,
      let w := FourierPump.read iσ iκ ω (tint e W θ) a r ∘ ψ
      ∃ hg : AbsoluteGate τ w G,
        (gate (M := M₀) τ act d m shear fun j =>
          (levelAt i).push (g (pr j)) (sample b e W iσ iκ ρ (i, pr j)
            (ω ^ r.val) (angles iσ a θ) q₀ (τ.comp u))) = evalUnit τ w G hg := by
  intro γ hγ G
  refine ⟨⟨absoluteM_gate_subst τ (M := M₀) act d m shear s (γ := fun j => (γ j).1) hγ hconv,
    absoluteM_gate_inv_subst τ (M := M₀) act d m shear s (γ := fun j => (γ j).1) hγ hconv⟩,
    fun a r => ?_⟩
  obtain ⟨hroot, hbase⟩ :=
    read_subPt s τ ψ iσ iκ ω a r hkeep' hkeep hψ hψ' e W θ
  refine R.sampledGate_eval paths frames levels u i h₀ hi pr g τ b hb hρ hr hσ hs hk hκ
    hlit hs' hk' hsmall (fun _ => ω ^ r.val) (angles iσ a θ) q₀ act d m shear
    s _ hkeep (fun x => ?_) (fun _ _ => hroot)
    (fun j y => read_converges s τ ψ iσ iκ ω a r _ _ (hconv j y))
  rw [hbase]
  by_cases h : x = 0
  · simp [h]
  simp [h, hpt x h]

end BlockModel
end SectionConjecture.LogBound.TraceCharts
