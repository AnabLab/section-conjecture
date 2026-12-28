import SectionConjecture.LogBound.TraceCharts.RightZero
import SectionConjecture.LogBound.MarkedCharts.CuspTransfer
import SectionConjecture.LogBound.SeedEstimates.CompleteFace
import SectionConjecture.LogBound.TraceCharts.SeedVertices
import SectionConjecture.LogBound.TraceCharts.SeedRoute

/-!
# Reading regular cusp functions on matched tickets

Trmark 397–425. On the punctured room use the original frame comparison
and the retained root. Take the constant term only after returning to
functions regular at the cusp. The auxiliary convergence argument is
local to the chosen seed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MovingGates Specialize PadicMatch
open LocalSplitting TraceCharts
open scoped Classical

variable {S : Bottom} {U : Coords S} {M : MarkedChart S} (L : M.RoomLift U)
  {I : Type} [Fintype I] [DecidableEq I] (s : Subst U.Var I qbar) (keep : none ∉ s.moved)

theorem runPass_X :
    L.runPass s keep (algebraMap L.r.E L.r.M (L.r.rail Polynomial.X)) = s.run U.zRoot := by
  change s.run (L.pass _) = _
  rw [L.pass_algebraMap]
  change s.run ((((sew U.Var qbar).comp L.δ).comp L.r.rail) Polynomial.X) = _
  rw [L.sew_comp_lift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem runPass_regular (z : L.r.E) :
    L.runPass s keep (algebraMap L.r.E L.r.M z) = s.run (sew U.Var qbar (L.δ z)) := by
  exact congrArg s.run (L.pass_algebraMap z)

theorem vertex_eq_at_hole (hc : S.c ∈ S.C.holes) (f : M.F.A) :
    EndpointBase.vertexMarking L f = L.marking f := by
  exact HahnSeries.ext (funext fun i => by
    rw [EndpointBase.coeff_vertexMarking, ite_eq_left (Or.inl hc)])

theorem runPass_frame (hc : S.c ∈ S.C.holes) (f : M.F.A) :
    L.runPass s keep (L.r.take f) = s.run (EndpointBase.vertexMarking L f) := by
  exact congrArg s.run (L.vertex_eq_at_hole hc f).symm

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {v : Option Nat.Primes} (σ : qbar →+* completedAt v)
  (a : A → completedAt v) {b : B → completedAt v}
  (s₁ : Subst U.Var (A ⊕ B) qbar) (s₂ : Subst U.Var B qbar)

/-- The retained coordinate has the same specialization in both rooms. -/
theorem spec_root (hm : s₁.moved = s₂.moved)
    (hι : ∀ j, j ∉ s₁.moved → s₁.ι j = .inr (s₂.ι j)) (hn : none ∉ s₁.moved) :
    spec σ a (s₁.run U.zRoot) = up σ (s₂.run U.zRoot) := by
  apply spec_run_kept s₁ s₂ σ a hm hι
  intro i hi j hj
  have eq := HahnSeries.support_single_subset hi
  rw [Set.mem_singleton_iff] at eq
  rw [eq]
  exact Pi.single_eq_of_ne (fun (h : j = none) => hn (h ▸ hj)) _

end SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift
namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open VolumeComparison Puiseux MovingGates
open scoped Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace SeedLine

variable [IsAlgClosed k] [IsDomain T]
  {c₀ : T} (R : SeedLine C p q P Q c₀)
  {F : SeedFrames R.cage.W} {b : ℕ} {e : ℕ+} (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e.val)
  (j : J) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (χ : C.P.Cover B.ring →+* qbar)

local notation "r" => R.seedRoom he j
local notation "sepV" => R.seedClear F b j

open Arith Specialize PadicMatch LocalSplitting

local notation "U₀" => SeedLine.seedCoords R F b₀
variable (χ' : C.P.Cover B.ring →+* qbar)
  (x : Sol χ (R.seedSheet he j)) (y : Sol χ' (R.seedSheet he j))
  {A₁ B₁ : Type} [Fintype A₁] [Fintype B₁] [DecidableEq A₁] [DecidableEq B₁]
  {v : Option Nat.Primes} (ω : qbar →+* completedAt v)
  (a : A₁ → completedAt v) {b₁ : B₁ → completedAt v}
  (s₁ : Subst (SeedLine.seedCoords R F b₀).Var (A₁ ⊕ B₁) qbar) (s₂ : Subst (SeedLine.seedCoords R F b₀).Var B₁ qbar)

local notation "left₁" => R.seedRoomLift he j h₀ hb χ x
local notation "right₁" => R.seedRoomLift he j h₀ hb χ' y
local notation "γa" => R.seedSampledVertex he j h₀ hb χ x
local notation "γb" => R.seedSampledVertex he j h₀ hb χ' y

set_option maxHeartbeats 400000 in
/-- The common value of every regular room function is already determined by
the corrected arc ticket. Only the original frame needs a matching hypothesis. -/
theorem cusp_read (hc : R.M.centre j ∈ R.M.line.holes) (hb₁ : ∀ i, b₁ i ≠ 0)
    (hm : s₁.moved = s₂.moved)
    (hι : ∀ i : (SeedLine.seedCoords R F b₀).Var, i ∉ s₁.moved → s₁.ι i = .inr (s₂.ι i)) (hn : none ∉ s₁.moved)
    (conv : ∀ f, RunConv s₁ ω (Sum.elim a b₁) ((γa).1 f))
    (match₁ : ∀ f, spec ω a (s₁.run ((γa).1 f)) = up ω (s₂.run ((γb).1 f)))
    (z : (r).E) :
    let h := s₁.run (sew (U₀).Var qbar ((left₁).δ z))
    Absolute ω (Sum.elim a b₁) h ∧ (spec ω a h).coeff 0 = ω (y (R.seedRes he j z)) := by
  have := MarkedCharts.rootLaw
  have full := R.seedRoom_full he j
  have reads : FullRoom.Reads (r) := full.reads hc (R.seedPitch he j) full.range
  have hn' : none ∉ s₂.moved := hm ▸ hn
  have root :
      spec ω a ((left₁).runPass s₁ hn (algebraMap (r).E (r).M ((r).rail X))) =
        up ω ((right₁).runPass s₂ hn' (algebraMap (r).E (r).M ((r).rail X))) := by
    exact (congrArg (spec ω a) ((left₁).runPass_X s₁ hn)).trans <|
      (MarkedChart.RoomLift.spec_root ω a s₁ s₂ hm hι hn).trans <|
        congrArg (up ω) ((right₁).runPass_X s₂ hn').symm
  have frame (f : (F.level b).A) :
      Absolute ω (Sum.elim a b₁) ((left₁).runPass s₁ hn ((r).take f)) ∧
      spec ω a ((left₁).runPass s₁ hn ((r).take f)) =
        up ω ((right₁).runPass s₂ hn' ((r).take f)) := by
    have hf := (left₁).rooted_of_kept s₁ hn ((r).take f)
    have ha : (γa).1 f ∈ s₁.Rooted := by
      change EndpointBase.vertexMarking (left₁) f ∈ _
      exact ((left₁).vertex_eq_at_hole hc f).symm ▸ hf
    have ea := (left₁).runPass_frame s₁ hn hc f
    have eb := (right₁).runPass_frame s₂ hn' hc f
    exact ⟨(congrArg (Absolute ω (Sum.elim a b₁)) ea).mpr ((conv f).value ha).1,
      (congrArg (spec ω a) ea).trans ((match₁ f).trans (congrArg (up ω) eb.symm))⟩
  obtain ⟨habs, heq⟩ := full.cusp_transfer reads hc ω a hb₁
    ((left₁).runPass s₁ hn) ((right₁).runPass s₂ hn')
    ⟨(left₁).runPass_root s₁ hn ω (Sum.elim a b₁), root⟩ frame (algebraMap (r).E (r).M z)
  have ea := (left₁).runPass_regular s₁ hn z
  have eb := (right₁).runPass_regular s₂ hn' z
  refine ⟨(congrArg (Absolute ω (Sum.elim a b₁)) ea).mp habs, ?_⟩
  have ee := (congrArg (spec ω a) ea.symm).trans (heq.trans (congrArg (up ω) eb))
  refine (congrArg (fun f => f.coeff 0) ee).trans ?_
  rw [coeff_up]
  refine congrArg ω ((coeff_run_zero s₂ (sew (U₀).Var qbar ((right₁).δ z))).trans ?_)
  exact (coeff_zero_sew ((right₁).δ z)).trans
    (R.seedRoomLift_constant he j h₀ hb χ' y z)

set_option maxHeartbeats 400000 in
/-- Read both ends on the same regular deformation. The comparison with the
rooted room is required only on terms with zero right exponent. -/
theorem cusp_read_at (hc : R.M.centre j ∈ R.M.line.holes) (hb₁ : ∀ i, b₁ i ≠ 0)
    (hm : s₁.moved = s₂.moved)
    (hι : ∀ i : (SeedLine.seedCoords R F b₀).Var, i ∉ s₁.moved → s₁.ι i = .inr (s₂.ι i)) (hn : none ∉ s₁.moved)
    (conv : ∀ f, RunConv s₁ ω (Sum.elim a b₁) ((γa).1 f))
    (match₁ : ∀ f, spec ω a (s₁.run ((γa).1 f)) = up ω (s₂.run ((γb).1 f)))
    (z : (r).E) (g : Puiseux (A₁ ⊕ B₁) qbar) (hg : ∀ i ∈ g.support, 0 ≤ i)
    (heq : ∀ m : A₁ → ℤ, g.coeff (Sum.elim m 0) =
      (s₁.run (sew (U₀).Var qbar ((left₁).δ z))).coeff (Sum.elim m 0)) :
    ∃ h : g ∈ RightZero ω a,
      atOrigin ω a ⟨g, h⟩ = ω (x (R.seedRes he j z)) ∧
      rightZero ω a ⟨g, h⟩ = ω (y (R.seedRes he j z)) := by
  obtain ⟨ha, hv⟩ := R.cusp_read he j h₀ hb χ χ' x y ω a s₁ s₂ hc hb₁ hm hι hn conv match₁ z
  obtain ⟨hg', h₁, h₂⟩ := read_right_zero ω a hg heq ha
  refine ⟨hg', h₁.trans (congrArg ω ?_), h₂.trans hv⟩
  have h := heq 0
  rw [show Sum.elim (0 : A₁ → ℤ) (0 : B₁ → ℤ) = 0 from funext (by rintro (_ | _) <;> rfl),
    coeff_run_zero] at h
  exact h.trans ((coeff_zero_sew ((left₁).δ z)).trans
    (R.seedRoomLift_constant he j h₀ hb χ x z))

end SeedLine
end SectionConjecture.LogBound.TraceCharts
