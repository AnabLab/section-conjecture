import SectionConjecture.LogBound.TraceCharts.GraphAssembly
import SectionConjecture.LogBound.TraceCharts.SeedGraph

/-!
# Tickets of a full joint marking at an ordinary vertex

Trmark 189–211. Restrict one point of the full marking algebra at
a named seed and vertex. Keep the evaluation on every room function
and the full constant series, in addition to the complex ticket.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.SeedLines.AtOrder

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open VolumeComparison Puiseux MovingGates
open scoped Classical
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport Availability

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}
  {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e : ℕ+) (he : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e.val)
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

variable (v : Σ t, J t) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ levels v.1)
  (u : joint a F levels e he →+* qbar) (τ : qbar →+* ℂ)

local notation "r" => room a F levels e he v
local notation "δ" => point a F levels e he u v
local notation "χ" => base a F levels e he u

/-- A complex ticket reads this particular projection of the joint point,
including its formal marking on the fibre. -/
def Ticket (m : (a.line v.1).cage.W.Mark)
    (x : (a.line v.1).cage.W.Fiber m ((F v.1).level (levels v.1))) : Prop :=
  ∃ t : (r).M →+* qbar,
    (∀ z, t (algebraMap (r).E (r).M z) = (δ) ((a.line v.1).seedRes (he v.1) v.2 z)) ∧
    (∀ f, x f = τ (t ((r).take f))) ∧
    ∀ f, (TateSeeds.fibre
      ((a.line v.1).M.D.coords (a.line v.1).M.line (a.line v.1).M.cusp ((F v.1).level b₀))).run
      (((a.line v.1).seedSampledVertex (he v.1) v.2 h₀ hb χ δ).1 f) =
        HahnSeries.C (t ((r).take f))

/-- Read the ticket at the actual mark of the return, provided the joint
point evaluates over this end of the graph. -/
theorem ticket (m : (a.line v.1).cage.W.Mark)
    (x : C.P.Cover B.ring →+* ℂ)
    (overBase : τ.comp χ = x)
    (ho : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes)
    (hbase : ∀ z : (a.line v.1).M.D.R,
      (a.line v.1).cage.W.loc m (algebraMap (a.line v.1).M.D.R (a.line v.1).M.line.B z) =
        x ((a.line v.1).coverBase z))
    (hw : (a.line v.1).cage.W.loc m (a.line v.1).M.line.w =
      x ((a.line v.1).coverBase ((a.line v.1).M.centre v.2))) :
    ∃ y, Ticket a F levels e he v h₀ hb u τ m y := by
  subst x
  obtain ⟨t, y, ht⟩ := (a.line v.1).ordinary_ticket (he v.1) v.2 h₀ hb χ ho δ τ m hbase hw
  exact ⟨y, t, ht⟩

variable (v₀ : Σ t, J t) (x₁ x₂ : C.P.Cover B.ring →+* ℂ)

/-- Witnesses for both tickets of the same ordinary return, on any two
full markings above the two readings. No equality between the two
markings is imposed. -/
def Available (p₀ : EmbeddingReturn (a.line v₀.1).cage.W) : Prop :=
  ∀ {b' : ℕ} (h : 1 ≤ b') (hl : b' ≤ levels v₀.1)
    (u₁ u₂ : joint a F levels e he →+* qbar) (τ₁ τ₂ : qbar →+* ℂ),
    τ₁.comp (base a F levels e he u₁) = x₁ → τ₂.comp (base a F levels e he u₂) = x₂ →
      ∃ x y, Ticket a F levels e he v₀ h hl u₁ τ₁ p₀.x x ∧
        Ticket a F levels e he v₀ h hl u₂ τ₂ p₀.y y

theorem available (p₀ : EmbeddingReturn (a.line v₀.1).cage.W)
    (ho : (a.line v₀.1).M.centre v₀.2 ∉ (a.line v₀.1).M.line.holes)
    (h₁ : ∀ z : (a.line v₀.1).M.D.R,
      (a.line v₀.1).cage.W.loc p₀.x
        (algebraMap (a.line v₀.1).M.D.R (a.line v₀.1).M.line.B z) = x₁ (a.coverBase v₀.1 z))
    (hw₁ : (a.line v₀.1).cage.W.loc p₀.x (a.line v₀.1).M.line.w =
      x₁ (a.coverBase v₀.1 ((a.line v₀.1).M.centre v₀.2)))
    (h₂ : ∀ z : (a.line v₀.1).M.D.R,
      (a.line v₀.1).cage.W.loc p₀.y
        (algebraMap (a.line v₀.1).M.D.R (a.line v₀.1).M.line.B z) = x₂ (a.coverBase v₀.1 z))
    (hw₂ : (a.line v₀.1).cage.W.loc p₀.y (a.line v₀.1).M.line.w =
      x₂ (a.coverBase v₀.1 ((a.line v₀.1).M.centre v₀.2))) :
    Available a F levels e he v₀ x₁ x₂ p₀ := by
  intro b' h hl u₁ u₂ τ₁ τ₂ hu₁ hu₂
  obtain ⟨x, hx⟩ := ticket a F levels e he v₀ h hl u₁ τ₁ p₀.x x₁ hu₁ ho h₁ hw₁
  obtain ⟨y, hy⟩ := ticket a F levels e he v₀ h hl u₂ τ₂ p₀.y x₂ hu₂ ho h₂ hw₂
  exact ⟨x, y, hx, hy⟩

end SectionConjecture.LogBound.TraceCharts.SeedLines.AtOrder
