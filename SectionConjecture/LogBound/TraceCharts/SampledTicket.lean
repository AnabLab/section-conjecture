import SectionConjecture.LogBound.TraceCharts.SeedWire
import SectionConjecture.LogBound.TraceCharts.SeedClosed
import SectionConjecture.LogBound.SeedEstimates.ZeroTicket

/-!
# The zero vertex of a sampled wire

Trmark 197–212 and 257–266. Read the chosen joint point at the
first named vertex. The order is fixed by the ticket of the whole
family and repeated visits use the same coordinate and translation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}


open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Arith LocalSplitting FullRows Specialize EndpointBase

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring

local notation "xb" => AtOrder.base a F levels e₀ he₀
local notation "levelAt" i => SeedLine.seedLevel (a.line i) (F i) (levels i)

variable {l b₀ : ℕ} (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
    (pr : Fin (l + 1) → J i) (g : J i → GL (F i).I (ZMod (2 ^ levels i)))

local notation "U₀" => SeedLine.seedCoords (a.line i) (F i) b₀
local notation "M₀" => SeedLine.seedMarked (a.line i) (he₀ i) h₀ hi (RingHom.comp (xb u) (a.coverBase i))
local notation "X₀" => SeedLine.spread (a.line i) (SeedFrames.level (F i) b₀)
local notation "sheet" j => AtOrder.point a F levels e₀ he₀ u (Sigma.mk i j)

open Receiver
open SeedEstimates.ArchSlice (Wire issuedRoom issuedLaws)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

variable (ink : Ink ((a.line i).M.D.coords (a.line i).M.line (a.line i).M.cusp ((F i).level b₀)).Var)
    (hlit :
      let X' := (a.line i).spread ((F i).level b₀)
      let M' := a.sampledWireChart F levels e₀ he₀ u i h₀ hi
      let U' := (a.line i).M.D.coords (a.line i).M.line (a.line i).M.cusp ((F i).level b₀)
      ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J i) (shear : Fin (l + 1) → Equiv.Perm Z)
        (γ : (X'.route j shear).Markings M' U'), Lit ink (X'.route j shear) γ)
    (e₁ : J₁ → ℕ+) (C₁ B₁ : Airy qbar) (n₁ : ℕ) (T₁ : Option Nat.Primes → Finset J₁)
    (hsub :
      let M' := a.sampledWireChart F levels e₀ he₀ u i h₀ hi
      let U' := (a.line i).M.D.coords (a.line i).M.line (a.line i).M.cusp ((F i).level b₀)
      let s' := u₁.plug (L₁.increments U' (π.comp (a.coverBase i)))
      s'.Fits (rootOrders M' U') e₁ none ink (s'.after I₁ ink C₁ B₁ n₁ T₁))
    {ℓ : PrescribedBranch ℂ} (σ₁ : qbar →+* ℂ)
    (hd : (a.sampledWireChart F levels e₀ he₀ u i h₀ hi).e = ℓ.d)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle) (jets : ℕ) {band : TensorBand}
    (act : ∀ a j, GL (F i).I (ZMod (2 ^ levels i)) →* Equiv.Perm (band.area a j))
    (sh : ∀ a j, Fin (l + 1) → Equiv.Perm (band.area a j))

local notation "choices₀" => (fun j => SeedLine.seedRoomChoice (a.line i) (he₀ i) j h₀ hi
  (xb u) (sheet j))
local notation "fit₀" => OverSpread.route_fit (M := M₀) X₀ (qbar.subtype.comp (xb u))
  qbar.subtype rfl pr (fun _ => Equiv.refl Unit)

local notation "shot₀" => a.sampledWire F levels e₀ he₀ u i h₀ hi pr g L₁ π u₁
  ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh

/-- The marked room at each visit uses the projection from the full
issued product. -/
def sampledRoom (k : Fin (l + 1)) : (shot₀).AtRoom k :=
  issuedRoom X₀ (qbar.subtype.comp (xb u)) qbar.subtype rfl choices₀
    pr fit₀ g (issuedLaws M₀) ink (hlit pr (fun _ => Equiv.refl Unit)) u₁
    (L₁.increments U₀ (π.comp (a.coverBase i))) e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd
    depth hs₁ hc₁ phase jets act sh k

local notation "room₀" => a.sampledRoom F levels e₀ he₀ u i h₀ hi pr g L₁ π u₁
  ink hlit e₁ C₁ B₁ n₁ T₁ hsub σ₁ hd depth hs₁ hc₁ phase jets act sh

theorem sampledRoom_at (k : Fin (l + 1)) : ((room₀) k).g = g (pr k) := rfl

local notation "R₀" => a.line i
local notation "init₀" => SeedLine.seedRoom R₀ (he₀ i) (pr 0)

/-- The actual ticket used at the first position of the paid row.
The constant on every room element is the reading of that sheet of
the joint cover. In particular the converse comparison may test
equality of the entire closed point. -/
theorem ticket_at_cusp (centre : (shot₀).r.centre 0 = (shot₀).S.c)
    (arc : (shot₀).r.arc 0 = Polynomial.X) :
    let ticket := ((room₀) 0).ticket centre arc
    ticket.step = (g (pr 0))⁻¹ ∧
    ∃ (r : Room (shot₀).S.c (shot₀).M.F (shot₀).M.e)
      (f : r.E ≃+* (init₀).E) (v : r.E →+* qbar) (hv : r.Over (shot₀).M.q v),
      FullRoom r ∧
      ticket.central.1 = (RoomEndpoint.liftThrough (shot₀).M (shot₀).U r v hv).marking ∧
      ∀ x, v x = (sheet (pr 0)) ((R₀).seedRes (he₀ i) (pr 0) (f x)) := by
  intro ticket
  obtain ⟨r, f, full, read⟩ :=
    (R₀).sampled_closed (he₀ i) (pr 0) h₀ hi (xb u) centre
  obtain ⟨v, hv, eq, eval⟩ := read (sheet (pr 0))
  exact ⟨rfl, r, f, v, hv, full, eq, eval⟩

end SeedLines
end SectionConjecture.LogBound.TraceCharts
