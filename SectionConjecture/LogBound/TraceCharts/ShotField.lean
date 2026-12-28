import SectionConjecture.LogBound.TraceCharts.ShotFamily
import SectionConjecture.LogBound.PriceChange.ArrayField
import SectionConjecture.LogBound.PriceChange.IssuedSlotsBelt

/-!
# A finite coefficient test for the wires of a marked H reading

Trchoice 22–28 and trmark 465–483, trmean 217–250. The lift is on the original
étale chart. One finite field contains the moved inputs of each
wire, including the infinite substituted series. This supplies
the field test of the array before selecting its embedding. The original
price also certifies the common ramification at each shot.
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

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

variable [DecidableEq J] {b₀ : ℕ}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver
variable {u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar}
  {h₀ : 1 ≤ b₀}

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

open SeedEstimates.ArchSlice
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {R paths frames levels L₁ π u₁}
    {ℓ : PrescribedBranch ℂ} {e₁ : J₁ → ℕ+}
variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p j))
    (prices : ∀ j, R.ShotPrice paths frames levels u (f j).i h₀ (f j).hi L₁ π u₁ e₁ ℓ)
    (σ₁ : qbar →+* ℂ)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle)

/-- The coefficient hypothesis of `MarkedArray.fieldTest_iff` at one
occurrence. It holds for an arbitrary admissible price and phase. -/
theorem beltRead_finiteInputs [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [FiniteDimensional ℚ E₁]
    (j : B₀ × Fin v.N) :
    ((beltRead v f prices σ₁ depth hs₁ hc₁ phase).moving.r j).FiniteInputs := by
  let W := R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames (f j).i) b₀)
  obtain ⟨control⟩ := L₁.control W (π.comp R.coverBase)
  exact control.plug_field W L₁ (π.comp R.coverBase) u₁

open CostedLists OperandSheets PriceChange LeafTemplates Groups
open ShearCalibration AnnularComparison
local instance shotFieldSky : InterpolationSystem := recovery.sky

variable {η₀ η' : ℝ} {s₀ : SeedEstimates.Program κ η' J₀ ε} {n₀ : ℕ} {M : Reg ℕ}
  {w₀ : ℕ} [NeZero w₀] {d : ℕ → ℕ} [∀ i, NeZero (d i)]
  {R₀ : Type} {m m' : Menu} {hm : v.prep.meal.menu = m} {hm' : s₀.prep.meal.menu = m'}
  {t C₁ ζ : ℝ} {r : R₀ → List ℝ} {fit : Fits (Sum.elim (pairSites κ m m') r) t}
  {F : SignalTerms.Tree R₀} {q₀ : ℕ} {hc : 0 < C₁} {K₀ : ℝ} {hz : 0 < ζ}
  {D₀ : DigitLayout (v.page η₀ n₀) M (scalarPage s₀ n₀) (pairSites κ m m') r}
  {hw : ((v.page η₀ n₀).prod (M.prod (scalarPage s₀ n₀))).Dyadic}
  {i j N₀ : ℕ} {c₀ : RowLaws.Parameters} {hk : 2 ≤ κ} {cap δ : ℝ} {env : Envelope}
  {Δ : Type} {layout : RoleSlots.Slots Δ c₀.ordinary c₀.privateDim}
  {wind : RoleSlots.Arc Δ → ℕ+} {shift : RoleSlots.Arc Δ → Circle}
  {ord : RoleSlots.Orders} {dep : RoleSlots.Depths} {σ₀ : ℝ}

/-- A single occurrence in the issued ordering suffices to determine
the exact moving cusp order for every shot in the program. -/
theorem beltRead_order
    (row : BeltRows v η₀ s₀ n₀ M w₀ d hm hm' fit F q₀ hc K₀ hz D₀ hw i c₀ N₀ hk j cap δ env)
    (role : row.RoleView layout wind shift ord dep σ₀) (z : row.A)
    (read : row.p z = beltRead v f prices σ₁ depth hs₁ hc₁ phase)
    (t : B₀ × Fin v.N) :
    ord.em.val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (f t).i))) := by
  have eq := role.moving_data.2.1.symm.trans (row.cusp_order z t)
  rw [read] at eq
  exact congrArg PNat.val (eq.trans (prices t).ramification.symm)

end BlockModel
end SectionConjecture.LogBound.TraceCharts
