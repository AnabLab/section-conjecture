import SectionConjecture.LogBound.TraceCharts.ShotWire
import SectionConjecture.LogBound.TraceCharts.MovingAtoms

/-!
# The complex tag family on the joint cover

Trmean 217–250. A page of the physical preparation takes one shot
for each wire. Its complex read has no dependence on an enumeration
of the fibre. The common and arc expansions can compute it on different
alphabets because the two used phases agree.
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

local notation "N₁" => C.P.Cover B.ring
variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

variable [DecidableEq J] {b₀ : ℕ}

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))


open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open SeedEstimates.ArchSlice (Moving)
open scoped Grid Alphabet

local instance beltSky : InterpolationSystem := recovery.sky

/-- The data of the walk prior to a choice of sheet or of the substitution
at a particular lift. All the intermediate permutations are retained. -/
structure BeltSource (b₀ : ℕ) (D : TensorBand) where
  /-- The factor of the joint marking used for this shot. -/
  i : Λ₀
  /-- Its level projects to the bottom. -/
  hi : b₀ ≤ levels i
  /-- A centre of the marked chart. -/
  v : R.M.D.R →+* qbar
  /-- The fallback for the marking outside the continuation region. -/
  q : (R.lineLevel (frames i) (levels i)).A →+* ℂ
  /-- The number of steps. -/
  l : ℕ
  /-- The ordered list of vertices. -/
  pr : Fin (l + 1) → J
  /-- The translation at every named vertex. -/
  g : J → GL (Ix × Ix) (ZMod (2 ^ levels i))
  /-- Multiplier of the jet order. -/
  jets : ℕ
  /-- The representation on the page. -/
  act : ∀ a r, GL (Ix × Ix) (ZMod (2 ^ levels i)) →* Equiv.Perm (D.area a r)
  /-- The shears on that same page. -/
  sh : ∀ a r, Fin (l + 1) → Equiv.Perm (D.area a r)

namespace BeltSource

variable {R paths frames levels} {D : TensorBand}
  (x : R.BeltSource paths frames levels b₀ D) (κ η : ℝ) (n₀ r : ℕ)

/-- The prescribed degree and jet order at this scale and day. -/
def atom :=
  R.beltAtom paths frames levels x.i x.hi x.pr x.g x.jets x.act x.sh κ η n₀ r x.v x.q

end BeltSource

variable {R paths frames levels}
  {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
  {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε) (η : ℝ) (n₀ r : ℕ)
  (f : ∀ j, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p j))
  (h₀ : 1 ≤ b₀)
  (b : ((⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
  (τ : qbar →+* ℂ) [DecidableEq Λ]
  (θ : Λ → Circle) {N₀ : ℕ}

local notation "atom₀" j => BeltSource.atom (f j) κ η n₀ r

/-- Tags of the common complex cover, including the inner Fourier index.
The same values are used in every window before the preparation. -/
def beltTags (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ)
    (θ : Λ → Circle) (u : Towers →+* ℂ) (a : Fin N₀) :
    Tags (counter κ (melodies κ η) n₀) r (v.p.inputsOf ι₀) ℂ :=
  fun j => (atom₀ j).value h₀ b τ 1 e W iσ iκ ρ θ u a (0 : Fin 1)

local notation "tags₀" => beltTags v η n₀ r f h₀ b τ e W iσ iκ ρ θ

/-- Holomorphicity at each tag on every local lift of the joint cover. -/
theorem beltTags_holo {I₀ : Type} [Fintype I₀] {V₀ : Set (I₀ → ℂ)} {ρ₀ : ℝ}
    (u : (I₀ → ℂ) → Towers →+* ℂ) (hV : IsOpen V₀)
    (hu : ∀ z ∈ V₀, ∀ y, AnalyticAt ℂ (fun w => u w y) z)
    (hb : ∀ z ∈ V₀, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (u z))
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : ∀ j, (e iκ).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (f j).i))))
    (a : Fin N₀) (j : B₀ × Fin v.N) :
    Holo V₀ fun z => ((tags₀) (u z) a j).val :=
  (atom₀ j).holo h₀ b τ 1 e W iσ iκ ρ θ u hV hu hb hρ hlt hr hσ hs hk (hκ j) a (0 : Fin 1)

set_option maxHeartbeats 400000 in
/-- Transfer the whole tag family, including the inverse matrices,
using only the two common phases and the given sheet. -/
theorem beltTags_shared {Λ' : Type} [Fintype Λ'] [DecidableEq Λ']
    {e' : Λ' → ℕ+} {W' : Λ' → ℝ} {jσ jκ : Λ'} {ρ' : ℝ} (θ' : Λ' → Circle)
    (u : Towers →+* ℂ) (hb : R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b u)
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hρ' : 1 < ρ')
    (hr' : ∀ z ∈ ball (0 : Λ' → ℂ) ρ', ∀ l, H₀ * (1 + L₀) < W' l →
      ‖scale e' W' l z‖ ^ (e' l).val < exp (-H₀ * (1 + L₀)))
    (he : e iσ = e' jσ) (he' : e iκ = e' jκ) (hw : W iσ = W' jσ) (hw' : W iκ = W' jκ)
    (hκ : ∀ j, (e iκ).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (f j).i))))
    (hne : iσ ≠ iκ) (hne' : jσ ≠ jκ)
    (hsame : tint e W θ iσ = tint e' W' θ' jσ) (ht : tint e W θ iκ = tint e' W' θ' jκ)
    (a : Fin N₀) :
    (tags₀) u a = beltTags v η n₀ r f h₀ b τ e' W' jσ jκ ρ' θ' u a := by
  funext j
  let y := atom₀ j
  exact R.movingSample_eq paths frames levels b y.i h₀ y.hi y.v y.pr y.g y.q₀
    τ y.act y.d y.m y.shear 1 e W iσ iκ ρ θ y.v e' W' jσ jκ ρ' θ' u hb hρ hr hσ hs hk
    hρ' hr' (he.symm.trans hσ) (hs.trans_eq hw) (hk.trans_eq hw')
    (hκ j) ((congrArg PNat.val he'.symm).trans (hκ j)) hne hne' hsame ht a (0 : Fin 1)

end BlockModel
end SectionConjecture.LogBound.TraceCharts
