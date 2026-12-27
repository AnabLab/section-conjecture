import SectionConjecture.LogBound.SeedEstimates.Puncture
import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import SectionConjecture.LogBound.SeedEstimates.FamilyFrames
import SectionConjecture.LogBound.SeedCategory.PivotStrata

/-!
# The actual leaf frames and the two readings of the ordered plan

For M3 the formal chart is fixed before the compact window. The
horizontal curves are supplied later, with one per occurrence. The
same period comparison identifies readings at every arrow.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push pull std)
open SeedCategory
open scoped LaurentSeries PowerSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {n : FI} {B : P → PointComparison n}
    {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- One occurrence in its own de Rham frame, before restricting to a compact family. -/
structure Input.Chart (s : Input R P) where
  m : ℕ
  order : Fin m ≃ s.n.α
  deg : s.n.α → ℤ
  T : GL s.n R⟦X⟧
  flag : ∀ {K : Type} [Field K] (ψ : R →+* K), s.flag K ψ = framed (Pivot.spec ψ T.val) deg


def Input.Chart.Bounds {s : Input R P} (l : s.Chart) (φ : P → R →+* ℂ)
    (U : P → ℂ → Matrix s.n s.n ℂ) (W : Set P) : Prop :=
  (∀ p ∈ W, ∀ i j, taylorSeries 0 (fun z => U p z i j) = PowerSeries.map (φ p) (l.T.val i j)) ∧
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ FrameFamilyBounds W (l.deg ∘ l.order)
    (fun p z => (U p z).submatrix l.order l.order) r C

/-- Independent inputs at distinct occurrences, including repeated labels. -/
def Plan.Charts (d : Plan φ n B Y) : Type := by
  induction d with
  | fuel s => exact s.Chart
  | plus _ _ a b => exact a × b
  | map _ _ _ _ a | comap _ _ _ _ a => exact a

/-- A horizontal frame at each occurrence, allowed to depend on the chosen window. -/
def Plan.Curves (d : Plan φ n B Y) : Type := by
  induction d with
  | fuel s => exact P → ℂ → Matrix s.n s.n ℂ
  | plus _ _ a b => exact a × b
  | map _ _ _ _ a | comap _ _ _ _ a => exact a

def Plan.covered (d : Plan φ n B Y) : d.Charts → d.Curves → Set P → Prop := by
  induction d with
  | fuel s => exact fun l => Input.Chart.Bounds (s := s) l φ
  | plus _ _ a b => exact fun l u W => a l.1 u.1 W ∧ b l.2 u.2 W
  | map _ _ _ _ a | comap _ _ _ _ a => exact a

/-- The actual punctured Betti family in the ordered tree. -/
def Plan.read (d : Plan φ n B Y) : d.Charts → d.Curves → P → ℂ → Tape ℂ n := by
  induction d with
  | fuel s => exact fun l u p z => push ((s.shot p).P.val * u p z) (std l.deg)
  | plus _ _ a b => exact fun l u p z => ModuleFlag.plus (a l.1 u.1 p z) (b l.2 u.2 p z)
  | map _ f _ _ a => exact fun l u p z => push (f.betti.map (algebraMap ℚ ℂ)) (a l u p z)
  | comap _ f _ _ a => exact fun l u p z => pull (f.betti.map (algebraMap ℚ ℂ)) (a l u p z)

/-- The same ordered diagram in its de Rham coordinates, evaluated at the mark. -/
def Plan.horizontal (d : Plan φ n B Y) : d.Charts → d.Curves → P → ℂ → Tape ℂ n := by
  induction d with
  | fuel s => exact fun l u p z => push (u p z) (std l.deg)
  | plus _ _ a b => exact fun l u p z => ModuleFlag.plus (a l.1 u.1 p z) (b l.2 u.2 p z)
  | map _ f _ _ a => exact fun l u p z => push (f.dr.map (φ p)) (a l u p z)
  | comap _ f _ _ a => exact fun l u p z => pull (f.dr.map (φ p)) (a l u p z)

omit [Tangent.Current] in
private theorem pull_push_period {i : Type} [Fintype i] [DecidableEq i]
    (g : GL i ℂ) (F : Tape ℂ i) : pull g.val (push g.val F) = F := by
  have hi : Function.Injective g.val.mulVecLin := Matrix.mulVec_injective_of_isUnit g.isUnit
  exact funext fun k => Submodule.comap_map_eq_of_injective hi (F k)

/-- Changing to Betti coordinates commutes with reading the entire tree.
At each step the same period matrix intertwines both realizations of the arrow. -/
theorem Plan.read_eq (d : Plan φ n B Y) (l : d.Charts) (u : d.Curves) (p : P) (z : ℂ) :
    d.read l u p z = push (B p).P.val (d.horizontal l u p z) := by
  induction d with
  | fuel s => exact FlagInterpolation.push_mul (s.shot p).P.val (u p z) (std l.deg)
  | @plus i j X Y F G a b ha hb =>
    change a.Charts × b.Charts at l
    change a.Curves × b.Curves at u
    change ModuleFlag.plus (a.read l.1 u.1 p z) (b.read l.2 u.2 p z) =
      push (fromBlocks (X p).P.val 0 0 (Y p).P.val)
        (ModuleFlag.plus (a.horizontal l.1 u.1 p z) (b.horizontal l.2 u.2 p z))
    rw [ha, hb]
    exact (FlagInterpolation.push_pair (A := (X p).P.val) (B := (Y p).P.val)
      (F := a.horizontal l.1 u.1 p z) (G := b.horizontal l.2 u.2 p z)).symm
  | @map i j X Y F a f agree _ ha =>
    change a.Charts at l
    change a.Curves at u
    change push (f.betti.map (algebraMap ℚ ℂ)) (a.read l u p z) =
      push (Y p).P.val (push (f.dr.map (φ p)) (a.horizontal l u p z))
    rw [ha, ← FlagInterpolation.push_mul, ← FlagInterpolation.push_mul, (agree p).P]
  | @comap i j X Y G a f agree _ ha =>
    change a.Charts at l
    change a.Curves at u
    change pull (f.betti.map (algebraMap ℚ ℂ)) (a.read l u p z) =
      push (X p).P.val (pull (f.dr.map (φ p)) (a.horizontal l u p z))
    have hs : Function.Surjective (X p).P.val.mulVecLin :=
      Matrix.mulVec_surjective_iff_isUnit.mpr (X p).P.isUnit
    have hinj : Function.Injective (pull (X p).P.val) :=
      fun _ _ e => funext fun k => Submodule.comap_injective_of_surjective hs (congrFun e k)
    apply hinj
    rw [ha, ← FlagInterpolation.pull_mul, ← (agree p).P, FlagInterpolation.pull_mul,
      pull_push_period, pull_push_period]

/-- At every mark of the window the ordered reading realizes the punctured family.
The Taylor comparison is made separately in each fuel occurrence's own frame. -/
theorem Plan.puncture (d : Plan φ n B Y) (l : d.Charts) (u : d.Curves)
    {W : Set P} (h : d.covered l u W) (p : P) (hp : p ∈ W) :
    Puncture p d (d.read l u p) := by
  induction d with
  | fuel s =>
    change s.Chart at l
    change P → ℂ → Matrix s.n s.n ℂ at u
    change l.Bounds φ u W at h
    obtain ⟨ht, r, C, hr, _, hf⟩ := h
    refine Puncture.fuel s l.deg (u p) ?_ ?_
    · intro i j
      obtain ⟨a, rfl⟩ := l.order.surjective i
      obtain ⟨b, rfl⟩ := l.order.surjective j
      exact hf.analyticAt hp (show ‖(0 : ℂ)‖ < r by simpa using hr) a b
    · have he : laurentMatrix (u p) = Pivot.spec (φ p) l.T.val := by
        ext i j
        rw [laurentMatrix, Matrix.of_apply, ht p hp i j]
        rfl
      rw [he, l.flag]
  | plus a b ha hb =>
    exact Puncture.plus (ha l.1 u.1 h.1) (hb l.2 u.2 h.2)
  | map _ f agree epi ha => exact Puncture.map f agree epi (ha l u h)
  | comap _ f agree mono ha => exact Puncture.comap f agree mono (ha l u h)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
