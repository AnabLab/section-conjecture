import SectionConjecture.LogBound.SeedEstimates.PaidPage
import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Products
import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Constant

/-!
# Simultaneous corrections for one tensor grade

Trcal 349–366, #3672 Test B. Keep both endpoints in the original
index type of the expression. The same integral change acts at both
ends, before reading any grade on the grid. The normalized log branch,
the disk, the horizontal parameter and the turn are common to all arms.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid Groups
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open HodgeState Schanuel Circuit Real VariationTuple
open ArchSlice.Wire.Letters
open scoped Alphabet

variable {O P : VariationTuple} {s τ : ℂ} {r : ℝ}

def both (H : Correction O) (K : Correction P) : Correction (O.join P)
  | .inl j => H j
  | .inr j => K j

variable {φ : Transit.Move} {f : O.RayLift φ s τ} {g : P.RayLift φ s τ}
    {H : Correction O} {K : Correction P}

theorem Clear.both_arms (h : Clear f H r) (k : Clear g K r) :
    Clear (f.pair g) (both H K) r where
  cont
    | .inl j => h.cont j
    | .inr j => k.cont j
  good z hz
    | .inl j => h.good z hz j
    | .inr j => k.good z hz j
  small z hz
    | .inl j => h.small z hz j
    | .inr j => k.small z hz j

def End.pair {z} (p : End f H z) (q : End g K z) : End (f.pair g) (both H K) z where
  mark := p.mark.pair q.mark
  ray
    | .inl j => p.ray j
    | .inr j => q.ray j
  point_X
    | .inl j => p.point_X j
    | .inr j => q.point_X j
  root
    | .inl j => p.root j
    | .inr j => q.root j
  runs
    | .inl j => p.runs j
    | .inr j => q.runs j

variable [Current] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- One pair of smooth readings in the appointed coordinates. The
right hand side reads the actual corrected line at its radial end. -/
def SweepAt (V : TensorPresentation O I) (s τ : ℂ) (r : ℝ) (x y : Smooth I) : Prop :=
  ∃ (f : O.RayLift (RingHom.id ℂ) s τ) (H : Correction O), Clear f H r ∧
    ∃ (p : End f H (Puiseux.q τ)) (d : GL I ℤ_[2]),
      x = placed d (V.value f) ∧
      y = placed d ⟨V.F p.mark, V.B, padic (V.tr p.route)⟩

variable {V : TensorPresentation O I} {W : TensorPresentation P J}
    {x y : Smooth I} {z w : Smooth J}

omit [Current] in
private theorem actual_move (V : TensorPresentation O I) (a : O.Mark) (A : GL I ℤ_[2]) :
    (⟨V.F a, V.B, padic A⟩ : Smooth I).moveZ = A :=
  integral_eq _ rfl

omit [Current] in
private theorem placed_tensor (d : GL I ℤ_[2]) (e : GL J ℤ_[2])
    (a : O.Mark) (b : P.Mark) (A : GL I ℤ_[2]) (B : GL J ℤ_[2]) :
    (placed d ⟨V.F a, V.B, padic A⟩).tensor (placed e ⟨W.F b, W.B, padic B⟩) =
      placed (glTens (d,e)) ⟨(V.tensor W).F (a.pair b), (V.tensor W).B,
        padic (glTens (A,B))⟩ := by
  refine Smooth.ext rfl rfl ?_
  simp only [Smooth.tensor, placed, actual_move]
  rw [← map_glTens, ← map_mul glTens]
  rfl

omit [Current] in
private theorem placed_dual (d : GL I ℤ_[2]) (a : O.Mark) (A : GL I ℤ_[2]) :
    (placed d ⟨V.F a, V.B, padic A⟩).dual =
      placed (glDual d) ⟨V.dual.F a, V.dual.B, padic (glDual A)⟩ := by
  refine Smooth.ext rfl rfl ?_
  simp only [Smooth.dual, placed, actual_move]
  rw [← map_glDual, ← map_mul glDual]

theorem SweepAt.tensor (h : SweepAt V s τ r x y) (k : SweepAt W s τ r z w) :
    SweepAt (V.tensor W) s τ r (x.tensor z) (y.tensor w) := by
  obtain ⟨f,H,h,p,d,rfl,rfl⟩ := h
  obtain ⟨g,K,k,q,e,rfl,rfl⟩ := k
  exact ⟨f.pair g, both H K, h.both_arms k, p.pair q, glTens (d,e),
    placed_tensor (V := V) (W := W) d e f.mark g.mark (V.tr f.route) (W.tr g.route),
    placed_tensor (V := V) (W := W) d e p.mark q.mark (V.tr p.route) (W.tr q.route)⟩

theorem SweepAt.dual (h : SweepAt V s τ r x y) :
    SweepAt V.dual s τ r x.dual y.dual := by
  obtain ⟨f,H,h,p,d,rfl,rfl⟩ := h
  exact ⟨f, H, h, p, glDual d,
    placed_dual (V := V) d f.mark (V.tr f.route),
    placed_dual (V := V) d p.mark (V.tr p.route)⟩

theorem SweepAt.unit :
    SweepAt (TensorPresentation.unit VariationTuple.empty I) s τ r
      (Smooth.unit I) (Smooth.unit I) := by
  let f : VariationTuple.empty.RayLift (RingHom.id ℂ) s τ := fun j => Empty.elim j
  let H : Correction VariationTuple.empty := fun j => Empty.elim j
  let p : End f H (Puiseux.q τ) :=
    ⟨fun j => Empty.elim j, fun j => Empty.elim j, fun j => Empty.elim j,
      fun j => Empty.elim j, fun j => Empty.elim j⟩
  refine ⟨f, H, ⟨fun j => Empty.elim j, fun _ _ j => Empty.elim j, fun _ _ j => Empty.elim j⟩,
    p, 1, ?_, ?_⟩ <;>
    refine Smooth.ext rfl rfl ?_ <;>
    change 1 = padic (_ * 1) <;>
    rw [integral_eq _ (A := 1) rfl, mul_one, map_one]

variable {L : TensorBand} {k c u : ℝ} {a : ThermalData k} {t : Therm}
    {G : GridW a t} {e : ℝ} {N : ℕ}

/-- Apply the grid estimate once at the product rank. -/
theorem SweepAt.cost {A : TensorPresentation O L.n} {X Y : Smooth L.n}
    (h : SweepAt A s τ r X Y) (grid : PairingBounds L A.B G u e N)
    (hk : 0 ≤ k) (small : exp (-k/4) ≤ 1/8)
    (hc : 1 ≤ c) (speed : u ≤ c) (hr : exp (-k/4) ≤ r)
    (hw : ‖Puiseux.q τ‖ = exp (-c * k)) :
    dist (recenter X G L.R) (recenter Y G L.R) ≤ 4 * exp (-k/4) := by
  obtain ⟨f,H,h,p,d,rfl,rfl⟩ := h
  rw [placed_dist]
  exact End.recenter_cost A grid h hk small hc speed hr hw p

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
