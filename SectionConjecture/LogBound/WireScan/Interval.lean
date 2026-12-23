import SectionConjecture.LogBound.WireScan.Repeat

/-!
# Projected intervals of the two valued readings

After Lemma 22.1 (`lem:compile5`) both terms must stay within
their own projected clipping intervals. Use the same repeated
frequency input for both. The second operand alone undergoes the
transfer on the present.
-/

open Matrix

namespace SectionConjecture.LogBound.WireScan

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Window (belt rack aisle)
open OAI.Analysis
open Filter ValuedAction WireTensor ValuedReading
open ValuedScan (cutAt scan)
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι α : Type} {W : ValuedEnvironment ι}
  {X : Reg ι} {P : ℕ} [NeZero P] (p : Fin P)
  {m : ι → ℕ} [∀ i, NeZero (m i)] [ValuedLatticeLaws]
  {u v : Term α} {G : Product W X} (k : G.Plays)

variable {V : α → Gate W ((belt P m).prod X)} {r : Bool → ℝ} {o : α}
  (hu : u.Sealed o (r false)) (hv : v.Sealed o (r true))
  (ho : V o = Gate.identity W _) (T : Bool → Gate W X)
  (Q : Gate W ((rack m).prod X))

/-- The common full program with the unused frequency register. -/
def compile (k : G.Plays) (hu : u.Sealed o (r false)) (hv : v.Sealed o (r true))
    (ho : V o = Gate.identity W _) : Compiled W ((belt P m).prod X) u v :=
  ((Product.origin W (belt P m)).prod G).compile
    (Product.plays_prod (Product.plays_origin ..) k) hu hv ho

/-- The left reading stays in the projected interval. -/
theorem left :
    Strip (((compile k hu hv ho).reading p T Q).x)
      (((T false).passive (rack m)).act (Product.repeatOn (rack m) k)) (r false) := by
  have h := hu.strip fun a => (V a).act (Product.repeatOn (belt P m) k)
  rw [ho, Gate.fixed] at h
  have t := (T false).interval p _ _ h (Gate.identity W _)
  rw [Gate.fixed, Gate.fixed, Gate.commute p (T false) (Product.repeatOn (belt P m) k),
    scan_repeat] at t
  exact t

/-- The transfer acts on the right baseline as well as the reading. -/
theorem right :
    Strip (((compile k hu hv ho).reading p T Q).y)
      (Q.act (((T true).passive (rack m)).act (Product.repeatOn (rack m) k))) (r true) := by
  have h := hv.strip fun a => (V a).act (Product.repeatOn (belt P m) k)
  rw [ho, Gate.fixed] at h
  have t := (T true).interval p _ _ h Q
  rw [Gate.commute p (T true) (Product.repeatOn (belt P m) k), scan_repeat] at t
  exact t

/-- The whole-register approximation controls the first operand in
the joint RMS over all windows. -/
theorem rms_left (Q : Fin P → Gate W ((rack m).prod X))
    (y : ValuedOriginComponent W ((belt P m).prod X)) :
    Flags.rms (fun j => dist (((compile k hu hv ho).reading j T (Q j)).x)
      (scan (ι := ι) j (((T false).passive (belt P m)).act y))) ≤
        dist (u.read fun a => (V a).act (Product.repeatOn (belt P m) k)) y := by
  have h := (T false).rms
    (u.read fun a => (V a).act (Product.repeatOn (belt P m) k)) y
    (fun _ => Gate.identity W _)
  simp only [Gate.fixed] at h
  exact h

/-- The transfer can depend on the window in the same RMS bound
for the second operand. -/
theorem rms_right (Q : Fin P → Gate W ((rack m).prod X))
    (y : ValuedOriginComponent W ((belt P m).prod X)) :
    Flags.rms (fun j => dist (((compile k hu hv ho).reading j T (Q j)).y)
      ((Q j).act (scan (ι := ι) j (((T true).passive (belt P m)).act y)))) ≤
        dist (v.read fun a => (V a).act (Product.repeatOn (belt P m) k)) y :=
  (T true).rms (v.read fun a => (V a).act (Product.repeatOn (belt P m) k)) y Q

end
end SectionConjecture.LogBound.WireScan
