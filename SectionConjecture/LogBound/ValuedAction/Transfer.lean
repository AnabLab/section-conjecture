import SectionConjecture.LogBound.ValuedAction.Builders

/-!
# The last gate commutes with the valued scan

Lemma 21.2 (`lem:inter5`), equations (21.2) and (22.1).
The same passive matrix acts on the full register, the suffix
and the present. The calculation is in the valued lattice before
any distance or volume is taken.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedAction

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {R : Reg ι}
  [ValuedLatticeLaws]

open Schanuel.Window (belt rack aisle blot)
open ValuedScan (scan cutAt)

variable {P : ℕ} [NeZero P] (p : Fin P)
  {m : ι → ℕ} [∀ i, NeZero (m i)]

variable {d : Bulk ι} {X Y Z : Presentation.Frame ι}

/-- An intertwining map for the two stages restricts and then
descends to the corresponding map of the present. -/
theorem restrict (c : Gain.Cut X Y Z) {x y : ValuedLattice W d X}
    {L : Mats X X} (h : x.Arrow y L) {D : Mats Y Y} {N : Mats Z Z}
    (hr : ∀ i, c.r i * D i = L i * c.r i)
    (hm : ∀ i, c.m i * D i = N i * c.m i) :
    (ValuedGain.present c x).Arrow (ValuedGain.present c y) N := by
  have t : (x.pull Y c.r c.inj_r).Arrow (y.pull Y c.r c.inj_r) D := by
    apply ValuedLattice.arrow_pull.mpr
    simp_rw [hr]
    exact h.comp (x.pull_arrow ..)
  apply ValuedLattice.push_arrow.mpr
  simp_rw [← hm]
  exact ((y.pull Y c.r c.inj_r).arrow_push Z c.m c.surj_m).comp t

namespace Gate

variable (D : Gate W R)

/-- Forward arrow of a gate. -/
theorem forward (x : ValuedOriginComponent W R) : x.val.Arrow (D.act x).val D.mat :=
  x.val.arrow_push ..

/-- Reverse arrow with the inverse gate. -/
theorem backward (x : ValuedOriginComponent W R) : (D.act x).val.Arrow x.val D.inverse.mat := by
  rw [value, ValuedLattice.push_arrow]
  simpa only [D.left] using! x.val.arrow_one

variable (x y : ValuedOriginComponent W ((belt P m).prod R))

/-- Natural action on both stages of the scan, including its
renormalization to one window. -/
theorem descend (h : x.val.Arrow y.val (D.passive (belt P m)).mat) :
    (scan p x).val.Arrow (scan p y).val (D.passive (rack m)).mat := by
  rw [ValuedScan.scan_val, ValuedScan.scan_val]
  apply ValuedLattice.Arrow.rescale
  apply restrict _ h (D := (D.passive (aisle p m)).mat)
  · intro i
    change blot p m R i * _ = _ * blot p m R i
    rw [blot, passive_mat, passive_mat, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  · intro i
    change Window.read p m R i * _ = _ * Window.read p m R i
    rw [Window.read, passive_mat, passive_mat, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- A passive action commutes with selecting a window. -/
theorem commute :
    scan p ((D.passive (belt P m)).act x) = (D.passive (rack m)).act (scan p x) := by
  apply Component.ext
  symm
  exact ValuedLattice.push_eq_of_inverse (D.passive (rack m)).right
    (D.descend p _ _ ((D.passive (belt P m)).forward x))
    (D.inverse.descend p _ _ ((D.passive (belt P m)).backward x))

/-- With different transfers at different windows the RMS error is
still at most the distance before the common last gate, as needed
after Lemma 22.1 (`lem:compile5`). -/
theorem rms (Q : Fin P → Gate W ((rack m).prod R)) :
    Flags.rms (fun j => dist ((Q j).act (scan j ((D.passive (belt P m)).act x)))
      ((Q j).act (scan j ((D.passive (belt P m)).act y)))) ≤ dist x y := by
  simp only [commute]
  simp only [dist_eq]
  exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, ValuedScan.meanSq_le x y⟩

/-- A whole-register interval still bounds the actual reading after
both gates. The comparison is to the image of the baseline itself. -/
theorem interval {s : ℝ} (h : Strip x y s) (Q : Gate W ((rack m).prod R)) :
    Strip (Q.act (scan p ((D.passive (belt P m)).act x)))
      (Q.act (scan p ((D.passive (belt P m)).act y))) s := by
  rw [strip_iff, calls, calls, ← strip_iff, commute, commute, strip_iff, calls, calls,
    ← strip_iff]
  exact ValuedScan.flag.strip h p

end Gate

end
end SectionConjecture.LogBound.ValuedAction
