import SectionConjecture.LogBound.ValuedGain.Common
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.OriginComponent

/-!
# The signed volume identity in the origin component at p

Equation (22.1) `eq:sign5` at the receiving place. The arithmetic
bulk is measured on the full pair, whereas the point of the origin
component is measured on one window. An exact dimension ratio
allows rescaling even when neither full volume is known to have
a real limit.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedGain

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open Gain (Cut)
open scoped Classical

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι}
  {X Y Z A B X' Y' A' : Frame ι}

variable {z : Bulk ι} {t : ℝ}

/-- A fixed dimension ratio gives a change of scale for [S]. -/
theorem fits (h : ∀ᶠ i in W.U, d i / z i = t) : W.Fits d z :=
  ⟨t, tendsto_const_nhds.congr' (h.mono fun _ hi => hi.symm)⟩

variable [ValuedLatticeLaws]

/-- The fixed dimension ratio changes lattice volume by exactly that factor. -/
theorem vol_scale (h : ∀ᶠ i in W.U, d i / z i = t) (x : ValuedLattice W d X) :
    vol (x.rescale (fits h)) = algebraMap ℝ (RealGerm W.U) t * vol x := by
  rw [ValuedLattice.rescale, ValuedPresentation.vol_lat]
  change (x.rep.rescale (fits h)).vol = _ * x.rep.vol
  rw [ValuedPresentation.vol, ValuedPresentation.vol, ← trim_const_mul]
  apply trim_congr
  filter_upwards [h] with i hi
  rw [ValuedPresentation.rescale_pp, ← hi, mul_comm, div_mul_div_cancel₀ (d.pos i).ne']

/-- A directed measurement scales before taking any real limit. -/
theorem call_scale (h : ∀ᶠ i in W.U, d i / z i = t) (x y : ValuedLattice W d X)
    (q : ℝ) :
    call (x.rescale (fits h)) (y.rescale (fits h)) q =
      algebraMap ℝ (RealGerm W.U) t * call x y q := by
  rw [call, ← ValuedLattice.rescale_shift, gap, ← ValuedLattice.rescale_sup, vol_scale h,
    vol_scale h, ← mul_sub]
  rfl

variable (c : Cut X Y A) (e : Cut X' Y' A')
variable {x b : ValuedLattice W d X} {y a : ValuedLattice W d X'} {p : ℝ}

/-- Equation (22.1) with the full pair measured at scale `d` and the present
subquotients measured at scale `z`. The factor is forced by their dimensions. -/
theorem signed (h : x ≤ b) (k : y ≤ a) (Q : Mats A A') (hQ : ∀ i, Surj (Q i))
    (q : ℝ) (dim : ∀ᶠ i in W.U, d i / z i = 2 * p) :
    call ((present c x).rescale (fits dim)) (((present e y).push A Q hQ).rescale (fits dim)) q =
      algebraMap ℝ (RealGerm W.U) (2 * p) *
        (vol (pair c e x b (shift y (-q)) (shift a (-q)) (c.block e Q)) -
          vol (pair c e x b (shift y (-q)) (shift a (-q)) 0)) := by
  rw [call_scale dim, call_pair c e h k Q hQ]

/-- For points in the origin component of the present register, (22.1)
reads their real increment from the two filled volumes in the ordered germ. -/
theorem signed_components {R : Reg ι} (j : Cut X Y R.toFrame)
    (h : x ≤ b) (k : y ≤ a) (Q : Mats R.toFrame A') (hQ : ∀ i, Surj (Q i)) (q : ℝ)
    (dim : ∀ᶠ i in W.U, d i / R.bulk i = 2 * p)
    (v w : ValuedOriginComponent W R) (hv : v.val = (present j x).rescale (fits dim))
    (hw : w.val = ((present e y).push _ Q hQ).rescale (fits dim)) :
    algebraMap ℝ (RealGerm W.U) (vol (v ⊔ shift w (-q)) - vol v) =
      algebraMap ℝ (RealGerm W.U) (2 * p) *
        (vol (pair j e x b (shift y (-q)) (shift a (-q)) (j.block e Q)) -
          vol (pair j e x b (shift y (-q)) (shift a (-q)) 0)) := by
  rw [sup_comm, ← gap, ← call_eq_gap, ← liftH_ht W.U, Component.liftH_call, hv, hw]
  exact signed j e h k Q hQ q dim

end
end SectionConjecture.LogBound.ValuedGain
