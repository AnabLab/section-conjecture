import SectionConjecture.LogBound.ScanReading.Complex

/-!
# Read gated copies of one wire product

Lemmas 22.1 (`lem:compile5`) and 22.2 (`lem:pivot`).
The initial data consist of the bank, its actual generator cell,
the leaf gates and two scalar bounds on the nested terms.
No presentation of the result of either term has to be supplied.
-/

open Matrix

namespace SectionConjecture.LogBound.ScanReading

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice Filter
open Output (pair)
open WindowPrice (Gates gate gate_surj)
open scoped Kronecker Classical

variable {ι α : Type} {W : Env ι} {R : ThermalReg W.thermalScale}
  {u v : Term α}

/-- Applying a matrix with no hidden equations gives the presentation
of the pushed generator, on the very same ports. -/
theorem generation {X Y : Type} [Fintype X] (g : Gen X)
    (M : Matrix Y X ℂ) (h : Surj M) :
    g.pp.push M h = (g.push M h).pp := by
  unfold Gen.pp PP.push Gen.push Gen.rows
  congr 2
  ext (e | y) j
  · exact e.elim
  · simp only [mul_apply, Fintype.sum_sum_type, Fintype.sum_empty,
      zero_add, fromBlocks_apply₂₂]
    rfl

/-- A gate of the [S] system gives an actual unit at every index. -/
def unit (V : R ⇝ R) (i : ι) : (Matrix (R i) (R i) ℂ)ˣ :=
  ⟨V.mat i, V.back i, V.forward i, V.backward i⟩

/-- One bank and one list of gates for both operands, with projections
to be inserted by `atWindow` after choosing a frequency. -/
def program (u v : Term α) (B : ∀ i, Scored.Bank (R i))
    (hm : W.Mild (fun i => Output.radius (B i) / W.eps i))
    (V : α → R ⇝ R) (r : Bool → ℝ) : Output.Family W R.toReg u v where
  bank := B
  T i := { V := fun a => unit (V a) i, P := 0, floor := r }
  mild := hm

variable (B : ∀ i, Scored.Bank (R i))
  (hm : W.Mild (fun i => Output.radius (B i) / W.eps i))
  (V : α → R ⇝ R) (r : Bool → ℝ)

/-- The action on the generator agrees with the leaf matrix in the stack. -/
theorem atom (u v : Term α) (a : α) :
    (program u v B hm V r).series.atom a =
      (program u v B hm V r).wires.push R.toFrame (V a).mat (V a).surj := by
  apply Rep.ext
  intro i
  exact (generation (B i).W.gen ((V a).mat i) ((V a).surj i)).symm

/-- The shift on the independent wire generator is the prescribed score. -/
theorem floor (u v : Term α) (b : Bool) :
    (program u v B hm V r).base b = (program u v B hm V r).wires.shift (r b) := rfl

variable [Presentation.Sound] {B hm V r}
  {g : Cell W R}

/-- A full-register gate acts before or after passing to pair units. -/
theorem image (T : R ⇝ R) (a : Cell W R) :
    (T.enter a).plate (paired W _) =
      (a.plate (paired W _)).push R.toFrame T.mat T.surj := by
  rw [Cell.plate, MatrixIso.enter_val, MatrixIso.act, Lat.rescale_self, Lat.rescale_push]
  rfl

/-- Recover all subterms from one generator, with shifts at their
actual leaves and both lattice operations. -/
theorem evaluate
    (hg : g.plate (paired W _) = (program u v B hm V r).wires.lat) (z : Term α) :
    (z.read (fun a => (V a).enter g)).plate (paired W _) =
      ((program u v B hm V r).series.nested z).lat := by
  rw [Pivot.Series.eval]
  refine Term.map_interp (fun x : Cell W R => x.plate (paired W _))
    (fun _ _ => Cell.plate_inf ..) (fun _ _ => Cell.plate_sup ..)
    (fun _ _ => Cell.plate_shift ..) z ?_
  intro a _
  rw [image, hg, atom, Rep.push_lat]

/-- An upper bound in Lemma 22.1 supplies the order hypothesis of
the unprojected image calculation. This uses no bound on the last gate. -/
theorem bounded
    (hg : g.plate (paired W _) = (program u v B hm V r).wires.lat)
    {b : Bool} {z : Term α}
    (hz : z.read (fun a => (V a).enter g) ≤ shift g (r b)) :
    ((program u v B hm V r).series.nested z).lat ≤
      ((program u v B hm V r).base b).lat := by
  have h := Cell.plate_mono hz (paired W _)
  rw [evaluate hg, Cell.plate_shift, hg] at h
  rw [floor, Rep.shift_lat]
  exact h

end
end SectionConjecture.LogBound.ScanReading
