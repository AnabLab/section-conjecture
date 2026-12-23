import SectionConjecture.LogBound.ScanReading.Compiled
import OAI.NumberTheory.Transcendence.Schanuel.Window.Frame

/-!
# Clipped instructions and their scan errors

Lemma 22.1 (`lem:compile5`), equations (21.4) and (22.1).
The final clips in a pair of terms produce the two order conditions.
The distance on each full operand bounds the RMS error of its
scanned output after both gates, including a transfer which may
vary between windows.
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

variable {ι α : Type} {P : ℕ} [NeZero P] {u v : Term α} (p : Fin P)
  {m : ι → ℕ} [∀ i, NeZero (m i)]

variable {W : Env ι} {X : ThermalReg W.thermalScale} [Presentation.Sound]

variable {R : ThermalReg W.thermalScale}

/-- The designated identity letter reads the common product of wires. -/
theorem identity (g : Cell W R) : (idG : R ⇝ R).enter g = g :=
  Cell.ext (MatrixIso.act_id g.val)

/-- A terminal clip bounds the instruction by its own baseline. -/
theorem clipped {o : α} {s : ℝ} (h : u.Sealed o s)
    {V : α → R ⇝ R} (ho : V o = idG) (g : Cell W R) :
    u.read (fun a => (V a).enter g) ≤ shift g s := by
  have e := (h.strip (fun a => (V a).enter g)).1
  rwa [ho, identity] at e

/-- A joint clipped pair gives the full compilation data, using
the final clip of each term for the corresponding independent fill. -/
def ofSealed {o : α} {r : Bool → ℝ} (hu : u.Sealed o (r false)) (hv : v.Sealed o (r true))
    (B : ∀ i, Scored.Bank (R i)) (hm : W.Mild (fun i => Output.radius (B i) / W.eps i))
    {V : α → R ⇝ R} (ho : V o = idG) (g : Cell W R)
    (hg : g.plate (paired W _) = (program u v B hm V r).wires.lat) :
    Compiled W R u v where
  bank := B
  mild := hm
  V := V
  r := r
  g := g
  hg := hg
  left := clipped hu ho g
  right := clipped hv ho g

variable [HasCellAction]

/-- The concrete action and [S] gate system coincide. -/
theorem enter_eq (q : R ⇝ R) (x : Cell W R) :
    q.enter x = run q x := Cell.ext (Cell.run_val q x).symm

/-- A passive last gate passes to the present as the same gate. -/
theorem commute (z : Cell W (beltP P m ◇ X)) (T : X ⇝ X) :
    scan p (((MatrixIso.ident (beltP P m)).par T).enter z) =
      ((MatrixIso.ident (rackP m)).par T).enter (scan p z) := by
  rw [enter_eq, enter_eq]
  exact scan_run p z T

/-- The error estimate permits different transfers for each window,
provided the reference and its approximation use the same one. -/
theorem rms (x y : Cell W (beltP P m ◇ X)) (T : X ⇝ X)
    (Q : Fin P → (rackP m ◇ X) ⇝ (rackP m ◇ X)) :
    Flags.rms (fun i => dist ((Q i).enter (scan i (((MatrixIso.ident (beltP P m)).par T).enter x)))
      ((Q i).enter (scan i (((MatrixIso.ident (beltP P m)).par T).enter y)))) ≤ dist x y := by
  simp only [commute]
  simp only [enter_eq, dist_run]
  exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, Frequency.meanSq_le x y⟩

end
end SectionConjecture.LogBound.ScanReading
