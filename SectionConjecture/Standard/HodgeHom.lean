module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.PureInput
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.MixedTate.AV.AV
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation

/-!
# Rational Hodge endomorphisms

The quarter turn of the Hodge action determines the complex structure on
the period lattice. Use the algebraization of homomorphisms on the lattice.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MixedTate.Andre

namespace SectionConjecture.Standard

noncomputable section

/-- A rational matrix commuting with the degree-one Hodge operators of an abelian variety
is induced, after multiplying by a positive integer, by an algebraic endomorphism.
The transpose expresses its action on homology in the mark dual to the Betti frame.
This is the Hodge step for the commutant in (11.4) (`eq:matrix`). -/
theorem exists_hom_nsmul_of_commutes_hsys {G : AGp (Sp qbar)} (hG : G.AbVar)
    {n : Type} [Fintype n] [DecidableEq n] [AGp.ExpTheory]
    [PreconnectedSpace (G.pt Theta.qc)] (m : G.Mark Theta.qc n)
    (r : (Cell.single G.alg).Frames (algebraMap qbar ℂ) 1 n) (hr : r.b = m.betti)
    (P : Matrix n n ℚ)
    (hP : ∀ t, P.map (algebraMap ℚ ℂ) * (r.hsys.T t).val =
      (r.hsys.T t).val * P.map (algebraMap ℚ ℂ)) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : G.End, m.Rep m (f.d Theta.qc) (N • P.transpose) := by
  let : AGp.HomTheory := AGp.HomTheory.assembled
  let t := rotParam (Real.pi / 2)
  have hrot := (Rotates.assembled (A := G) hG m r hr).2 (Real.pi / 2)
  rw [rot_quarter] at hrot
  have hc : Commute (P.map (algebraMap ℚ ℂ)) (r.hsys.T t).val := hP t
  have hdu : (P.map (algebraMap ℚ ℂ)).transpose * (r.hsys.dual.T t).val =
      (r.hsys.dual.T t).val * (P.map (algebraMap ℚ ℂ)).transpose := by
    simpa only [RSys.dual_T, glDual_val, transpose_mul] using
      congrArg Matrix.transpose hc.units_inv_right.eq.symm
  apply m.exists_hom_nsmul m hG hG P.transpose
  have hmap : ((P.transpose.map (Rat.cast : ℚ → ℝ)).map Complex.ofRealHom) =
      (P.map (algebraMap ℚ ℂ)).transpose := by
    ext i j
    simp
  apply Matrix.map_injective Complex.ofRealHom.injective
  change ((P.transpose.map (Rat.cast : ℚ → ℝ)) * m.J).map Complex.ofRealHom =
    (m.J * (P.transpose.map (Rat.cast : ℚ → ℝ))).map Complex.ofRealHom
  rw [Matrix.map_mul, Matrix.map_mul, hmap]
  change _ * Exponential.Siegel.cx m.J = Exponential.Siegel.cx m.J * _
  rw [← hrot]
  exact hdu

/-- Realize a rational matrix in the Mumford–Tate commutant by an algebraic endomorphism
up to a positive integral multiple, when the Hodge and weight filtrations are those
of the given Betti frame. -/
theorem exists_hom_nsmul_of_commutes_mt {G : AGp (Sp qbar)} (hG : G.AbVar)
    {n : Type} [Fintype n] [DecidableEq n] [AGp.ExpTheory] [MumfordTate.FrameMixed]
    [PreconnectedSpace (G.pt Theta.qc)] (m : G.Mark Theta.qc n)
    (r : (Cell.single G.alg).Frames (algebraMap qbar ℂ) 1 n) (hr : r.b = m.betti)
    (M : MHS n)
    (hW : ∀ w v, v ∈ M.W w ↔ v ∈ (r.arch ⊤).W id w)
    (hF : ∀ q v, v ∈ M.F q ↔ v ∈ (r.arch ⊤).F id q)
    (P : Matrix n n ℚ)
    (hP : ∀ g ∈ M.mt, g.val * P.map (algebraMap ℚ ℂ) =
      P.map (algebraMap ℚ ℂ) * g.val) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : G.End, m.Rep m (f.d Theta.qc) (N • P.transpose) := by
  have he : M = r.mhs := by
    apply MHS.ext
    · funext w
      exact Submodule.ext fun v ↦ by simpa only [r.arch_W, r.mhs_W] using hW w v
    · funext q
      exact Submodule.ext fun v ↦ by simpa only [r.arch_F, r.mhs_F] using hF q v
  rw [he] at hP
  exact exists_hom_nsmul_of_commutes_hsys hG m r hr P fun t ↦
    (hP (r.mhs.action t) (r.mhs.action_mem_mt t)).symm

end

end SectionConjecture.Standard

end
