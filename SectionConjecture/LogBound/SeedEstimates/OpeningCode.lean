import SectionConjecture.LogBound.SeedEstimates.TableTransfer
import SectionConjecture.LogBound.SeedEstimates.TranslatedOpening

/-!
# Identify the initial comparison at the original cusp

Trmark 194–212, 299–318 and basischange 109–116. Read the fixed
opening on the original ray, keeping its prefix. A comparison of
the leaf in those same coordinates determines the finite matrix.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open Matrix OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems EtalePathAction
open HodgeBounds PuiseuxBounds MarkedCharts TraceCharts Groups
open Transport.PeriodCalibration DiagramBounds HodgeState
open scoped Grid Alphabet

local instance openingCodeDigit : Digit := ⟨2, Nat.prime_two⟩

variable {A W : Type} [CommRing A] [CommRing W] {E : Edge A W}
    {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {D : PuncturedLineData A} {F : Torsor D.B (GL I (ZMod (2 ^ n)))}
    {S : Bottom} {M : MarkedChart S}
    {a : TableLevel M D F} {r : Room S.c M.F M.e}

section
variable [Current] [ConnectedSpace (PrimeSpectrum r.D)] [ConnectedSpace (PrimeSpectrum D.B)]
    {j : r.D →+* E.A} {m : D.B →+* W} {δ : r.E →+* qbar}
    {u : W →+* ℂ} {x : A →+* ℂ} {a₀ : Ray E.A} {h : E.Runs a₀ x u}
    {σ₀ : qbar →+* ℂ} {x' : D.B →+* ℂ} {eu : u.comp m = x'}
    {w : Sol x' F.A} {P B : GL I ℤ_[2]}

/-- Evaluate the universal comparison on the identity return, with
the constant segment on the original closed fibre. -/
theorem CarriesOpening.initial (c : CarriesOpening a r j m δ h σ₀ eu w P B)
    (at₀ : (x.comp E.base).comp j = (σ₀.comp δ).comp (algebraMap r.D r.E))
    (face : ((x.comp E.base).comp j).comp (algebraMap (Polynomial S.A) r.D) =
      Polynomial.eval₂RingHom (x.comp a.base.toRingHom) 0) :
    let l := (_root_.Path.refl ((x.comp E.base).comp j)).cast at₀.symm rfl
    let t := sol (sail (l.trans (h.path.map (compC j).continuous)))
      (issuedFace (A := r.D) σ₀ δ)
    ∃ ht, (F.push (ArithmeticSystem.toDigitRing n (B * P⁻¹)) w.toRingHom).comp
      a.read.toRingHom = RoomMarks.mark r t.toRingHom ht := by
  intro l t
  have init := c (RingHom.id ℂ) σ₀ rfl (y := x) (z := x) rfl
    (_root_.Path.refl x) l (fun _ => face) h eu
  dsimp only at init
  rw [via_id, sail_refl, Site.FPath.refl_trans, E.up_refl, send_refl, sol_refl] at init
  exact init

end

/-- The prefix is on the right. Reading the same continued sheet in the
same frame determines the reduced opening, even at level zero. -/
theorem opening_code {x' : D.B →+* ℂ} (w : Sol x' F.A) {P B : GL I ℤ_[2]}
    {s : r.E →+* ℂ} {hs : s r.peg ≠ 0}
    (actual : (F.push (ArithmeticSystem.toDigitRing n (B * P⁻¹)) w.toRingHom).comp
      a.read.toRingHom = RoomMarks.mark r s hs)
    (g : GL I (ZMod (2 ^ n)))
    (leaf : (F.push g w.toRingHom).comp a.read.toRingHom = RoomMarks.mark r s hs)
    {K : Region} (size : K.len ≤ n) :
    reduceP K B = LevelTorsors.reduce size g * reduceP K P := by
  have eq : ArithmeticSystem.toDigitRing n (B * P⁻¹) = g := by
    apply (F.bijective_pushSol w).injective
    apply Sol.ext
    intro b
    obtain ⟨d, rfl⟩ := a.read.surjective b
    exact RingHom.congr_fun (actual.trans leaf.symm) d
  have low : LevelTorsors.reduce size g = reduceP K (B * P⁻¹) := by
    rw [← eq]
    exact ArithmeticSystem.toSpool_low size _
  rw [low, map_mul, map_inv, inv_mul_cancel_right]

/-- Read the change of the zero vertex on the left. The factor on
the right is the leaf comparison in its prescribed domain coordinates. -/
theorem opening_product {K : Region} {G : GL I ℤ_[2]} {issued raw : GL I (Word K)}
    (change : ∀ F' Q, reduceP K (Q * (G * F')⁻¹) * issued = reduceP K (Q * F'⁻¹) * raw)
    (B : GL I ℤ_[2]) :
    reduceP K G = issued * raw⁻¹ ∧
    reduceP K (G * B) = issued * raw⁻¹ * reduceP K B := by
  have eq : (reduceP K G)⁻¹ * issued = raw := by simpa using change 1 1
  have left := (eq_mul_inv_iff_mul_eq.mpr (inv_mul_eq_iff_eq_mul.mp eq).symm)
  exact ⟨left, by rw [map_mul, left]⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
