import SectionConjecture.LogBound.AbelianPanel.DivisionSectionTransport
import SectionConjecture.LogBound.PathLifts.Cut

/-!
# Checking a transported marking on long generators

Only a single division section and the separate cycle columns are
needed over the common parameter ring. Their two evaluations determine
all point labels after projection to the shorter level.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink

namespace SectionConjecture.LogBound.AbelianPanel.DivisionCover

open EtalePathAction PathCoordinates
open SectionConjecture.LogBound.Marking

variable {H : Hall} {G : AGp (Sp H.E)}
    {Y : G.pt (Sp.pt (algebraMap H.E H.A))} {N n M h : ℕ}
    {S : Type} [CommRing S] (σ : H.A →+* S)
    (D : G.pt ((Sp.pt (algebraMap H.E H.A)).map σ))
    (d : Fin h → G.pt ((Sp.pt (algebraMap H.E H.A)).map σ))

private lemma cut_value {x : S →+* ℂ} {s : H.Mark} (hx : x.comp σ = H.eval s)
    (m : Mark h n (atMark G Y s)) (e : n = M * N) (hm : M ≠ 0) (hn : N ≠ 0)
    (root : m.root.val = D.val.map x)
    (cycles : ∀ i, (m.basis.map (Pi.single i 1)).val = (d i).val.map x) (v : Fin h → ℤ) :
    ((PathLifts.cut m e hm hn).point (reduce N v)).val =
      (M • (D - ∑ i, v i • d i)).val.map x := by
  have ex : ((Sp.pt (algebraMap H.E H.A)).map σ).map x = base H := by
    rw [Scheme.pt.map_map, hx, map_eval]
  have er : G.map x ex D = m.root := AGp.pt.ext root.symm
  have ec (i) : G.map x ex (d i) = m.basis.map (Pi.single i 1) := AGp.pt.ext (cycles i).symm
  have eval : (∑ i, v i • G.map x ex (d i)) = m.basis.map (reduce n v) := by
    rw [← Finset.univ_sum_single (reduce n v), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ec, ← map_zsmul, ← Pi.single_smul']
    simp [reduce, zsmul_eq_mul]
  have eq : G.map x ex (M • (D - ∑ i, v i • d i)) =
      (PathLifts.cut m e hm hn).point (reduce N v) := by
    rw [PathLifts.point, map_nsmul, map_sub, er, map_sum]
    simp only [map_zsmul, eval, Mark.point]
  rw [← eq, AGp.val_map]

variable [ConnectedSpace (PrimeSpectrum S)] (C : DivisionCover Y N)
    {x y : S →+* ℂ} {s t : H.Mark} (hx : x.comp σ = H.eval s) (hy : y.comp σ = H.eval t)
    (γ : Line x y) {q : H.Route (H.loc s) (H.loc t)} (hq : q = Tangent.send σ hx hy γ)

include hq in
/-- The common points may live at any multiple of the retained level.
There is no need to lift every label or choose a basis over S. -/
theorem carried_of_generators
    (m : Mark h n (atMark G Y s)) (k : Mark h n (atMark G Y t))
    (e : n = M * N) (hm : M ≠ 0) (hn : N ≠ 0)
    (divide : n • D = G.map σ rfl Y) (torsion : ∀ i, n • d i = 0)
    (mx : m.root.val = D.val.map x) (ky : k.root.val = D.val.map y)
    (bx : ∀ i, (m.basis.map (Pi.single i 1)).val = (d i).val.map x)
    (by' : ∀ i, (k.basis.map (Pi.single i 1)).val = (d i).val.map y) :
    ∀ (a : Sol (H.eval s) C.B) z,
      (PathLifts.cut m e hm hn).point z = C.specialize (map_eval s) a →
      (PathLifts.cut k e hm hn).point z =
        C.specialize (map_eval t) (sol (x := H.eval s) (y := H.eval t) q a) := by
  refine C.carried_of_points σ hx hy γ hq _ _ ?_
  intro z
  let v := reps z
  refine ⟨M • (D - ∑ i, v i • d i), ?_, ?_, ?_⟩
  · rw [← mul_smul, mul_comm N M, ← e, smul_sub, divide, Finset.smul_sum]
    have kill (i) : n • (v i • d i) = 0 := by rw [smul_comm, torsion, smul_zero]
    simp only [kill, Finset.sum_const_zero, sub_zero]
  · simpa only [reduce_reps] using cut_value σ D d hx m e hm hn mx bx (reps z)
  · simpa only [reduce_reps] using cut_value σ D d hy k e hm hn ky by' (reps z)

end SectionConjecture.LogBound.AbelianPanel.DivisionCover
