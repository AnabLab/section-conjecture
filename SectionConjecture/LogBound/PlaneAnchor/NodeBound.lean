import SectionConjecture.LogBound.PlaneAnchor.AttachmentCount
import SectionConjecture.LogBound.PlaneAnchor.CurveEquation
import SectionConjecture.LogBound.PlaneAnchor.NodeCount
import SectionConjecture.LogBound.PlaneAnchor.SelfNodes

/-!
# The number of nodes of the joined plane curve

The joined plane curve of degree `d` is the union of the joining line and a curve of degree
`d - 1`. The line meets the curve in `d - 1` points: the attachments, `Q` and `P`. The self-nodes
are singular points of the curve, which is irreducible and monic in the ordinate, so there are at
most `(d - 2)(d - 3)/2` of them. Hence there are at most `(d - 1)(d - 2)/2` labels other than `P`,
half the number of adjoint columns. This is the count used in `pencil_lattice` (#5396).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial PlaneTest
open scoped Polynomial.Bivariate

/-- The affine equation at abscissa `x` and ordinate `y` is the form at `[y, 1, x]`. -/
private theorem eval_shear_dehom (G : MvPolynomial (Fin 3) ℂ) (x y : ℂ) :
    ((shear (0 : ℂ) (dehom G)).map (evalRingHom x)).eval y =
      MvPolynomial.eval ![y, 1, x] G := by
  rw [eval_shear, zero_mul, sub_zero]
  exact PlaneEquation.eval_affine G ![x, y]

/-- The derivative of the affine equation in the ordinate is the first partial of the form. -/
private theorem eval_derivative_shear (G : MvPolynomial (Fin 3) ℂ) (x y : ℂ) :
    ((shear (0 : ℂ) (dehom G)).derivative.map (evalRingHom x)).eval y =
      MvPolynomial.eval ![y, 1, x] (MvPolynomial.pderiv 0 G) := by
  have h : polar (0 : ℂ) (dehom G) = dehom (MvPolynomial.pderiv 0 G) := by
    unfold polar
    rw [map_zero, zero_mul, sub_zero, PlaneEquation.pderiv_y_dehom]
  rw [derivative_shear, h, eval_shear_dehom]

/-- The derivative of the affine equation in the abscissa is the last partial of the form. -/
private theorem derivative_eval_shear (G : MvPolynomial (Fin 3) ℂ) (x y : ℂ) :
    ((shear (0 : ℂ) (dehom G)).eval (C y)).derivative.eval x =
      MvPolynomial.eval ![y, 1, x] (MvPolynomial.pderiv 2 G) := by
  rw [horizontal_shear, PlaneEquation.pderiv_x_dehom]
  exact (map_evalRingHom_eval x y _).symm.trans (eval_shear_dehom _ x y)

end SectionConjecture.LogBound.PlaneAnchor.Comb

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

private theorem singular_factor {G : MvPolynomial (Fin 3) ℂ} {v : Fin 3 → ℂ} (hv : v 0 ≠ 0)
    (h : ordinaryAt (X 0 * G) v) :
    eval v G = 0 ∧ eval v (pderiv 0 G) = 0 ∧ eval v (pderiv 2 G) = 0 := by
  have h₀ : eval v (X 0 * G) = 0 := h.1
  have h₁ : eval v (pderiv 0 (X 0 * G)) = 0 := h.2.1
  have h₂ : eval v (pderiv 2 (X 0 * G)) = 0 := h.2.2.1
  rw [map_mul, eval_X] at h₀
  have z : eval v G = 0 := (mul_eq_zero.mp h₀).resolve_left hv
  rw [pderiv_mul, pderiv_X_self, one_mul, map_add, z, zero_add, map_mul, eval_X] at h₁
  rw [pderiv_mul, pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide), zero_mul, zero_add,
    map_mul, eval_X] at h₂
  exact ⟨z, (mul_eq_zero.mp h₁).resolve_left hv, (mul_eq_zero.mp h₂).resolve_left hv⟩

variable {d : ℕ} {N I : Type} [Fintype I] {a : Terms d → ℂ} {v : N → Fin 3 → ℂ}

/-- Nodes off the line `y = 0` are singular points of the other factor. If its affine equation
is irreducible, then `node_count` bounds their number. -/
private theorem card_self_nodes {n : ℕ} (h : NodalForm a v) {c : Terms n → ℂ}
    (hc : form a = X 0 * form c)
    (irr : Irreducible (Comb.shear (0 : ℂ) (PlaneTest.dehom (form c)))) (hn : 2 ≤ n)
    (l : I → N) (off : ∀ i, v (l i) 0 ≠ 0) (inj : Function.Injective fun i => v (l i) 2) :
    2 * Fintype.card I ≤ (n - 1) * (n - 2) := by
  have vec (e : N) : v e = ![v e 0, 1, v e 2] := by
    funext j
    fin_cases j
    · rfl
    · exact h.affine e
    · rfl
  have sing (i : I) : eval ![v (l i) 0, 1, v (l i) 2] (form c) = 0 ∧
      eval ![v (l i) 0, 1, v (l i) 2] (pderiv 0 (form c)) = 0 ∧
      eval ![v (l i) 0, 1, v (l i) 2] (pderiv 2 (form c)) = 0 := by
    have o := h.node (l i)
    rw [hc] at o
    have s := singular_factor (v := v (l i)) (off i) o
    rwa [vec (l i)] at s
  obtain ⟨mon, deg⟩ := monic_shear_dehom (h.monic_component hc)
  exact Comb.node_count hn _ mon deg (fun k _ => natDegree_coeff_shear_dehom c k) irr
    (fun i => v (l i) 2) (fun i => v (l i) 0) inj
    (fun i => (Comb.eval_shear_dehom (form c) (v (l i) 2) (v (l i) 0)).trans (sing i).1)
    (fun i => (Comb.eval_derivative_shear (form c) (v (l i) 2) (v (l i) 0)).trans (sing i).2.1)
    (fun i => (Comb.derivative_eval_shear (form c) (v (l i) 2) (v (l i) 0)).trans (sing i).2.2)

private theorem count_arith {d o a : ℕ} (ha : a + 2 = d - 1)
    (ho : 2 * o ≤ (d - 1 - 1) * (d - 1 - 2)) : 2 * (o + a + 1) ≤ (d - 1) * (d - 2) := by
  obtain rfl : d = a + 3 := by omega
  change 2 * o ≤ (a + 1) * a at ho
  change 2 * (o + a + 1) ≤ (a + 2) * (a + 1)
  linarith

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

section Labels

variable {R : Type} [CommRing R] {x : R →+* ℂ} (S : PlaneSpread R x)

/-- The node with a given label on the complex fibre. -/
private def nodePt (e : ((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit) : S.Z.pt (Sp.pt x) :=
  planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP e (SFT.basePt (Sp.pt x))

/-- The labels of the nodes on the joining line: the attachments, `Q` and `P`. -/
private def lineLabel : (S.a ⊕ Unit) ⊕ Unit → ((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit :=
  Sum.map (Sum.map Sum.inr id) id

private theorem lineLabel_injective : Function.Injective (lineLabel S) :=
  (Sum.inr_injective.sumMap Function.injective_id).sumMap Function.injective_id

/-- The nodes at the attachments, `Q` and `P` are images of points of the joining line. -/
private theorem joined (i : (S.a ⊕ Unit) ⊕ Unit) :
    ∃ w : S.L.pt (Sp.pt x), nodePt S (lineLabel S i) = S.ℓ.an (Sp.pt x) w := by
  rcases i with (e | _) | _
  · exact ⟨(S.k e).an (Sp.pt x) (SFT.basePt (Sp.pt x)),
      DFunLike.congr_fun (SFT.an_comm (Sp.pt x) (S.hb e)) (SFT.basePt (Sp.pt x))⟩
  · exact ⟨S.jQ.an (Sp.pt x) (SFT.basePt (Sp.pt x)),
      DFunLike.congr_fun (SFT.an_comm (Sp.pt x) S.hQ) (SFT.basePt (Sp.pt x))⟩
  · exact ⟨S.jP.an (Sp.pt x) (SFT.basePt (Sp.pt x)),
      DFunLike.congr_fun (SFT.an_comm (Sp.pt x) S.hP) (SFT.basePt (Sp.pt x))⟩

end Labels

/-- A coordinate vector of a point of the joining line has ordinate zero. -/
private theorem rep_line {w : JoiningSection.Nodes.Line} {v : Fin 3 → ℂ}
    (h : PSpace.Rep (PSpace.relPt (JoiningSection.Nodes.line w)) v) : v 0 = 0 :=
  ((PSpace.relEmb_pt_range (Fin.succEmb 2) h).mp ⟨w, rfl⟩) 0
    (by simp [Fin.coe_succEmb, Fin.range_succ])

variable {H : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom} {d : ℕ}

/-- Distinct labels have distinct complex vectors. -/
private theorem coord_injective (W : S.Source d) :
    Function.Injective fun e => (H.loc s₀).toRingHom ∘ W.ν e := by
  intro e e' h
  have r := W.node_rep e (SFT.basePt _)
  rw [show (H.loc s₀).toRingHom ∘ W.ν e = (H.loc s₀).toRingHom ∘ W.ν e' from h] at r
  exact S.node₀ e e' (SFT.basePt _) (W.plane_injective _ (r.unique (W.node_rep e' (SFT.basePt _))))

private theorem line_ordinate (W : S.Source d) (i : (S.a ⊕ Unit) ⊕ Unit) :
    (H.loc s₀).toRingHom (W.ν (lineLabel S i) 0) = 0 := by
  obtain ⟨η, hη⟩ := W.onLine
  obtain ⟨w, hw⟩ := joined S i
  have h : PSpace.Rep ((model W.a).incl ((W.m.hom.an _) (nodePt S (lineLabel S i)))) _ :=
    W.node_rep (lineLabel S i) (SFT.basePt _)
  rw [hw, hη] at h
  exact rep_line h

/-- The joining line meets the curve component in `d - 1` points. These are the attachments
together with `Q` and `P`. -/
theorem attachments (W : S.Source d) : Fintype.card S.a + 2 = d - 1 := by
  classical
  let l : (S.a ⊕ Unit) ⊕ Unit → {e // (H.loc s₀).toRingHom (W.ν e 0) = 0} :=
    fun i => ⟨lineLabel S i, line_ordinate W i⟩
  have bij : Function.Bijective l := by
    refine ⟨fun i j h => lineLabel_injective S (congrArg Subtype.val h), ?_⟩
    rintro ⟨((e | e) | u) | u, he⟩
    · exact absurd he (W.self_ordinate e)
    · exact ⟨.inl (.inl e), rfl⟩
    · exact ⟨.inl (.inr u), rfl⟩
    · exact ⟨.inr u, rfl⟩
  have total : Fintype.card {e // (H.loc s₀).toRingHom (W.ν e 0) = 0} = d - 1 :=
    NodalForm.card_line (v := fun e => (H.loc s₀).toRingHom ∘ W.ν e) W.node
      (coord_injective W) fun t ht => by rw [Function.comp_apply, W.line t ht, map_zero]
  rw [← Fintype.card_of_bijective bij] at total
  simp only [Fintype.card_sum, Fintype.card_unit] at total
  omega

/-- Two rows at every node label other than `P` fit into the `(d - 1)(d - 2)` adjoint columns.
The curve component has degree `d - 1`, so it has at most `(d - 2)(d - 3)/2` self-nodes. -/
theorem node_bound (W : S.Source d) :
    2 * Fintype.card ((S.o ⊕ S.a) ⊕ Unit) ≤ (d - 1) * (d - 2) := by
  obtain ⟨c, hc⟩ := W.exists_component
  have hd := W.hd
  have own := card_self_nodes W.node hc (W.curve_irreducible hc) (by omega)
    (fun e : S.o => .inl (.inl (.inl e))) W.self_ordinate W.self_abscissa
  simp only [Fintype.card_sum, Fintype.card_unit]
  exact count_arith W.attachments own

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
