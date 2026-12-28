import SectionConjecture.LogBound.TorusExpansion.InvariantOrigin
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift

/-!
# The second half of the tape is vertical

The horizontal dual-number coordinates alone determine the projection.
An ordering of the tape can be fixed before descending the basis to a
number field. Cartesian descent preserves the vanishing of the last
half under the differential of the projection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV AV Vertical InverseChart FormalExtension
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

variable {k σ : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r h : ℕ}
    {W : Vertical.Universal G n} {s : W.family.Normalized O} {u : σ → O.R}
    {b : Parameters O.origin u} {e : b.J ⊕ Fin n ≃ Fin r}
    {D : Module.Basis (Fin r) k W.E.total.ratLie}

private theorem project_val {A B : AGp (Sp k)} (f : A ⟶ B)
    {x y : (Sp k).pt (DualNumber k)} {P : A.pt x} {Q : A.pt y}
    (he : x = y) (hp : P.val = Q.val) :
    (f.pt x P).val = (f.pt y Q).val := by
  subst y
  rw [show P = Q from AGp.pt.ext hp]

set_option maxHeartbeats 400000 in
theorem CompatibleFrame.vertical (hD : CompatibleFrame s e D) (i : Fin n) :
    W.E.p.d (Sp.pt (.id k)) (D (e (.inr i))) = 0 := by
  obtain ⟨x, hx, px⟩ := hD (D (e (.inr i)))
  obtain ⟨y, hy, py⟩ := hD 0
  have eq : x = y := by
    apply AlgHom.ext
    intro a
    rw [hx, hy]
    simp [Module.Basis.equivFun_self, Pi.single_apply]
  subst y
  have proj (v w : Fin n → DualNumber k) :
      W.E.p.pt (base k (DualNumber k)) (split s x v) =
        W.E.p.pt (base k (DualNumber k)) (split s x w) := by
    apply (points G (DualNumber k)).symm.injective
    change W.family.π _ (split s x v) = W.family.π _ (split s x w)
    simp only [split, map_add, W.family.project_vector]
  rw [← (W.E.p.d (Sp.pt (.id k))).map_zero]
  apply AGp.dualPt_injective
  rw [AGp.dualPt_d, AGp.dualPt_d]
  apply AGp.pt.ext
  exact (project_val W.E.p TapeLieFrame.thick_rat px).trans
    ((congrArg AGp.pt.val (proj _ _)).trans (project_val W.E.p TapeLieFrame.thick_rat py).symm)

set_option maxHeartbeats 400000 in
/-- Pick a horizontal-first order independently of the particular
descent of the Lie basis. -/
theorem exists_half_order (W : Vertical.Universal G n) (e : b.J ⊕ Fin n ≃ Fin r)
    (ρ : k →+* ℂ) (dim : h = n + (model G).dim)
    (D : Module.Basis (Fin r) k W.E.total.ratLie) :
    ∃ E : Fin r ≃ Fin h, ∀ i : b.J, (E (e (.inl i))).val < h / 2 := by
  classical
  have rank : W.E.total.dim = r := (Module.finrank_eq_card_basis D).trans (Fintype.card_fin r)
  have total := W.E.seq.dim
  rw [W.coords.dim, Fintype.card_fin] at total
  have dbl := W.double (Sp.pt ρ)
  have card : Fintype.card b.J + n = r := by simpa using Fintype.card_congr e
  have size : Fintype.card b.J = h / 2 := by omega
  have sum : Fintype.card b.J + n = h := by omega
  let f := Equiv.sumCongr (Fintype.equivFin b.J) (Equiv.refl (Fin n))
  refine ⟨e.symm.trans (f.trans (finSumFinEquiv.trans (finCongr sum))), ?_⟩
  intro i
  rw [Equiv.trans_apply, e.symm_apply_apply]
  change ((Fintype.equivFin b.J) i).val < h / 2
  exact ((Fintype.equivFin b.J) i).isLt.trans_le size.le

set_option maxHeartbeats 400000 in
/-- Vanishing in the rational Lie algebra of the descended model. -/
theorem CompatibleFrame.descended_vertical (hD : CompatibleFrame s e D)
    (E : Fin r ≃ Fin h) (order : ∀ i : b.J, (E (e (.inl i))).val < h / 2)
    {F : Type} [Field F] {v : Sp k ⟶ Sp F} {Y : AGp (Sp F)} {B : Y.VecExt}
    {a : AGp.Cart v (model G) Y} {c : AGp.Cart v W.E.total B.total}
    (comm : c.Comm a W.E.p B.p) {d : Module.Basis (Fin h) F B.total.ratLie}
    (lift : c.liftBasis d = D.reindex E) :
    ∀ j : Fin h, h / 2 ≤ j.val → B.p.d (Sp.pt (.id F)) (d j) = 0 := by
  intro j hj
  apply a.liftLie_injective
  rw [map_zero, ← comm.d_liftLie, ← c.liftBasis_apply d j, lift, Module.Basis.reindex_apply]
  obtain ⟨i, hi⟩ := e.surjective (E.symm j)
  rw [← hi]
  rcases i with i | i
  · have lt := order i
    rw [hi, E.apply_symm_apply] at lt
    exact (Nat.not_lt_of_ge hj lt).elim
  · exact hD.vertical i

end SectionConjecture.LogBound.TorusExpansion
