import SectionConjecture.LogBound.TorusExpansion.InvariantLaw
import SectionConjecture.LogBound.TorusExpansion.TapeLieFrame

/-!
# Normalization of the formal differential in the tape Lie frame

The linear terms of the universal point are computed by the same
dual-number points used to define the basis of the Lie algebra.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV AV Vertical AlgebraicGeometry OAI.NumberTheory.Transcendence
open InverseChart FormalExtension MvPowerSeries TapeLieFrame

variable {k σ : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
    {W : Vertical.Universal G n} {s : W.family.Normalized O} {u : σ → O.R}
    {b : Parameters O.origin u} {e : b.J ⊕ Fin n ≃ Fin r}

local notation "A" => MvPowerSeries (Fin r) k

private def formalJet (j : Fin r) : A →ₐ[k] DualNumber k where
  toFun f := ⟨constantCoeff f, constantCoeff (pderiv j f)⟩
  map_one' := TrivSqZeroExt.ext (map_one _) (by
    change constantCoeff (pderiv j (1 : A)) = 0
    rw [pderiv_one, map_zero])
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by
    change constantCoeff (pderiv j (0 : A)) = 0
    rw [map_zero, map_zero])
  map_add' f g := TrivSqZeroExt.ext (map_add _ _ _) (by
    change constantCoeff (pderiv j (f + g)) =
      constantCoeff (pderiv j f) + constantCoeff (pderiv j g)
    rw [map_add, map_add])
  map_mul' f g := TrivSqZeroExt.ext (map_mul _ _ _) (by
    change constantCoeff (pderiv j (f * g)) =
      constantCoeff f * constantCoeff (pderiv j g) + constantCoeff (pderiv j f) * constantCoeff g
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      mul_comm (constantCoeff g)])
  commutes' c := TrivSqZeroExt.ext (constantCoeff_C c) (by
    change constantCoeff (pderiv j (C c : A)) = 0
    rw [pderiv_C, map_zero])

private theorem formalJet_X (j l : Fin r) :
    formalJet (k := k) j (X l) = ⟨0, if j = l then 1 else 0⟩ := by
  refine TrivSqZeroExt.ext (constantCoeff_X _) ?_
  change constantCoeff (pderiv j (X l : A)) = if j = l then 1 else 0
  by_cases h : j = l
  · rw [h, pderiv_X_self, map_one, if_pos rfl]
  · rw [pderiv_X_of_ne (Ne.symm h), map_zero, if_neg h]

/-- Exactly the final clause of `tapeLieFrameGoal`. -/
def CompatibleFrame (s : W.family.Normalized O) (e : b.J ⊕ Fin n ≃ Fin r)
    (D : Module.Basis (Fin r) k W.E.total.ratLie) : Prop :=
  ∀ v : W.E.total.ratLie, ∃ x : O.R →ₐ[k] DualNumber k,
    (∀ a, x a = ⟨O.origin a, ∑ j, b.slope a j * D.equivFun v (e (.inl j))⟩) ∧
    v.dualPt.val = (show W.E.total.pt (base k (DualNumber k)) from
      split s x (fun j => ⟨0, D.equivFun v (e (.inr j))⟩)).val

variable {D : Module.Basis (Fin r) k W.E.total.ratLie}

set_option maxHeartbeats 400000 in
private theorem jet_at_origin {Y : W.family.B (MvPowerSeries (Fin r) k)}
    (hD : CompatibleFrame s e D) (hY : Presents s e X Y) (j : Fin r) :
    (show W.E.total.pt (base k (DualNumber k)) from
      W.family.map (formalJet j) Y).val = (D j).dualPt.val := by
  obtain ⟨x, v, hx, _, hi, hj, rfl⟩ := hY
  obtain ⟨x', hx', he⟩ := hD (D j)
  have hx0 : ∀ a, ((formalJet (k := k) j).comp x a).fst = O.origin a := hx
  have hv (i : b.J) : ((formalJet (k := k) j).comp x (b.coord i)).snd =
      D.equivFun (D j) (e (.inl i)) := by
    rw [AlgHom.comp_apply, hi, formalJet_X, Module.Basis.equivFun_self]
    rfl
  have hc : (formalJet (k := k) j).comp x = x' := by
    rw [eq_jet b _ hx0]
    apply AlgHom.ext
    intro a
    rw [jet_constr_apply, hx']
    simp only [hv]
    rfl
  have hz : (formalJet (k := k) j) ∘ v = fun i => (⟨0, D.equivFun (D j) (e (.inr i))⟩ : DualNumber k) := by
    funext i
    rw [Function.comp_apply, hj, formalJet_X, Module.Basis.equivFun_self]
  rw [map_split, hc, hz]
  exact he.symm

private theorem map_val_eq {S : Scheme.{0}} {R T : Type} [CommRing R] [CommRing T]
    (H : AGp S) {x : S.pt R} {y z : S.pt T} (φ : R →+* T)
    (a : x.map φ = y) (b : x.map φ = z) (P : H.pt x) :
    (H.map φ a P).val = (H.map φ b P).val :=
  (AGp.val_map φ a P).trans (AGp.val_map φ b P).symm

set_option maxHeartbeats 400000 in
theorem velocity_origin {Y : W.family.B (MvPowerSeries (Fin r) k)}
    (hD : CompatibleFrame s e D) (hY : Presents s e X Y) (i j : Fin r) :
    constantCoeff (velocity (D.coord i) Y j) = if i = j then 1 else 0 := by
  let v : Ω[A⁄k] →ₛₗ[(constantCoeff : A →+* k)] k :=
    { toFun := fun ω => constantCoeff ((pderiv j).liftKaehlerDifferential ω)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a x => by rw [map_smul, smul_eq_mul, map_mul, smul_eq_mul] }
  let q : A →ₐ[k] DualNumber k := formalJet j
  have hq : (base k A).map q.toRingHom = AGp.thick (Sp.pt (RingHom.id k)) :=
    (base_map q).trans thick_rat.symm
  have hpt : W.E.total.map q.toRingHom hq Y = (D j).dualPt := by
    apply AGp.pt.ext
    have eq := map_val_eq W.E.total q.toRingHom hq (base_map q) Y
    exact eq.trans (jet_at_origin hD hY j)
  have hv (a : A) : q.toRingHom a = (constantCoeff a, v (KaehlerDifferential.D k A a)) := by
    change q a = (constantCoeff a,
      constantCoeff ((pderiv j).liftKaehlerDifferential (KaehlerDifferential.D k A a)))
    rw [Derivation.liftKaehlerDifferential_comp_D] <;> rfl
  have he := AGp.eval_invariant (D.coord i) Y v q.toRingHom hq hv
  rw [hpt, AGp.dlog_dualPt, AGp.extendDual_id] at he
  exact he.trans (by rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply]; simp [eq_comm])

end SectionConjecture.LogBound.TorusExpansion
