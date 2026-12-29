import SectionConjecture.LogBound.FormalExtension.FormalLaw
import SectionConjecture.LogBound.FormalExtension.Differential

/-!
# Base and vertical blocks of the formal logarithm

Trperiod 779–815. Record the splitting of the parameters into
base and vertical blocks and the addition formula in these coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension

noncomputable section

open SAV AV Vertical InverseChart MvPowerSeries MvFormalGroup

variable {k σ T J R : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}

/-- Assemble base parameters and vertical coordinates in the chosen order. -/
def pack (e : J ⊕ Fin n ≃ Fin r) (x : J → R) (v : Fin n → R) : Fin r → R :=
  Sum.elim x v ∘ e.symm

@[simp] theorem pack_base (e : J ⊕ Fin n ≃ Fin r) (x : J → R) (v : Fin n → R) (i : J) :
    pack e x v (e (.inl i)) = x i := by simp [pack]

@[simp] theorem pack_vector (e : J ⊕ Fin n ≃ Fin r) (x : J → R) (v : Fin n → R) (j : Fin n) :
    pack e x v (e (.inr j)) = v j := by simp [pack]

variable {e : b.J ⊕ Fin n ≃ Fin r} {F : Fin r → MvPowerSeries (Fin 2 × Fin r) k}
  {ℓ : Fin r → MvPowerSeries (Fin r) k} {Y Z : V.B (MvPowerSeries T k)}
  {p q w : Fin r → MvPowerSeries T k}

theorem Presents.of_split {x : O.R →ₐ[k] MvPowerSeries T k} {v : Fin n → MvPowerSeries T k}
    (hx : ∀ a, constantCoeff (x a) = O.origin a) (hv : ∀ i, constantCoeff (v i) = 0) :
    Presents s e (pack e (x ∘ b.coord) v) (split s x v) :=
  ⟨x, v, hx, hv, fun i => (pack_base e (x ∘ b.coord) v i).symm,
    fun j => (pack_vector e (x ∘ b.coord) v j).symm, rfl⟩

theorem Presents.vector {v : Fin n → MvPowerSeries T k} (hv : ∀ i, constantCoeff (v i) = 0) :
    Presents s e (pack e 0 v) (V.ι _ v) := by
  let x : O.R →ₐ[k] MvPowerSeries T k := (Algebra.ofId k _).comp O.origin
  have h : Presents s e (pack e (x ∘ b.coord) v) (split s x v) :=
    .of_split (fun _ => constantCoeff_C _) hv
  have hx : x ∘ b.coord = 0 := by
    funext j
    change C (O.origin (b.coord j)) = 0
    rw [b.coord_zero, map_zero]
  rw [hx, split, show V.map x s.val = 0 from by
    unfold x; rw [← V.comp, s.zero, map_zero], zero_add] at h
  exact h

theorem Universal.additive (hF : Universal s e F)
    (hℓ : hF.group.IsLogarithm (RingHom.id k) ℓ)
    (hp : Presents s e p Y) (hq : Presents s e q Z) (hw : Presents s e w (Y + Z)) (i : Fin r) :
    subst w (ℓ i) = subst p (ℓ i) + subst q (ℓ i) := by
  have he : w = hF.group.addVia (RingHom.id k) p q := by
    rw [hw.inj (hF.sum hp hq)]
    have hm (f : MvPowerSeries (Fin 2 × Fin r) k) : f.map (RingHom.id k) = f := by
      ext d
      rw [coeff_map]; rfl
    funext j
    rw [addVia, hm]
    rfl
  rw [he, hℓ.subst_addVia hp.centered hq.centered]

end
end SectionConjecture.LogBound.FormalExtension
