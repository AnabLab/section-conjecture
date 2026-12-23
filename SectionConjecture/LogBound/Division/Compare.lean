import SectionConjecture.LogBound.Division.Tuple

/-!
# Transferring tangent injectivity to the equations

In Lemma 12.2 evaluate (12.6) in the quotient by the equations at
the source. Two first-order evaluations with the same reduction
are equal on the source coordinates as soon as they are equal on
the target coordinates. Only a single copy of (12.6) in this
quotient is needed.
-/

open SAV MvPolynomial TrivSqZeroExt

namespace SectionConjecture.LogBound.Division

open AV Vertical Infinitesimal

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {G : AbVar k} {O : OriginChart G} {σ ρ : Type} {n D : ℕ}
  {V : Family G n} {s : V.Normalized O}

namespace Maps

/-- Injectivity tested on a fixed list of coordinates. -/
theorem compare [CharZero K] {B : Type} [CommRing B] [Algebra k B] {x y : Tuple O ρ n B}
    (h : Maps s D x y) (hd : (D : K) ≠ 0)
    (u : σ → O.R) (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (f g : B →ₐ[k] Dual K) (hb : (base k K).comp f = (base k K).comp g)
    (hy : f ∘ y.entries u = g ∘ y.entries u) :
    f ∘ x.entries u = g ∘ x.entries u := by
  have h' := h.map g
  have he : y.map f = y.map g := Tuple.injective u hu (by
    dsimp only
    rw [Tuple.map_entries, Tuple.map_entries, hy])
  rw [← he] at h'
  have hx : (x.map f).map (base k K) = (x.map g).map (base k K) := by
    apply Tuple.injective u hu
    dsimp only
    rw [Tuple.map_entries, Tuple.map_entries, Tuple.map_entries, Tuple.map_entries]
    change ((base k K).comp f) ∘ x.entries u = ((base k K).comp g) ∘ x.entries u
    rw [hb]
  rw [← Tuple.map_entries, ← Tuple.map_entries, cancel hd (h.map f) h' hx]

end Maps

namespace Centre

variable {A : Type} [CommRing A] [Algebra K A] [Algebra k A] [IsScalarTower k K A]
  {I : Ideal A} (c : Centre K A I) {τ : Type} (y : τ → A)

open Equations.Jet.Pullback

/-- A tangent annihilating the rows factors through their quotient. -/
def factor (f : A →ₐ[K] Dual K) (hf : ∀ i, f (y i) = 0) :
    ring y →ₐ[K] Dual K := by
  have h : Ideal.span (Set.range y) ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hf i
  exact Ideal.Quotient.liftₐ _ f (fun _ ha => h ha)

theorem factor_apply (f : A →ₐ[K] Dual K) (hf : ∀ i, f (y i) = 0) (z : A) :
    factor y f hf (quotient K y z) = f z := rfl

/-- The tangent with zero infinitesimal part. -/
def trivial : A →ₐ[K] Dual K := (inlAlgHom K K K).comp c.eval

/-- A single tuple over the quotient supplies all dual-number
evaluations required in the tangent criterion. -/
theorem rigid [CharZero K] (hc : ∀ i, c.eval (y i) = 0) (hd : (D : K) ≠ 0)
    (u : σ → O.R) (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (x v : σ ⊕ ρ ⊕ Fin n → A) (a : σ ⊕ ρ ⊕ Fin n → K)
    {X Y : Tuple O ρ n (ring y)} (h : Maps s D X Y)
    (hx : X.entries u = quotient K y ∘ (fun i => x i + algebraMap K A (a i)))
    (hv : Y.entries u = quotient K y ∘ v) :
    c.Rigid x y v := by
  intro f hf hy ht j
  have hy' (i) : f (y i) = 0 := TrivSqZeroExt.ext ((hf _).trans (hc _)) (hy i)
  have ht' (i) : f (v i) = c.trivial (v i) := TrivSqZeroExt.ext (hf _) (ht i)
  have hz (i) : c.trivial (y i) = 0 := TrivSqZeroExt.ext (hc _) rfl
  let F := (factor y f hy').restrictScalars k
  let H := (factor y c.trivial hz).restrictScalars k
  have hbase : (base k K).comp F = (base k K).comp H := by
    apply AlgHom.ext
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Ideal.span (Set.range y)) z
    exact hf z
  have he : F ∘ X.entries u = H ∘ X.entries u := by
    apply h.compare hd u hu _ _ hbase
    rw [hv]
    exact funext ht'
  rw [hx] at he
  have he' : f (x j + algebraMap K A (a j)) = c.trivial (x j + algebraMap K A (a j)) :=
    congrFun he j
  rw [map_add, map_add, AlgHom.commutes, AlgHom.commutes, add_left_inj] at he'
  rw [he']
  rfl

end Centre

end
end SectionConjecture.LogBound.Division
