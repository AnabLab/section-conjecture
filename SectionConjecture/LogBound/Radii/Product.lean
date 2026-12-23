import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.TensorProduct.Maps
import SectionConjecture.LogBound.Radii.Characters

/-!
# Reconstruction from the coordinate characters

Lemma C.1 (`lem:onedisk`), the product assertion. The subalgebras
are fixed in advance. This assertion can be proved independently of
choosing square-root generators in them.

After base change to the torsor, the factors are algebras of functions
on two-element sets. Products of point indicators give generation and
let us glue any compatible family of ring maps. Generation then descends
the glued map. This argument only needs the free torsor structure.
-/

namespace SectionConjecture.LogBound.Radii

noncomputable section

open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

private theorem leftBasisCoeff_map {C D ι : Type} [CommRing C] [CommRing D] [DecidableEq ι]
    [Algebra A C] [Algebra A D] (b : Module.Basis ι A B) (f : C →ₐ[A] D)
    (v : B ⊗[A] C) (j : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b
      (Algebra.TensorProduct.map (AlgHom.id A B) f v) j =
      f (TensorProduct.equivFinsuppOfBasisLeft b v j) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp [hx, hy]

/-- Under the torsor isomorphism the fixed algebra for a coordinate kernel
corresponds to functions depending only on that coordinate. -/
private theorem coordinate_equiv [Module.Finite A B] [Module.Free A B]
    (σ : Binary n →* (B ≃ₐ[A] B))
    (e : (B ⊗[A] B) ≃ₐ[A] (Binary n → B))
    (he : ∀ x y g, e (x ⊗ₜ[A] y) g = x * σ g y) (i : Fin n) :
    ∃ E : (B ⊗[A] (factor σ i)) ≃ₐ[A] (Multiplicative (ZMod 2) → B),
      ∀ (x : B) (y : factor σ i) (g : Binary n), E (x ⊗ₜ[A] y) (g i) = x * σ g y.val := by
  classical
  let Q := factor σ i
  let j : B ⊗[A] Q →ₐ[A] B ⊗[A] B :=
    Algebra.TensorProduct.map (AlgHom.id A B) Q.val
  let w : Multiplicative (ZMod 2) → Binary n := fun a _ ↦ a
  let f : B ⊗[A] Q →ₐ[A] (Multiplicative (ZMod 2) → B) :=
    AlgHom.pi fun a ↦ ((Pi.evalAlgHom A (fun _ : Binary n ↦ B) (w a)).comp e.toAlgHom).comp j
  -- The image of j is invariant under right shifts that fix the i-th coordinate.
  have hinv (v : B ⊗[A] Q) (g k : Binary n) (hk : k i = 1) :
      e (j v) (g * k) = e (j v) g := by
    induction v using TensorProduct.inductionOn with
    | tmul x y =>
        simp only [j, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, he, map_mul,
          AlgEquiv.mul_apply]
        change x * σ g (σ k y.val) = x * σ g y.val
        rw [y.property k hk]
    | add x y hx hy => simp [hx, hy]
  have hcoord (v : B ⊗[A] Q) (g : Binary n) : e (j v) g = f v (g i) := by
    let k := (w (g i))⁻¹ * g
    have hk : k i = 1 := by
      change (g i)⁻¹ * g i = 1
      exact inv_mul_cancel _
    change e (j v) g = e (j v) (w (g i))
    simpa only [k, mul_inv_cancel_left] using hinv v (w (g i)) k hk
  let b := Module.Free.chooseBasis A B
  have hj : Function.Injective j := by
    intro x y hxy
    apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
    apply Finsupp.ext
    intro a
    apply Subtype.val_injective
    change Q.val (TensorProduct.equivFinsuppOfBasisLeft b x a) =
      Q.val (TensorProduct.equivFinsuppOfBasisLeft b y a)
    exact (leftBasisCoeff_map b Q.val x a).symm.trans
      ((congrArg (fun v ↦ TensorProduct.equivFinsuppOfBasisLeft b v a) hxy).trans
        (leftBasisCoeff_map b Q.val y a))
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply hj
    apply e.injective
    funext g
    rw [hcoord, hcoord, hxy]
  have hshift (v : B ⊗[A] B) (g k : Binary n) :
      e (Algebra.TensorProduct.map (AlgHom.id A B) (σ k).toAlgHom v) g = e v (g * k) := by
    induction v using TensorProduct.inductionOn with
    | tmul x y =>
        simp [he, AlgEquiv.mul_apply]
    | add x y hx hy => simp [hx, hy]
  have hfsurj : Function.Surjective f := by
    intro u
    let v := e.symm (fun g ↦ u (g i))
    have hv : e v = fun g ↦ u (g i) := e.apply_symm_apply _
    have hfix (k : Binary n) (hk : k i = 1) :
        Algebra.TensorProduct.map (AlgHom.id A B) (σ k).toAlgHom v = v := by
      apply e.injective
      funext g
      rw [hshift, hv]
      change u (g i * k i) = u (g i)
      rw [hk, mul_one]
    -- Invariance of v forces each right coefficient in the left basis expansion to lie in Q.
    let t := TensorProduct.equivFinsuppOfBasisLeft b v
    have ht (a : Module.Free.ChooseBasisIndex A B) : t a ∈ Q := by
      intro k hk
      change (σ k).toAlgHom (TensorProduct.equivFinsuppOfBasisLeft b v a) = t a
      rw [← leftBasisCoeff_map b (σ k).toAlgHom, hfix k hk]
    let v' : Module.Free.ChooseBasisIndex A B →₀ Q :=
      Finsupp.onFinset t.support (fun a ↦ ⟨t a, ht a⟩) fun a ha ↦ by
        exact Finsupp.mem_support_iff.mpr (fun hz ↦ ha (Subtype.ext hz))
    let x := (TensorProduct.equivFinsuppOfBasisLeft b).symm v'
    have hx : j x = v := by
      apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
      apply Finsupp.ext
      intro a
      rw [show j x = Algebra.TensorProduct.map (AlgHom.id A B) Q.val x from rfl,
        leftBasisCoeff_map b Q.val]
      change Q.val ((TensorProduct.equivFinsuppOfBasisLeft b)
        ((TensorProduct.equivFinsuppOfBasisLeft b).symm v') a) = t a
      rw [LinearEquiv.apply_symm_apply]
      rfl
    refine ⟨x, funext fun a ↦ ?_⟩
    change e (j x) (w a) = u a
    rw [hx, hv]
  refine ⟨AlgEquiv.ofBijective f ⟨hfinj, hfsurj⟩, fun x y g ↦ ?_⟩
  change f (x ⊗ₜ[A] y) (g i) = _
  rw [← hcoord]
  exact he x y.val g

/-- After base change to the torsor in Lemma C.1, the coordinate factor splits
as two copies of the cover algebra. The formula for pure tensors makes
`coordinate_equiv` linear over the cover algebra, as needed for descent. -/
theorem factor_split [Module.Free A B] [Module.Finite A B]
    (σ : Binary n →* (B ≃ₐ[A] B)) (hσ : Torsor σ) (i : Fin n) :
    ∃ e : (B ⊗[A] (factor σ i)) ≃ₐ[B] (Multiplicative (ZMod 2) → B),
      ∀ (x : B) (y : factor σ i) (g : Binary n), e (x ⊗ₜ[A] y) (g i) = x * σ g y.val := by
  obtain ⟨e, he⟩ := hσ
  obtain ⟨E, hE⟩ := coordinate_equiv σ e he i
  refine ⟨AlgEquiv.ofRingEquiv (f := E.toRingEquiv) ?_, hE⟩
  intro b
  funext t
  change E (b ⊗ₜ[A] 1) t = b
  simpa using hE b 1 (fun _ => t)

/-- The coordinate subalgebras generate the torsor algebra. After base change
this follows by multiplying indicators, and a linear retraction gives descent. -/
private theorem factors_generate [Module.Finite A B] [Module.Free A B] [Nontrivial B]
    (σ : Binary n →* (B ≃ₐ[A] B))
    (e : (B ⊗[A] B) ≃ₐ[A] (Binary n → B))
    (he : ∀ x y g, e (x ⊗ₜ[A] y) g = x * σ g y)
    (E : ∀ i, (B ⊗[A] (factor σ i)) ≃ₐ[A] (Multiplicative (ZMod 2) → B))
    (hE : ∀ i (x : B) (y : factor σ i) (g : Binary n),
      E i (x ⊗ₜ[A] y) (g i) = x * σ g y.val) :
    Algebra.adjoin A (⋃ i, (factor σ i : Set B)) = ⊤ := by
  classical
  let C := Algebra.adjoin A (⋃ i, (factor σ i : Set B))
  let α : B ⊗[A] C →ₐ[A] B ⊗[A] B :=
    Algebra.TensorProduct.map (AlgHom.id A B) C.val
  let S := (e.toAlgHom.comp α).range
  have hc (b : B) : (fun _ : Binary n ↦ b) ∈ S := by
    refine ⟨b ⊗ₜ[A] (1 : C), ?_⟩
    funext g
    change e (α (b ⊗ₜ[A] (1 : C))) g = b
    simp [α, he]
  have hcoord (i : Fin n) (f : Multiplicative (ZMod 2) → B) :
      (fun g : Binary n ↦ f (g i)) ∈ S := by
    let j : factor σ i →ₐ[A] C := Subalgebra.inclusion
      (fun _ hy ↦ Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨i, hy⟩))
    let β : B ⊗[A] factor σ i →ₐ[A] B ⊗[A] C :=
      Algebra.TensorProduct.map (AlgHom.id A B) j
    have hβ (z : B ⊗[A] factor σ i) (g : Binary n) :
        e (α (β z)) g = E i z (g i) := by
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        rw [show β (x ⊗ₜ[A] y) = x ⊗ₜ[A] j y by rfl,
          show α (x ⊗ₜ[A] j y) = x ⊗ₜ[A] y.val by rfl, he, hE]
      | add z w hz hw => simp only [map_add, Pi.add_apply, hz, hw]
    refine ⟨β ((E i).symm f), ?_⟩
    funext g
    change e (α (β ((E i).symm f))) g = f (g i)
    rw [hβ, AlgEquiv.apply_symm_apply]
  -- The product of the coordinate indicators is a point indicator on the whole group.
  have hind (x : Binary n) : (fun y : Binary n ↦ if x = y then (1 : B) else 0) ∈ S := by
    have hprod :
        (fun y : Binary n ↦ if x = y then (1 : B) else 0) =
          ∏ i : Fin n, (fun y : Binary n ↦ if x i = y i then (1 : B) else 0) := by
      funext y
      rw [Finset.prod_apply]
      by_cases h : x = y
      · subst y
        simp
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          simpa only [funext_iff, not_forall] using h
        rw [ite_eq_right h]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
    rw [hprod]
    exact S.prod_mem fun i _ ↦ hcoord i (fun b ↦ if x i = b then 1 else 0)
  have hS (f : Binary n → B) : f ∈ S := by
    have hsum : (∑ x : Binary n, (fun _ : Binary n ↦ f x) *
        (fun y : Binary n ↦ if x = y then (1 : B) else 0)) = f := by
      funext y
      simp only [Finset.sum_apply, Pi.mul_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hsum]
    exact S.sum_mem fun x _ ↦ S.mul_mem (hc (f x)) (hind x)
  -- A coefficient of multiplication by a basis vector gives a unital linear form.
  let b := Module.Free.chooseBasis A B
  let j := Classical.choice b.index_nonempty
  let l := (b.coord j).comp (LinearMap.mulRight A (b j))
  have hl : l 1 = 1 := by simp [l]
  let p : B ⊗[A] B →ₗ[A] B :=
    (TensorProduct.lid A B).toLinearMap.comp (TensorProduct.map l LinearMap.id)
  have hp (x y : B) : p (x ⊗ₜ[A] y) = l x • y := by
    simp [p]
  have hmem (z : B ⊗[A] C) : p (α z) ∈ C := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [show α (x ⊗ₜ[A] y) = x ⊗ₜ[A] y.val by rfl, hp]
      exact C.smul_mem y.property (l x)
    | add z w hz hw => simpa only [map_add] using C.add_mem hz hw
  change C = ⊤
  refine le_antisymm le_top ?_
  intro x _
  obtain ⟨z, hz⟩ := hS (e (1 ⊗ₜ[A] x))
  have hz' : α z = 1 ⊗ₜ[A] x := e.injective hz
  simpa only [hz', hp, hl, one_smul] using hmem z

/-- The product of split coordinate covers in Lemma C.1 (`lem:onedisk`).
Products of coordinate idempotents give one summand for each tuple. -/
private theorem glue_binary {T : Type} [CommRing T] (j : B →+* T)
    (u : Fin n → (Multiplicative (ZMod 2) → B) →+* T)
    (hu : ∀ i b, u i (fun _ ↦ b) = j b) :
    ∃ G : (Binary n → B) →+* T, (∀ b, G (fun _ ↦ b) = j b) ∧
      ∀ i (f : Multiplicative (ZMod 2) → B), G (fun g ↦ f (g i)) = u i f := by
  classical
  let δ (a : Multiplicative (ZMod 2)) : Multiplicative (ZMod 2) → B := Pi.single a 1
  let d (i : Fin n) (a : Multiplicative (ZMod 2)) := u i (δ a)
  have hd (i : Fin n) : CompleteOrthogonalIdempotents (d i) :=
    (CompleteOrthogonalIdempotents.single (fun _ : Multiplicative (ZMod 2) ↦ B)).map (u i)
  let w (g : Binary n) : T := ∏ i, d i (g i)
  have hsum : ∑ g, w g = 1 := by
    change (∑ g : Binary n, ∏ i, d i (g i)) = 1
    rw [← Fintype.prod_sum d]
    simp only [fun i ↦ (hd i).complete, Finset.prod_const_one]
  have hmul (g h : Binary n) : w g * w h = if g = h then w g else 0 := by
    change (∏ i, d i (g i)) * (∏ i, d i (h i)) = _
    rw [← Finset.prod_mul_distrib]
    by_cases hgh : g = h
    · subst h
      rw [ite_eq_left rfl]
      exact Finset.prod_congr rfl fun i _ ↦ (hd i).idem (g i)
    · rw [ite_eq_right hgh]
      have hcoord : ∃ i, g i ≠ h i := by
        by_contra! h
        exact hgh (funext h)
      obtain ⟨i, hi⟩ := hcoord
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((hd i).ortho hi)
  let G : (Binary n → B) →+* T :=
    { toFun := fun f ↦ ∑ g, w g * j (f g)
      map_one' := by
        change (∑ g, w g * j 1) = 1
        simp only [map_one, mul_one, hsum]
      map_zero' := by
        change (∑ g, w g * j 0) = 0
        simp
      map_add' := fun f h ↦ by
        change (∑ g, w g * j (f g + h g)) = (∑ g, w g * j (f g)) + ∑ g, w g * j (h g)
        simp only [map_add, mul_add, Finset.sum_add_distrib]
      map_mul' := fun f h ↦ by
        change (∑ g, w g * j (f g * h g)) =
          (∑ g, w g * j (f g)) * ∑ g, w g * j (h g)
        symm
        calc
          _ = ∑ g, ∑ k, (w g * w k) * (j (f g) * j (h k)) := by
            rw [Finset.sum_mul]
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ac_rfl
          _ = _ := by
            simp only [hmul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
              ite_true, map_mul] }
  refine ⟨G, ?_, ?_⟩
  · intro b
    change (∑ g, w g * j b) = j b
    rw [← Finset.sum_mul, hsum, one_mul]
  · intro i f
    change (∑ g, w g * j (f (g i))) = u i f
    calc
      _ = ∑ g, w g * u i f := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have hdi : d i (g i) * j (f (g i)) = d i (g i) * u i f := by
          change u i (δ (g i)) * j (f (g i)) = u i (δ (g i)) * u i f
          rw [← hu i (f (g i)), ← map_mul, ← map_mul]
          congr 1
          ext a
          by_cases h : a = g i <;> simp [δ, h, Pi.single_eq_of_ne]
        have hw : w g = (∏ k ∈ Finset.univ.erase i, d k (g k)) * d i (g i) :=
          (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
        rw [hw, mul_assoc, mul_assoc, hdi]
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Descent for the glued map in Lemma C.1 (`lem:onedisk`). The factors generate the
algebra, so any extension after an injective change of target already lands in the
original target. -/
private theorem descend_product {S T : Type} [CommRing S] [CommRing T] [Algebra A S]
    [Algebra A T] (Q : Fin n → Subalgebra A B)
    (hQ : Algebra.adjoin A (⋃ i, (Q i : Set B)) = ⊤)
    (j : S →ₐ[A] T) (hj : Function.Injective j) (t : ∀ i, Q i →ₐ[A] S) (f : B →ₐ[A] T)
    (hf : ∀ i (x : Q i), f x.val = j (t i x)) :
    ∃! g : B →+* S, Over (algebraMap A S) g ∧ ∀ i (b : Q i), g b.val = t i b := by
  have hle : Algebra.adjoin A (⋃ i, (Q i : Set B)) ≤ j.range.comap f := by
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨t i ⟨x, hi⟩, (hf i ⟨x, hi⟩).symm⟩
  rw [hQ] at hle
  let f' := f.codRestrict j.range fun x ↦ hle (Algebra.mem_top)
  let e := AlgEquiv.ofInjective j hj
  let g := e.symm.toAlgHom.comp f'
  have hg (i : Fin n) (x : Q i) : g x.val = t i x := by
    apply e.injective
    change e (e.symm (f' x.val)) = _
    rw [e.apply_symm_apply]
    exact Subtype.ext (hf i x)
  refine ⟨g.toRingHom, ⟨fun a ↦ g.commutes a, hg⟩, ?_⟩
  rintro h ⟨ha, he⟩
  let h' : B →ₐ[A] S := { h with commutes' := ha }
  suffices h' = g from congrArg AlgHom.toRingHom this
  apply AlgHom.ext_of_adjoin_eq_top hQ
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact (he i ⟨x, hi⟩).trans (hg i ⟨x, hi⟩).symm

/-- After base change along the torsor, all coordinate covers are split. Glue their
sections there and descend along the faithfully flat extension, as in Lemma C.1
(`lem:onedisk`). -/
private theorem isProduct_of_split [Module.Finite A B] [Module.Free A B] [Nontrivial B]
    (σ : Binary n →* (B ≃ₐ[A] B))
    (e : (B ⊗[A] B) ≃ₐ[A] (Binary n → B))
    (he : ∀ x y g, e (x ⊗ₜ[A] y) g = x * σ g y)
    (E : ∀ i, (B ⊗[A] (factor σ i)) ≃ₐ[A] (Multiplicative (ZMod 2) → B))
    (hE : ∀ i (x : B) (y : factor σ i) (g : Binary n),
      E i (x ⊗ₜ[A] y) (g i) = x * σ g y.val) :
    IsProduct (factor σ) := by
  intro S _ r t ht
  let : Algebra A S := r.toAlgebra
  let t' (i : Fin n) : factor σ i →ₐ[A] S := { t i with commutes' := ht i }
  let j : S →ₐ[A] B ⊗[A] S := Algebra.TensorProduct.includeRight
  let k : B →ₐ[A] B ⊗[A] S := Algebra.TensorProduct.includeLeft
  have hj : Function.Injective j :=
    Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) S
  let v (i : Fin n) : (B ⊗[A] (factor σ i)) →ₐ[A] B ⊗[A] S :=
    Algebra.TensorProduct.lift k (j.comp (t' i)) fun _ _ ↦ Commute.all _ _
  let u (i : Fin n) := (v i).toRingHom.comp (E i).symm.toRingEquiv.toRingHom
  have hu (i : Fin n) (x : B) : u i (fun _ ↦ x) = k x := by
    have hc : (fun _ ↦ x) = E i (x ⊗ₜ[A] (1 : factor σ i)) := by
      funext a
      simpa using (hE i x 1 (fun _ ↦ a)).symm
    change v i ((E i).symm (fun _ ↦ x)) = _
    rw [hc, (E i).symm_apply_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  obtain ⟨G, hG, hGi⟩ := glue_binary k.toRingHom u hu
  let f₀ := G.comp (e.toAlgHom.comp Algebra.TensorProduct.includeRight).toRingHom
  have hf₀ (a : A) : f₀ (algebraMap A B a) = algebraMap A (B ⊗[A] S) a := by
    change G ((e.toAlgHom.comp Algebra.TensorProduct.includeRight) (algebraMap A B a)) = _
    rw [AlgHom.commutes]
    exact (hG (algebraMap A B a)).trans (k.commutes a)
  let f : B →ₐ[A] B ⊗[A] S := { f₀ with commutes' := hf₀ }
  refine descend_product (factor σ) (factors_generate σ e he E hE) j hj t' f ?_
  intro i x
  have hx : e (1 ⊗ₜ[A] (x : B)) = fun g ↦ E i (1 ⊗ₜ[A] x) (g i) := by
    funext g
    rw [he, hE]
  change G (e (1 ⊗ₜ[A] (x : B))) = _
  rw [hx, hGi]
  change v i ((E i).symm (E i (1 ⊗ₜ[A] x))) = _
  rw [(E i).symm_apply_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

variable [IsDomain A] [IsPrincipalIdealRing A] [Nontrivial B]
variable [Module.Finite A B] [Module.Free A B] [Algebra.Etale A B]

/-- Lemma C.1 (`lem:onedisk`), an elementary abelian torsor is the
fibre product of the pushouts by the coordinate characters.
After trivialization this is the product description of the group.
The case of zero characters is allowed. -/
theorem factor_product (h₂ : IsUnit (2 : A)) (σ : Binary n →* (B ≃ₐ[A] B))
    (hσ : Torsor σ) (hq : ∀ i, Double A (factor σ i)) : IsProduct (factor σ) := by
  obtain ⟨e, he⟩ := hσ
  choose E hE using coordinate_equiv σ e he
  exact isProduct_of_split σ e he E hE

end
end SectionConjecture.LogBound.Radii
