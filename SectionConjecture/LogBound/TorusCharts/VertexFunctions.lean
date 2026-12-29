import SectionConjecture.LogBound.TorusCharts.CentreFibre
import SectionConjecture.LogBound.TorusCharts.TranslatedCover

/-!
# Regular vertex functions and the common translated open

Trmark 178–186. Interpolate independently at the lifts of the fixed
centre before shrinking the base. A polynomial nonvanishing test may
use any of the new vertices and any pre-existing regular functions
on the spread. It suffices to check it on the prescribed values.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open AV Vertical Vertical.Family Division MvPolynomial

variable {k S E : Type} [Field k] [IsAlgClosed k] [CommRing S] [Algebra k S]
  [CommRing E] {ι J : Type}

/-- The same functions interpolate all the vertices and avoid the
bad loci over the entire original fibre. -/
theorem CentreFibre.vertices [Algebra S E] [Module.Finite S E] (u : S →ₐ[k] k)
    (v : Sol u.toRingHom E → J → k) (test : ι → MvPolynomial J E)
    (good : ∀ x : Sol u.toRingHom E, ∀ i, eval₂ x.toRingHom (v x) (test i) ≠ 0) :
    ∃ w : J → E, (∀ x : Sol u.toRingHom E, ∀ j, x (w j) = v x j) ∧
      ∀ Q : Ideal E, Q.IsPrime → Q.under S = RingHom.ker u → ∀ i, eval w (test i) ∉ Q := by
  choose w hw using fun j => interpolate (fun x => v x j)
  refine ⟨w, fun x j => hw j x, (avoid_iff u (fun i => eval w (test i))).mpr ?_⟩
  intro x i
  change x.toRingHom (eval w (test i)) ≠ 0
  rw [eval₂_comp, show x.toRingHom ∘ w = v x from funext fun j => hw j x]
  exact good x i

namespace ScalarChart

variable {G : AbVar k} {O : OriginChart G} {n : ℕ} {V : Family G n} {T : V.B k}
  {τ σ : Type} (U : ScalarChart (V := V) T τ) (s : V.Normalized O)
  [Algebra (Localization.Away U.h) E] [Module.Finite (Localization.Away U.h) E]

/-- After translating, any compatible lift over any algebra inverts
all the tests. The pullback includes the presentation of the scalar
functions in the original generators. -/
theorem with_vertices [Finite τ] [Fintype ι]
    (z : σ → O.R) (hz : Algebra.adjoin k (Set.range z) = ⊤)
    (v : Sol U.centre.toRingHom E → J → k) (test : ι → MvPolynomial J E)
    (good : ∀ x : Sol U.centre.toRingHom E, ∀ i, eval₂ x.toRingHom (v x) (test i) ≠ 0) :
    ∃ (w : J → E) (P : U.Pullback s), (∀ x : Sol U.centre.toRingHom E, ∀ j, x (w j) = v x j) ∧
      Nonempty (P.values.Presentation z) ∧
      ∀ {A : Type} [CommRing A] [Algebra k A] (x : O.R →ₐ[k] A) (hx : IsUnit (x P.d))
        (a : E →+* A),
        (∀ y, a (algebraMap (Localization.Away U.h) E y) =
          Fractions.lift P.d x hx (P.ψ y)) → ∀ i, IsUnit (eval₂ a (a ∘ w) (test i)) := by
  obtain ⟨w, hw, h⟩ := CentreFibre.vertices U.centre v test good
  obtain ⟨P, hP, ha⟩ := U.presented_on_fibre s z hz (fun i => eval w (test i)) h
  refine ⟨w, P, hw, hP, fun x hx a he i => ?_⟩
  rw [← eval₂_comp]
  exact ha x hx a he i

/-- All the tests are units on the actual translated cover. Evaluation at
zero recovers the chosen value at the corresponding original lift. -/
theorem vertices_on_cover [Finite τ] [Fintype ι]
    (z : σ → O.R) (hz : Algebra.adjoin k (Set.range z) = ⊤)
    (v : Sol U.centre.toRingHom E → J → k) (test : ι → MvPolynomial J E)
    (good : ∀ x : Sol U.centre.toRingHom E, ∀ i, eval₂ x.toRingHom (v x) (test i) ≠ 0) :
    ∃ (w : J → E) (P : U.Pullback s), Nonempty (P.values.Presentation z) ∧
      (∀ x : Sol P.zeroPoint (P.Cover E), ∀ j,
        x (P.fromSpread E (w j)) = v (P.fibreEquiv E x) j) ∧
      ∀ i, IsUnit (P.fromSpread E (eval w (test i))) := by
  obtain ⟨w, P, hw, hP, h⟩ := U.with_vertices s z hz v test good
  refine ⟨w, P, hP, fun x j => hw (P.fibreEquiv E x) j, fun i =>
    P.isUnit_fromSpread E _ ?_⟩
  intro A _ _ x hx b hb
  rw [eval₂_comp]
  exact h x hx b hb i

/-- Prescribe only the pairs that need separation. In particular
the cusp endpoint can be omitted from the puncture tests. The same
regular functions work at every lift and for every path. -/
theorem separated_vertices [Finite τ] [Fintype ι] {H : Type} [Fintype H]
    (z : σ → O.R) (hz : Algebra.adjoin k (Set.range z) = ⊤)
    (v : Sol U.centre.toRingHom E → J → k)
    (edge : ι → J × J) (puncture : H → J × E)
    (adj : ∀ x i, v x (edge i).1 ≠ v x (edge i).2)
    (sep : ∀ x : Sol U.centre.toRingHom E, ∀ l, v x (puncture l).1 ≠ x (puncture l).2) :
    ∃ (w : J → E) (P : U.Pullback s), Nonempty (P.values.Presentation z) ∧
      (∀ x : Sol P.zeroPoint (P.Cover E), ∀ j,
        x (P.fromSpread E (w j)) = v (P.fibreEquiv E x) j) ∧
      (∀ i, IsUnit (P.fromSpread E (w (edge i).1 - w (edge i).2))) ∧
      ∀ l, IsUnit (P.fromSpread E (w (puncture l).1 - (puncture l).2)) := by
  let t : ι ⊕ H → MvPolynomial J E := Sum.elim
    (fun i => X (edge i).1 - X (edge i).2)
    (fun l => X (puncture l).1 - MvPolynomial.C (puncture l).2)
  have good (x : Sol U.centre.toRingHom E) (i) : eval₂ x.toRingHom (v x) (t i) ≠ 0 := by
    change eval₂Hom x.toRingHom (v x) (t i) ≠ 0
    cases i with
    | inl i => simpa [t] using sub_ne_zero.mpr (adj x i)
    | inr l => simpa [t] using sub_ne_zero.mpr (sep x l)
  obtain ⟨w, P, hP, hw, h⟩ := U.vertices_on_cover s z hz v t good
  exact ⟨w, P, hP, hw, fun i => by simpa [t] using h (.inl i),
    fun l => by simpa [t] using h (.inr l)⟩

end ScalarChart
end
end SectionConjecture.LogBound.TorusCharts
