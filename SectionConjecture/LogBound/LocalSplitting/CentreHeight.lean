import SectionConjecture.LogBound.LocalSplitting.PairRestriction
import SectionConjecture.LogBound.RelativeHeight.Uniform
import SectionConjecture.LogBound.PadicMatch.Algebraic

/-!
# Height of fixed functions on the common pair cover

Trperiod 982–1013, trmark 119–141 and trchoice 34–60. The left argument
is the divided point, the right argument is the origin. One constant
works for every ground embedding and every lift to the translated cover.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch

open SAV AV OAI.NumberTheory.Transcendence Arith LocalSplitting.Receiver.Pullback

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {G : AbVar k} {T : OriginChart G}
  {X I : Type} {d : T.R} {s : X → T.R} {δ : I → T.R} (B : PairPatch T d s δ)
  (E : Type) [CommRing E] [Algebra (Localization.Away d) E]

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC

section Helpers

open scoped TensorProduct

/-- A ring map on an étale algebra whose restriction to the base factors through a field `L`
takes values algebraic over `L`: base change to `L` is finite over `L`. -/
private theorem isAlgebraic_of_etale {R S L M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Field L] [CommRing M] [Algebra L M] (x : S →+* M) (p : R →+* L)
    (hx : x.comp (algebraMap R S) = (algebraMap L M).comp p) (a : S) :
    IsAlgebraic L (x a) := by
  let _ : Algebra R L := p.toAlgebra
  let _ : Algebra R M := ((algebraMap L M).comp p).toAlgebra
  have : IsScalarTower R L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : S →ₐ[R] M := { x with commutes' := fun r => RingHom.congr_fun hx r }
  have : Module.Finite L (L ⊗[R] S) := Algebra.FormallyUnramified.finite_of_free L (L ⊗[R] S)
  have h := (Algebra.IsIntegral.isIntegral (R := L) ((1 : L) ⊗ₜ[R] a)).map
    (AlgHom.liftEquiv R L S M g)
  rw [AlgHom.liftEquiv_tmul, one_smul] at h
  exact h.isAlgebraic

end Helpers

/-- Fix the list of functions before the embedding, the divided point and
the lift. Only the selected coordinates of the left argument are charged. -/
theorem centre_height [Algebra.Etale (Localization.Away d) E] [Finite X]
    {τ : Type} [Finite τ] (w : τ → ringC) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (χ : k →+* qbar) (v : T.R →ₐ[k] k) (q : ringC →+* qbar),
        q.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom →
        q.comp ((inc).comp B.right.toRingHom) = χ.comp T.origin.toRingHom →
        1 + affineHeight (q ∘ w) ≤ C * (1 + affineHeight (v ∘ s)) := by
  let ι := {t : (k →+* qbar) × (T.R →ₐ[k] k) × (ringC →+* qbar) //
    t.2.2.comp ((inc).comp B.left.toRingHom) = t.1.comp t.2.1.toRingHom ∧
      t.2.2.comp ((inc).comp B.right.toRingHom) = t.1.comp T.origin.toRingHom}
  let h (t : ι) := 1 + affineHeight (t.val.2.1 ∘ s)
  have hh (t : ι) : 1 ≤ h t := le_add_of_nonneg_right (affineHeight_nonneg _)
  suffices hs : ∀ (U : Ultrafilter ℕ) (a : ℕ → ι) (j : τ), RelativeHeight.Controlled (h ∘ a)
      (Schanuel.MovingFlags.seqGerm U (fun n => (a n).val.2.2 (w j))) by
    obtain ⟨C, hC, he⟩ := RelativeHeight.uniform (fun t : ι => t.val.2.2 ∘ w) h hh hs
    exact ⟨C, hC, fun χ v q hl hr => he ⟨(χ, v, q), hl, hr⟩⟩
  intro U a j
  have hb (n : ℕ) : 1 ≤ (h ∘ a) n := hh (a n)
  let F := RelativeHeight.field U qbar hb
  let Q : ringC →+* Schanuel.MovingFlags.UltraGerm U qbar :=
    (Filter.Germ.coeRingHom U.toFilter).comp (RingHom.pi fun n => (a n).val.2.2)
  have hl (y : T.R) : Q (inc (B.left y)) =
      Schanuel.MovingFlags.seqGerm U (fun n => (a n).val.1 ((a n).val.2.1 y)) := by
    change Schanuel.MovingFlags.seqGerm U (fun n => (a n).val.2.2 (inc (B.left y))) = _
    exact congrArg _ (funext fun n => RingHom.congr_fun (a n).property.1 y)
  have hr (y : T.R) : Q (inc (B.right y)) =
      Schanuel.MovingFlags.seqGerm U (fun n => (a n).val.1 (T.origin y)) := by
    change Schanuel.MovingFlags.seqGerm U (fun n => (a n).val.2.2 (inc (B.right y))) = _
    exact congrArg _ (funext fun n => RingHom.congr_fun (a n).property.2 y)
  have hc (y : k) : Q (inc (B.left (algebraMap k T.R y))) ∈ F := by
    rw [hl]
    refine (RelativeHeight.controlled_iff _).mpr ⟨height y, height_nonneg y,
      Filter.Eventually.of_forall fun n => ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_self_apply, height_map]
    exact le_mul_of_one_le_right (height_nonneg y) (hb n)
  have hd (i : I) : Q (inc (B.right (δ i))) ∈ F := by
    rw [hr]
    refine (RelativeHeight.controlled_iff _).mpr ⟨height (T.origin (δ i)), height_nonneg _,
      Filter.Eventually.of_forall fun n => ?_⟩
    rw [height_map]
    exact le_mul_of_one_le_right (height_nonneg _) (hb n)
  have hx (x : X) : Q (inc (B.left (s x))) ∈ F := by
    rw [hl]
    refine (RelativeHeight.controlled_iff _).mpr ⟨1, zero_le_one,
      Filter.Eventually.of_forall fun n => ?_⟩
    rw [height_map, one_mul]
    exact (height_le_affineHeight (Set.finite_range ((a n).val.2.1 ∘ s)) x).trans
      (le_add_of_nonneg_left zero_le_one)
  let z := Sum.elim (B.left ∘ s) (B.right ∘ δ)
  let _ := Pullback.coordinates (k := k) B.plus.toRingHom E z
  have : Algebra.Etale (MvPolynomial (X ⊕ I) k) ringC :=
    Pullback.cover_etale (k := k) B.plus.toRingHom E z B.etale
  have hmem (r : MvPolynomial (X ⊕ I) k) : Q (algebraMap _ ringC r) ∈ F := by
    induction r using MvPolynomial.induction_on with
    | C c =>
      change Q (inc (MvPolynomial.aeval z (MvPolynomial.C c))) ∈ F
      rw [MvPolynomial.aeval_C, ← B.left.commutes]
      exact hc c
    | add f g hf hg => rw [map_add, map_add]; exact F.add_mem hf hg
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine F.mul_mem hp ?_
      change Q (inc (MvPolynomial.aeval z (MvPolynomial.X i))) ∈ F
      rw [MvPolynomial.aeval_X]
      cases i with
      | inl x => exact hx x
      | inr i => exact hd i
  let φ := (Q.comp (algebraMap (MvPolynomial (X ⊕ I) k) ringC)).codRestrict F hmem
  exact RelativeHeight.closed hb (isAlgebraic_of_etale Q φ (RingHom.ext fun _ => rfl) (w j))

end SectionConjecture.LogBound.LocalSplitting.Receiver.PairPatch
