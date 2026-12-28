import SectionConjecture.LogBound.JointPlan.Centres.ColdQuotient
import SectionConjecture.LogBound.NominatedFrames.Readings

/-!
# Reset at a marked lift of the restricted diagram

Trmark 7–31 and 188–220. Use the raw change of basis on the entire
moving input and the two path changes on the two quotient outputs.
The comparison is on the original columns, before losing the kernel.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.IntegralCut

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open MarkedWires Restriction NominatedFrames PadicSchanuel
open scoped Alphabet

variable {W : FI} {h d R : ℕ} {V : Type} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (e : (W.α → ℤ) →ₗ[ℤ] V)
    (f : (W.α → ℤ) →ₗ[ℤ] (Request h d ⊕ Coeff h d R → ℤ))
    (p : (withCold e f).restriction.Basis) (K : Region)
    (I X O : FI) (F : ShortTranslations.Frame h K.len)

local notation "T" => Request h d ⊕ Coeff h d R
local notation "ing" => p.ingress K I X O F

local notation "sys" => systems (FI.of (W.α ⊕ T)) h d R I X O

variable {S : Polylogarithm.Shape} {A L : Type} [AddCommGroup A] [Field L]
    {Y : A} {y : S.Q → Lˣ} {J : Type} (E : Coeff h d R ≃ J × S.Pin)
    {g : ℕ} (t : S.Y ≃ Fin g)

/-- The formal readings identify the whole saturated input, both
output blocks and the change of coordinates between them. -/
theorem reset_at {Z : Systems} (D : Ingress Z K h d) (r a : NominatedFrames.Chart Z K h S Y y)
    (E₁ : Z.duplicate.α ≃ J × S.Pin) (M : Ingress Z K h d)
    (hm : NominatedFrames.Reads E₁ D r a t M) (u : D.allowed) :
    ∃ v : M.allowed, a.raw r v.val = u.val ∧
      ((r.frame a).act d).symm (M.poly v) = D.poly u ∧
      (TorusActions.copies S E₁ r.torus a.torus).symm (M.coeff v) = D.coeff u := by
  have hM := NominatedFrames.determined E₁ D r a t M hm
  subst M
  let v := (pull D r a).symm u
  have hv : pull D r a v = u := AddEquiv.apply_symm_apply _ _
  refine ⟨v, congrArg Subtype.val hv, ?_, ?_⟩
  · exact (((r.frame a).act d).symm_apply_apply (D.poly (pull D r a v))).trans
      (congrArg D.poly hv)
  · exact ((TorusActions.copies S E₁ r.torus a.torus).symm_apply_apply
      (D.coeff (pull D r a v))).trans (congrArg D.coeff hv)

/-- On an arbitrary marking satisfying the two formal polynomial
identities, undo the marking on both outputs. The same original
input works on every marking at this lift. -/
theorem cold_reset (r a : NominatedFrames.Chart sys K h S Y y)
    (M : Ingress sys K h d) (hm :
    NominatedFrames.Reads (Z := sys) (L := L) (S := S) (Y := Y) (y := y) E (ing) r a t M)
    (x : e.ker) (y₀ : T → ℤ) :
    let z := f x.val + y₀
    ∃ v : M.allowed,
      a.raw r v.val = reduce K (Sum.elim x.val y₀) ∧
      ((r.frame a).act d).symm (M.poly v) =
        Basis.polynomial K F d (fun j => (z (.inl j) : Word K)) ∧
      (TorusActions.copies (K := L) (y := y) S E r.torus a.torus).symm (M.coeff v) =
        (fun j => (z (.inr j) : Word K)) := by
  intro z
  have hu := (cold_allowed e f p K I X O F (reduce K (Sum.elim x.val y₀))).mpr ⟨x, y₀, rfl⟩
  obtain ⟨v, hp, hc, hd⟩ := reset_at K t (ing) r a E M hm ⟨_, hu⟩
  obtain ⟨h₁, h₂, -⟩ := cold_reads e f p K I X O F x y₀ hu
  exact ⟨v, hp, hc.trans h₁, hd.trans h₂⟩

/-- At an arbitrary marking the erased subspace pulls back to the
same graph of the negative cleared map. -/
theorem cold_erased (r a : NominatedFrames.Chart sys K h S Y y)
    (M : Ingress sys K h d) (hm :
    NominatedFrames.Reads (Z := sys) (L := L) (S := S) (Y := Y) (y := y) E (ing) r a t M)
    (v : M.allowed) :
    M.poly v = 0 ∧ M.coeff v = 0 ↔
      ∃ x : e.ker, reduce K (Sum.elim x.val (-f x.val)) = a.raw r v.val := by
  have hM := NominatedFrames.determined (Z := sys) E (ing) r a t M hm
  subst M
  let b := (r.frame a).act d
  let c := TorusActions.copies (K := L) (y := y) S E r.torus a.torus
  change b ((ing).poly (pull (ing) r a v)) = 0 ∧ c ((ing).coeff (pull (ing) r a v)) = 0 ↔ _
  rw [map_eq_zero_iff _ b.injective, map_eq_zero_iff _ c.injective]
  exact cold_ker e f p K I X O F _

end SectionConjecture.LogBound.JointPlan.Centres.IntegralCut
