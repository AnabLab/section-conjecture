import SectionConjecture.Standard.GoodReductionDescent.Lattice
import SectionConjecture.Standard.GoodReductionDescent.Sections
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.SplitBundle
import OAI.NumberTheory.Transcendence.Geo.Point.Params
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Basic

/-!
# Descending a lattice of sections

Let `Y = X_T` be the base change of a scheme `X` over `k` to the inertia field `T`, and `L` a line
bundle on `X`. A lattice of sections of `L_T` over the valuation ring `R` of `T` which is stable
under the semilinear action of the decomposition group is spanned by sections of `L` over `X`
(`exists_sum_of_stable`).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open scoped TensorProduct

namespace SectionConjecture.Standard.GoodReductionDescent

variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]

section Eval

variable {T : Type} [Field T] [Algebra k T] {X Y : Scheme.{0}} {π : X ⟶ Sp k} {π' : Y ⟶ Sp T}
  {q : Y ⟶ X} (sq : IsPullback q π' π (Sp.map (algebraMap k T))) (L : X.Line)

/-- Coordinates pulled back along a map of spectra. -/
theorem spCoord_comp_map {A B : Type} [CommRing A] [CommRing B] {Y : Scheme.{0}} (p : Y ⟶ Sp B)
    (f : A →+* B) (a : A) : (p ≫ Sp.map f).spCoord a = p.spCoord (f a) := by
  rw [Scheme.Hom.comp_spCoord, Scheme.Hom.spCoord_def, Sp.rawMap_map]
  rfl

include sq in
theorem rawMap_spCoord (a : k) : q.rawMap (π.spCoord a) = π'.spCoord (algebraMap k T a) := by
  rw [← Scheme.Hom.comp_spCoord, sq.w, spCoord_comp_map]

/-- The evaluation `T ⊗ H⁰(X, L) → H⁰(Y, L_T)`. -/
def evalSection : T ⊗[k] S π L →+ Y.Raw :=
  TensorProduct.liftAddHom
    { toFun := fun t ↦ (AddMonoidHom.mulLeft (π'.spCoord t)).comp
        ((q.rawMap : X.Raw →+ Y.Raw).comp S.raw)
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp [add_mul] }
    (fun r t v ↦ by
      change π'.spCoord (r • t) * q.rawMap (S.raw v) = π'.spCoord t * q.rawMap (S.raw (r • v))
      rw [S.raw_smul, map_mul, rawMap_spCoord sq, Algebra.smul_def, map_mul]
      ring)

theorem evalSection_tmul (t : T) (v : S π L) :
    evalSection sq L (t ⊗ₜ v) = π'.spCoord t * q.rawMap (S.raw v) := rfl

theorem evalSection_smul (a : T) (m : T ⊗[k] S π L) :
    evalSection sq L (a • m) = π'.spCoord a * evalSection sq L m := by
  induction m with
  | tmul t v => rw [TensorProduct.smul_tmul', evalSection_tmul, evalSection_tmul, smul_eq_mul,
      map_mul, mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]

end Eval

/-- **Descent of a lattice of sections.** -/
theorem exists_sum_of_stable (W : ValuationSubring Ω)
    [IsDiscreteValuationRing (W.comap (algebraMap k Ω))] {T : IntermediateField k Ω}
    (hTW : T = inertiaField k W) {R : ValuationSubring T} (hR : W.comap (algebraMap T Ω) = R)
    {X Y : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X] {π : X ⟶ Sp k} {π' : Y ⟶ Sp T}
    {q : Y ⟶ X} (sq : IsPullback q π' π (Sp.map (algebraMap k T))) (L : X.Line)
    (β : (T ≃ₐ[k] T) → (Y ⟶ Y)) (hβq : ∀ s, β s ≫ q = q)
    (hβπ : ∀ s, β s ≫ π' = π' ≫ Sp.map (s : T →+* T)) (E : AddSubgroup Y.Raw)
    (hE : ∀ (r : R), ∀ g ∈ E, π'.spCoord (r : T) * g ∈ E)
    (hEβ : ∀ s : T ≃ₐ[k] T, (∀ x, s x ∈ R ↔ x ∈ R) → ∀ g ∈ E, (β s).rawMap g ∈ E)
    (hEabs : ∀ m : X.Raw, L.Reg m → ∃ d : k, d ≠ 0 ∧ q.rawMap (π.spCoord d * m) ∈ E)
    {g : Y.Raw} (hg : (q.lineMap L).Reg g) (hgE : g ∈ E) :
    ∃ (n : ℕ) (a : Fin n → R) (m : Fin n → X.Raw), (∀ i, L.Reg (m i)) ∧
      (∀ i, q.rawMap (m i) ∈ E) ∧ g = ∑ i, π'.spCoord (a i : T) * q.rawMap (m i) := by
  let M : Submodule R (T ⊗[k] S π L) :=
    { carrier := {m | evalSection sq L m ∈ E}
      add_mem' := fun {a b} ha hb ↦ by
        change evalSection sq L (a + b) ∈ E
        rw [map_add]
        exact E.add_mem ha hb
      zero_mem' := by
        change evalSection sq L 0 ∈ E
        rw [map_zero]
        exact E.zero_mem
      smul_mem' := fun c x hx ↦ by
        change evalSection sq L ((c : T) • x) ∈ E
        rw [evalSection_smul]
        exact hE c _ hx }
  have h1 (v : S π L) : evalSection sq L ((1 : T) ⊗ₜ v) = q.rawMap (S.raw v) := by
    rw [evalSection_tmul, map_one, one_mul]
  let Q : Submodule R (T ⊗[k] S π L) :=
    Submodule.span R {x | ∃ v : S π L, x = (1 : T) ⊗ₜ v ∧ (1 : T) ⊗ₜ v ∈ M}
  have hMQ : M ≤ Q := by
    refine le_of_stable W hTW hR M Q ?_ ?_ fun v hv ↦ Submodule.subset_span ⟨v, rfl, hv⟩
    · intro σ hσ s hs m hm
      let s' : T ≃ₐ[k] T := AlgEquiv.ofBijective s (Algebra.IsAlgebraic.algHom_bijective s)
      have hs' (x : T) : s' x ∈ R ↔ x ∈ R := by
        rw [← hR]
        change ((s x : T) : Ω) ∈ W ↔ (x : Ω) ∈ W
        rw [hs]
        exact hσ _
      have key (m : T ⊗[k] S π L) : evalSection sq L (s.toLinearMap.rTensor (S π L) m) =
          (β s').rawMap (evalSection sq L m) := by
        induction m with
        | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
        | tmul t v =>
          rw [LinearMap.rTensor_tmul, evalSection_tmul, evalSection_tmul, map_mul, rawMap_rawMap,
            hβq]
          have h2 : (β s').rawMap (π'.spCoord t) = π'.spCoord (s t) := by
            rw [← Scheme.Hom.comp_spCoord, hβπ, spCoord_comp_map]
            rfl
          rw [h2]
          rfl
      change evalSection sq L _ ∈ E
      rw [key]
      exact hEβ s' hs' _ hm
    · intro v
      obtain ⟨d, hd, h⟩ := hEabs (S.raw v) (S.reg v)
      refine ⟨d, hd, ?_⟩
      change evalSection sq L _ ∈ E
      rwa [h1, S.raw_smul]
  -- write `g` as the value of an element of `M`
  obtain ⟨I, _, m, a, hm, rfl⟩ :=
    OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.section_expansion sq hg
  let x : T ⊗[k] S π L := ∑ i, a i ⊗ₜ S.mk (m i) (hm i)
  have hx : evalSection sq L x = ∑ i, π'.spCoord (a i) * q.rawMap (m i) := by
    rw [map_sum]
    rfl
  have hxQ : x ∈ Q := hMQ (by
    change evalSection sq L x ∈ E
    rwa [hx])
  obtain ⟨n, c, y, hy⟩ := Submodule.mem_span_set'.mp hxQ
  choose v hv hvM using fun i ↦ (y i).2
  refine ⟨n, c, fun i ↦ S.raw (v i), fun i ↦ S.reg _, fun i ↦ ?_, ?_⟩
  · rw [← h1]
    exact hvM i
  · rw [← hx, ← hy, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv i]
    exact (evalSection_smul sq L _ _).trans (by rw [h1])

end SectionConjecture.Standard.GoodReductionDescent
