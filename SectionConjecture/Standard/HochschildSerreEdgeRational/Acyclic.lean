import SectionConjecture.Foundations.ContinuousCoinduction
import SectionConjecture.Standard.CoinducedAcyclic
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Invariants of a coinduced representation

Untwisting `C(G, X)` turns the invariants of the kernel of `G → Q` into the representation
`C(Q, X)` with translation action. This supplies the acyclic term in the dimension shift for
Hochschild–Serre restriction in draft §5.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti Foundations.ContinuousCoinduction

noncomputable section

variable {k G Q : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]

/-- The kernel invariants of `X.coind₁` over `Q` are coinduced from the underlying topological
module of `X`. The isomorphism sends an invariant function `F` to the descent of
`g ↦ X.ρ g⁻¹ (F g)`, with inverse `B ↦ (g ↦ X.ρ g (B (f g)))`. -/
def invQ_coind₁_iso (f : G →ₜ* Q) (hf : Function.Surjective f) (X : TopRep.{0} k G)
    (hX : Continuous fun z : G × X.V ↦ X.ρ z.1 z.2) :
    invQ f hf X.coind₁ ≅ (TopRep.of (ContRepresentation.trivial k Q X.V)).coind₁ := by
  have : CompactSpace Q := hf.compactSpace f.continuous
  let K := (f : G →* Q).ker
  let V := invQ f hf X.coind₁
  let T := TopRep.of (ContRepresentation.trivial k Q X.V)
  let C₀ := T.coind₁
  let t (F : V.V) (g : G) : X.V := X.ρ g⁻¹ ((F : C(G, X.V)) g)
  have tcont : Continuous fun z : V.V × G ↦ t z.1 z.2 :=
    hX.comp (continuous_snd.inv.prodMk (continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have ht (F : V.V) (g h : G) (he : f g = f h) : t F g = t F h := by
    let n : K := ⟨h * g⁻¹, by simp [K, MonoidHom.mem_ker, ← he]⟩
    have hn : (n : G) * g = h := by simp [n]
    have hF := congrArg (fun A : C(G, X.V) ↦ A h) (F.property n)
    change X.ρ n ((F : C(G, X.V)) ((n : G)⁻¹ * h)) = (F : C(G, X.V)) h at hF
    rw [← hn, inv_mul_cancel_left, hn] at hF
    change X.ρ g⁻¹ ((F : C(G, X.V)) g) = X.ρ h⁻¹ ((F : C(G, X.V)) h)
    have e : h⁻¹ * (n : G) = g⁻¹ := by simp [n]
    rw [← hF, ← mul_apply_eq_comp, ← map_mul, e]
  let d (F : V.V) (q : Q) : X.V := t F (Function.surjInv hf q)
  have hd (F : V.V) (g : G) : d F (f g) = t F g := ht F _ _ (Function.surjInv_eq hf (f g))
  have hq : IsOpenQuotientMap f := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (f.continuous.isClosedMap.isQuotientMap f.continuous hf)
  have hdc : Continuous fun z : V.V × Q ↦ d z.1 z.2 := by
    apply ((IsOpenQuotientMap.id (X := V.V)).prodMap hq).isQuotientMap.continuous_iff.mpr
    change Continuous fun z : V.V × G ↦ d z.1 (f z.2)
    simp only [hd]
    exact tcont
  let P (F : V.V) : C(Q, X.V) := ⟨d F, hdc.comp (continuous_const.prodMk continuous_id)⟩
  have hP (F : V.V) (g : G) : P F (f g) = t F g := hd F g
  let push : V ⟶ C₀ := TopRep.ofHom
    { toFun := P
      map_add' F F' := by
        ext q
        obtain ⟨g, rfl⟩ := hf q
        rw [ContinuousMap.add_apply, hP, hP, hP]
        exact map_add (X.ρ g⁻¹) _ _
      map_smul' a F := by
        ext q
        obtain ⟨g, rfl⟩ := hf q
        rw [ContinuousMap.smul_apply, hP, hP]
        exact map_smul (X.ρ g⁻¹) a _
      cont := ContinuousMap.continuous_of_continuous_uncurry P hdc
      isIntertwining' q := by
        obtain ⟨g, rfl⟩ := hf q
        ext F q
        obtain ⟨h, rfl⟩ := hf q
        change P ((invRep f hf X.coind₁) (f g) F) (f h) = P F ((f g)⁻¹ * f h)
        rw [← map_inv f, ← map_mul f, hP, hP]
        change X.ρ h⁻¹ (((invRep f hf X.coind₁ (f g) F : V.V) : C(G, X.V)) h) =
          X.ρ (g⁻¹ * h)⁻¹ ((F : C(G, X.V)) (g⁻¹ * h))
        rw [invRep_apply, ContRepresentation.coind₁_apply_apply, ← mul_apply_eq_comp, ← map_mul,
          mul_inv_rev, inv_inv] }
  let U (B : C(Q, X.V)) : C(G, X.V) :=
    ⟨fun g ↦ X.ρ g (B (f g)), hX.comp (continuous_id.prodMk (B.continuous.comp f.continuous))⟩
  have hU (B : C(Q, X.V)) : U B ∈ (X.coind₁.ρ.restrict K.subtype).invariants := by
    intro n
    ext g
    have hn : f n = 1 := n.2
    change X.ρ n (X.ρ ((n : G)⁻¹ * g) (B (f ((n : G)⁻¹ * g)))) = X.ρ g (B (f g))
    rw [map_mul f, map_inv f, hn, inv_one, one_mul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  let pull : C₀ ⟶ V := TopRep.ofHom
    { toFun := fun B ↦ ⟨U B, hU B⟩
      map_add' B B' := by
        apply Subtype.ext
        ext g
        exact map_add (X.ρ g) _ _
      map_smul' a B := by
        apply Subtype.ext
        ext g
        exact map_smul (X.ρ g) a _
      cont := (ContinuousMap.continuous_of_continuous_uncurry U
        (hX.comp (continuous_snd.prodMk
          (continuous_eval.comp (continuous_fst.prodMk
            (f.continuous.comp continuous_snd)))))).subtype_mk _
      isIntertwining' q := by
        obtain ⟨g, rfl⟩ := hf q
        ext B h
        change X.ρ h (B ((f g)⁻¹ * f h)) =
          ((invRep f hf X.coind₁ (f g) ⟨U B, hU B⟩ : V.V) : C(G, X.V)) h
        rw [invRep_apply, ContRepresentation.coind₁_apply_apply]
        change X.ρ h (B ((f g)⁻¹ * f h)) = X.ρ g (X.ρ (g⁻¹ * h) (B (f (g⁻¹ * h))))
        rw [← map_inv f, ← map_mul f, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] }
  refine ⟨push, pull, ?_, ?_⟩
  · ext F g
    change X.ρ g (P F (f g)) = (F : C(G, X.V)) g
    rw [hP]
    change X.ρ g (X.ρ g⁻¹ ((F : C(G, X.V)) g)) = _
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  · ext B q
    obtain ⟨g, rfl⟩ := hf q
    change P ⟨U B, hU B⟩ (f g) = B (f g)
    rw [hP]
    change X.ρ g⁻¹ (X.ρ g (B (f g))) = _
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- The kernel invariants of the coinduced representation have zero second cohomology over the
quotient, as required by the Hochschild–Serre dimension shift in draft §5. -/
theorem subsingleton_two_invQ_coind₁ [CompactSpace Q] [TotallyDisconnectedSpace Q]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (p : ℕ) [Fact p.Prime]
    (M : TopRep.{0} ℚ_[p] G) (hM : Continuous fun z : G × M.V ↦ M.ρ z.1 z.2) :
    Subsingleton (continuousCohomology 2 (invQ f hf M.coind₁)) := by
  let T := TopRep.of (ContRepresentation.trivial ℚ_[p] Q M.V)
  have hT : Continuous fun z : Q × T.V ↦ T.ρ z.1 z.2 := continuous_snd
  have hzero : Subsingleton (continuousCohomology 2 T.coind₁) :=
    subsingleton_continuousCohomology_res_coind₁ (ContinuousMonoidHom.id Q)
      Function.injective_id T hT 1
  let e := (TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℚ_[p] Q 2).mapIso
    (invQ_coind₁_iso f hf M hM)
  exact ⟨fun a b ↦ e.toContinuousLinearEquiv.injective (hzero.elim _ _)⟩

end
end SectionConjecture.Standard
