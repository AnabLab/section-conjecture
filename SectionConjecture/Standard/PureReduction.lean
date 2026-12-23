import Mathlib.AlgebraicGeometry.ValuativeCriterion
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Reduction
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.Arith.Local.Adic

/-!
# Equivariant specialization of rational Tate modules

For a smooth proper group scheme over a valuation ring, comparison with the
generic fibre uses the valuative criterion and comparison with the special
fibre uses unique lifting of prime-to-residue-characteristic division points.
-/

namespace SectionConjecture.Standard

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD

section Valuation

variable {S : Scheme.{0}} (G : AGp S) {K Ω : Type} [Field K] [Field Ω]
    (W : ValuationSubring K) (s : S.pt W) (r : W →+* Ω)

/-- Restriction to the fraction field is a bijection on points of a proper group scheme
over a specified valuation-ring point of the base. -/
theorem bijective_map_generic [IsProper G.alg.π] :
    Function.Bijective (G.map (algebraMap W K) (s := s) rfl) := by
  have hp : ValuativeCriterion G.alg.π := by
    have h : IsProper G.alg.π := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  let f := G.map (algebraMap W K) (s := s) rfl
  let sq (y : G.pt (s.map (algebraMap W K))) : ValuativeCommSq G.alg.π :=
    { R := W
      K := K
      i₁ := y.val.hom
      i₂ := s.hom
      commSq := ⟨congrArg Scheme.pt.hom y.property⟩ }
  let lift (x : G.pt s) (y : G.pt (s.map (algebraMap W K))) (h : f x = y) :
      (sq y).commSq.LiftStruct :=
    { l := x.val.hom
      fac_left := congrArg (fun z : G.pt (s.map (algebraMap W K)) ↦ z.val.hom) h
      fac_right := congrArg Scheme.pt.hom x.property }
  constructor
  · intro x y h
    have hxy : lift x (f y) h = lift y (f y) rfl := (hp.uniqueness (sq (f y))).elim _ _
    exact AGp.pt.ext (Scheme.pt.ext (congrArg (fun z : (sq (f y)).commSq.LiftStruct ↦ z.l) hxy))
  · intro y
    obtain ⟨l, h₁, h₂⟩ := (hp.existence (sq y)).exists_lift
    exact ⟨G.mkPt ⟨l⟩ (Scheme.pt.ext h₂), AGp.pt.ext (Scheme.pt.ext h₁)⟩

/-- The extension of a generic point over the valuation ring is uniquely determined
and identifies the two point groups. -/
def pointGenericEquiv [IsProper G.alg.π] :
    G.pt s ≃+ G.pt (s.map (algebraMap W K)) :=
  AddEquiv.ofBijective (G.map (algebraMap W K) (s := s) rfl) (bijective_map_generic G W s)

/-- On prime-to-residue-characteristic rational Tate modules, reduction is bijective.
The invertibility of the prime is required over the valuation ring. -/
theorem bijective_tateMap_residue [Smooth G.alg.π] [HenselianLocalRing W] [IsAlgClosed Ω]
    (hr : Function.Surjective r) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W)) :
    Function.Bijective (Tate.map ℓ (G.map r (s := s) rfl)) := by
  let B := G.baseChange s.hom
  let b := G.cart s.hom
  let v := Sp.pt (RingHom.id W)
  have hv : s.hom.pt v = s := Scheme.pt.pt_hom_id _
  have hv' : s.hom.pt (v.map r) = s.map r := (Scheme.pt.pt_map ..).trans
    (congrArg (fun z : S.pt W ↦ z.map r) hv)
  have : Smooth B.alg.π := MorphismProperty.of_isPullback (P := @Smooth) b.alg.pb inferInstance
  have hunit : IsUnit (ℓ : Γ(Sp W, ⊤)) := by
    have h := hℓ.map ((Scheme.ΓSpecIso (.of W)).inv).hom
    rwa [map_natCast] at h
  have hB := LocalPoly.reduction (G := B) (s := v) (ℓ := ℓ) hunit r hr rfl
  let e := b.pt hv
  let e' := b.pt hv'
  have he := Tate.map_bijective ℓ (f := e.toAddMonoidHom) e.bijective
  have he' := Tate.map_bijective ℓ (f := e'.toAddMonoidHom) e'.bijective
  have h :
      (Tate.map ℓ e'.toAddMonoidHom) ∘ (Tate.map ℓ (B.map r (s := v) rfl)) =
      (Tate.map ℓ (G.map r (s := s) rfl)) ∘ (Tate.map ℓ e.toAddMonoidHom) := by
    funext x
    exact Tate.map_comm ℓ (b.pt_map hv hv' r rfl rfl) x
  exact (Function.Bijective.of_comp_iff _ he).mp (h ▸ he'.comp hB)

/-- The rational Tate comparison from the generic to the special fibre. -/
def tateReductionEquiv [IsProper G.alg.π] [Smooth G.alg.π] [HenselianLocalRing W]
    [IsAlgClosed Ω] (hr : Function.Surjective r) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W)) :
    Tate.V (G.pt (s.map (algebraMap W K))) ℓ ≃ₗ[ℚ_[ℓ]] Tate.V (G.pt (s.map r)) ℓ :=
  (LinearEquiv.ofBijective (Tate.map ℓ (G.map (algebraMap W K) (s := s) rfl))
      (Tate.map_bijective ℓ (bijective_map_generic G W s))).symm.trans
    (LinearEquiv.ofBijective (Tate.map ℓ (G.map r (s := s) rfl))
      (bijective_tateMap_residue G W s r hr ℓ hℓ))

/-- The reduction comparison intertwines actions induced by compatible maps on
the valuation ring, fraction field, and residue field. -/
theorem tateReductionEquiv_intertwines [IsProper G.alg.π] [Smooth G.alg.π] [HenselianLocalRing W]
    [IsAlgClosed Ω] (hr : Function.Surjective r) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : W))
    (fW : W →+* W) (fK : K →+* K) (fΩ : Ω →+* Ω)
    (hK : (algebraMap W K).comp fW = fK.comp (algebraMap W K)) (hΩ : r.comp fW = fΩ.comp r)
    (hs : s.map fW = s)
    (hk : (s.map (algebraMap W K)).map fK = s.map (algebraMap W K))
    (ht : (s.map r).map fΩ = s.map r)
    (x : Tate.V (G.pt (s.map (algebraMap W K))) ℓ) :
    tateReductionEquiv G W s r hr ℓ hℓ (Tate.map ℓ (G.map fK hk) x) =
      Tate.map ℓ (G.map fΩ ht) (tateReductionEquiv G W s r hr ℓ hℓ x) := by
  let e := LinearEquiv.ofBijective (Tate.map ℓ (G.map (algebraMap W K) (s := s) rfl))
    (Tate.map_bijective ℓ (bijective_map_generic G W s))
  let e' := LinearEquiv.ofBijective (Tate.map ℓ (G.map r (s := s) rfl))
    (bijective_tateMap_residue G W s r hr ℓ hℓ)
  have h1 (y : Tate.V (G.pt s) ℓ) :
      e (Tate.map ℓ (G.map fW hs) y) = Tate.map ℓ (G.map fK hk) (e y) := by
    refine Tate.map_comm ℓ (fun z ↦ ?_) y
    rw [G.map_map, G.map_map]
    exact DFunLike.congr_fun (G.map_congr hK) z
  have h2 (y : Tate.V (G.pt s) ℓ) :
      e' (Tate.map ℓ (G.map fW hs) y) = Tate.map ℓ (G.map fΩ ht) (e' y) := by
    refine Tate.map_comm ℓ (fun z ↦ ?_) y
    rw [G.map_map, G.map_map]
    exact DFunLike.congr_fun (G.map_congr hΩ) z
  obtain ⟨y, rfl⟩ := e.surjective x
  change e' (e.symm (Tate.map ℓ (G.map fK hk) (e y))) =
    Tate.map ℓ (G.map fΩ ht) (e' (e.symm (e y)))
  rw [← h1, e.symm_apply_apply, e.symm_apply_apply]
  exact h2 y

end Valuation

open Arith.Local IsLocalRing
open scoped OAI.NumberTheory.Transcendence.Arith.Local

/-- A local Galois element acts on the valuation ring of the algebraic closure. -/
def padicIntegerAction (p : ℕ) [Fact p.Prime] (g : GQp p) :
    integers (Qpbar p) →+* integers (Qpbar p) :=
  (MulSemiringAction.toRingEquiv (GQp p) (integers (Qpbar p)) g).toRingHom

/-- The extension of a point over `ℤ_[p]` to the algebraic closure's valuation ring
is fixed by the local Galois action. -/
theorem map_padicIntegerAction_base {S : Scheme.{0}} (p : ℕ) [Fact p.Prime]
    (s : S.pt ℤ_[p]) (g : GQp p) :
    (s.map (algebraMap ℤ_[p] (integers (Qpbar p)))).map (padicIntegerAction p g) =
      s.map (algebraMap ℤ_[p] (integers (Qpbar p))) := by
  let i := algebraMap ℤ_[p] (integers (Qpbar p))
  have hi : (padicIntegerAction p g).comp i = i :=
    RingHom.ext fun x ↦ Subtype.ext (g.commutes (x : ℚ_[p]))
  rw [Scheme.pt.map_map]
  exact congrArg s.map hi

/-- The local Tate comparison for a smooth proper group model. The action on
the special fibre is the residue action of the local Galois element. -/
theorem exists_padic_tateReduction_equiv {S : Scheme.{0}} (G : AGp S)
    [IsProper G.alg.π] [Smooth G.alg.π] (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hℓ : ℓ ≠ p) (s : S.pt (integers (Qpbar p))) :
    let W := integers (Qpbar p)
    let i := algebraMap W (Qpbar p)
    let r := residue W
    ∃ e : Tate.V (G.pt (s.map i)) ℓ ≃ₗ[ℚ_[ℓ]] Tate.V (G.pt (s.map r)) ℓ,
      ∀ (g : GQp p), s.map (padicIntegerAction p g) = s →
        ∃ (hk : (s.map i).map g.toRingHom = s.map i)
          (ht : (s.map r).map (residueAction p g).toRingHom = s.map r),
            ∀ x, e (Tate.map ℓ (G.map g.toRingHom hk) x) =
              Tate.map ℓ (G.map (residueAction p g).toRingHom ht) (e x) := by
  dsimp only
  let W := integers (Qpbar p)
  let i := algebraMap W (Qpbar p)
  let r := residue W
  have hu : IsUnit (ℓ : W) := (isUnit_natCast p (Qpbar p) ℓ).mpr
    (fun h ↦ hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h).symm)
  refine ⟨tateReductionEquiv G W s r (residue_surjective (R := W)) ℓ hu, ?_⟩
  intro g hg
  have hK : i.comp (padicIntegerAction p g) = g.toRingHom.comp i := rfl
  have hΩ : r.comp (padicIntegerAction p g) = (residueAction p g).toRingHom.comp r :=
    RingHom.ext fun x ↦ ResidueField.residue_smul (GQp p) g x
  have hk : (s.map i).map g.toRingHom = s.map i := by
    rw [Scheme.pt.map_map, ← hK, ← Scheme.pt.map_map, hg]
  have ht : (s.map r).map (residueAction p g).toRingHom = s.map r := by
    rw [Scheme.pt.map_map, ← hΩ, ← Scheme.pt.map_map, hg]
  exact ⟨hk, ht, tateReductionEquiv_intertwines G W s r residue_surjective ℓ hu
    (padicIntegerAction p g) g.toRingHom (residueAction p g).toRingHom hK hΩ hg hk ht⟩

end
end SectionConjecture.Standard
