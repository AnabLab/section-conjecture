import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Weights
import SectionConjecture.Standard.TateCohomology

/-!
# Transport of geometric Frobenius purity on Tate modules

An intertwining equivalence preserves the characteristic polynomial. For the
Tate module, the equivalences on points of a Cartesian arrow and on points of
the SAV model give the required intertwining equivalences.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations
open EffectivePlaces (PurePoly)

/-- Conjugate linear endomorphisms have the same polynomial purity. -/
theorem purePoly_charpoly_iff_of_intertwines {k M N : Type*} [Field k] [CharZero k]
    [AddCommGroup M] [Module k M] [Module.Finite k M]
    [AddCommGroup N] [Module k N] [Module.Finite k N]
    (q : ℕ) (w : ℤ) (e : M ≃ₗ[k] N) {f : Module.End k M} {g : Module.End k N}
    (h : ∀ x, e (f x) = g (e x)) : PurePoly q w f.charpoly ↔ PurePoly q w g.charpoly := by
  have he : e.conj f = g := by
    apply LinearMap.ext
    intro y
    change e (f (e.symm y)) = g y
    rw [h, e.apply_symm_apply]
  rw [← he, e.charpoly_conj]

private theorem tateMap_comp_symm {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (ℓ : ℕ) [Fact ℓ.Prime] (e : P ≃+ Q) :
    (Tate.map ℓ e.toAddMonoidHom).comp (Tate.map ℓ e.symm.toAddMonoidHom) = LinearMap.id := by
  rw [← Tate.map_comp, show e.toAddMonoidHom.comp e.symm.toAddMonoidHom = AddMonoidHom.id Q
    from AddMonoidHom.ext fun x => e.apply_symm_apply x, Tate.map_id]

/-- An additive equivalence induces an equivalence on rational Tate modules. -/
noncomputable def tateAddEquiv {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (ℓ : ℕ) [Fact ℓ.Prime] (e : P ≃+ Q) : Tate.V P ℓ ≃ₗ[ℚ_[ℓ]] Tate.V Q ℓ :=
  LinearEquiv.ofLinearMap (Tate.map ℓ e.toAddMonoidHom) (Tate.map ℓ e.symm.toAddMonoidHom)
    (tateMap_comp_symm ℓ e) (tateMap_comp_symm ℓ e.symm)

/-- An intertwining equivalence of point groups transports purity of the rational Tate action. -/
theorem purePoly_tateMap_iff_of_intertwines {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (q : ℕ) (w : ℤ) (ℓ : ℕ) [Fact ℓ.Prime]
    [Module.Finite ℚ_[ℓ] (Tate.V P ℓ)] [Module.Finite ℚ_[ℓ] (Tate.V Q ℓ)]
    (e : P ≃+ Q) {f : P →+ P} {g : Q →+ Q} (h : ∀ x, e (f x) = g (e x)) :
    PurePoly q w (Tate.map ℓ f).charpoly ↔ PurePoly q w (Tate.map ℓ g).charpoly := by
  apply purePoly_charpoly_iff_of_intertwines q w (tateAddEquiv ℓ e)
  intro x
  change Tate.map ℓ e.toAddMonoidHom (Tate.map ℓ f x) =
    Tate.map ℓ g (Tate.map ℓ e.toAddMonoidHom x)
  exact Tate.map_comm ℓ (g := e.toAddMonoidHom) (f' := e.toAddMonoidHom) h x

/-- The purity test is unchanged under a Cartesian arrow of group schemes when the scalar
endomorphism fixes both test points. -/
theorem purePoly_tateMap_cart_iff {S T : Scheme.{0}} {u : T ⟶ S} {G : AGp S} {B : AGp T}
    (a : AGp.Cart u B G) {L : Type} [CommRing L] {x : S.pt L} {y : T.pt L} (hxy : u.pt y = x)
    (σ : L →+* L) (hx : x.map σ = x) (hy : y.map σ = y) (ℓ : ℕ) [Fact ℓ.Prime]
    [Module.Finite ℚ_[ℓ] (Tate.V (B.pt y) ℓ)] [Module.Finite ℚ_[ℓ] (Tate.V (G.pt x) ℓ)]
    (q : ℕ) (w : ℤ) :
    PurePoly q w (Tate.map ℓ (B.map σ hy)).charpoly ↔
      PurePoly q w (Tate.map ℓ (G.map σ hx)).charpoly :=
  purePoly_tateMap_iff_of_intertwines q w ℓ (a.pt hxy) (a.pt_map hxy hxy σ hy hx)

open LogBound.FixedField LogBound.Vertical

/-- The point action on the SAV Tate module and the point action on the Tate module
of its group scheme model have the same characteristic polynomial purity. -/
theorem purePoly_tateMap_model_iff {F K : Type} [Field F] [Field K] [Algebra F K]
    (A : SAV.AbVar F) (σ : Gal(K/F)) (ℓ : ℕ) [Fact ℓ.Prime]
    [Module.Finite ℚ_[ℓ] (V A K ℓ)]
    [Module.Finite ℚ_[ℓ] (Tate.V ((model A).pt (base F K)) ℓ)] (q : ℕ) (w : ℤ) :
    PurePoly q w (linear A K ℓ (A.map σ.toAlgHom)).charpoly ↔
      PurePoly q w (Tate.map ℓ ((model A).map σ.toRingHom (base_map σ.toAlgHom))).charpoly := by
  obtain ⟨e, he⟩ := exists_equivariant_tateEquiv ℓ (points A K).symm
    (fun τ ↦ (model A).map τ.symm.toRingHom (base_map τ.symm.toAlgHom))
    (fun τ ↦ points_symm A τ.symm.toAlgHom)
  exact (purePoly_charpoly_iff_of_intertwines q w e (he σ.symm)).symm

end SectionConjecture.Standard
