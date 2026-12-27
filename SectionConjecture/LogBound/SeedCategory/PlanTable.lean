import SectionConjecture.LogBound.JointPlan.Centres.TableSteps
import SectionConjecture.LogBound.SeedCategory.JointColumns

/-!
# The marked arrows and the active table at one lift

For #2721, the active equality in (P-b) of StandardTree. At the original root all Laurent
operations in the plan have already taken place. The remaining de Rham map in the finite
column comparison is the identity. The change to the table basis acts in Betti coordinates
after the period matrix. The coordinate lift used for all marked arrows works at every
retained centre matching a pick.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open SectionConjecture.LogBound.SeedCategory.Pivot
open SectionConjecture.LogBound.Active.Stage (test)
open SectionConjecture.LogBound.JointPlan.Centres.TableTapes
open SectionConjecture.LogBound.ScalarCopy (Labels)
open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems.FormalFlags
open FlagInterpolation (Tape push)
open scoped LaurentSeries

variable {R P ι : Type} [CommRing R] [Tangent.Current] {n : FI}
  {φ : P → R →+* ℂ} {B : P → PointComparison n} {F : FlagFamily R n}

/-- A chart at every input gives a descending flag at the root. Images and inverse images
preserve this assertion without any rank conditions on the matrices after evaluation. -/
theorem Plan.antitone (d : Plan φ n B F) (h : ∀ s ∈ d.inputs, s.seed.OnChart)
    {K : Type} [Field K] (ψ : R →+* K) : Antitone (F K ψ) := by
  induction d with
  | fuel s =>
    obtain ⟨A, e, eq⟩ := s.seed.ordinary (h s (List.mem_singleton_self s))
    rw [eq ψ]
    rintro i j hij _ ⟨v, hv, rfl⟩
    exact ⟨v, fun a ha => hv a (lt_of_lt_of_le ha hij), rfl⟩
  | plus a b ha hb =>
    change ∀ s ∈ a.inputs ++ b.inputs, _ at h
    have u := ha (fun s hs => h s (List.mem_append_left _ hs))
    have v := hb (fun s hs => h s (List.mem_append_right _ hs))
    exact fun _ _ hij _ hw => ⟨u hij hw.1, v hij hw.2⟩
  | map _ _ _ _ ih => exact fun _ _ hij => Submodule.map_mono (ih h hij)
  | comap _ _ _ _ ih => exact fun _ _ hij => Submodule.comap_mono (ih h hij)

omit [Tangent.Current] in
private theorem root_id {K : Type} [Field K] (ψ : R →+* K) (Y : ModuleFlag K⸨X⸩ n) :
    ModuleFlag.map (castL ((1 : Matrix n n R).map ψ)) Y = Y := by
  rw [Matrix.map_one ψ ψ.map_zero ψ.map_one, castL,
    Matrix.map_one _ (map_zero _) (map_one _), ModuleFlag.map_one_mat]

omit [Tangent.Current] in
/-- The relabelling used to externalize columns is precisely the basis map used by
`Stage.matches` at the root. -/
theorem relabel_eq_map {I J K : Type} [Fintype I] [Field K] (e : I ≃ J)
    (G : ModuleFlag K I) : relabel e G = G.map (MatrixApprox.basisMap K e) := by
  have eq : LinearMap.funLeft K K e.symm = (MatrixApprox.basisMap K e).mulVecLin :=
    LinearMap.ext fun v => (basisMap_mulVec_equiv e v).symm
  unfold relabel ModuleFlag.map
  rw [eq]

/-- The lift reading the marked entries also identifies the specialized root with the
active table at every matching retained lift. The order of the labels and the pick
may be chosen after the coefficient homomorphism. -/
theorem Plan.lift_active [Finite ι] [IsNoetherianRing R] (d : Plan φ n B F)
    (h : ∀ s ∈ d.inputs, s.seed.OnChart)
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π)
    (η : ℕ → R →+* ℂ) (retained : Set ℕ) (b : Matrix n n ℂ)
    (period : ℕ → Matrix n n ℂ) (eA : ℕ → Tape ℂ n)
    (htab : ∀ l ∈ retained, eA l = push (b * period l) (F ℂ (η l)).sp) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [AutWorld M] [Fintype (Labels.columns n).E]
      {S : Transport.Scale} [Nonempty S.Pick] (mark : S.Pick → ★ P) (x : ι → S.K),
      (∀ p j, S.twist p (x j) = ☆(φ ⬡(mark p) (π (MvPolynomial.X j)))) →
      ∃ ψ : R →+* S.K, (∀ j, ψ (π (MvPolynomial.X j)) = x j) ∧
        (Stage.mk ψ mark).entries d ∧
        ∀ (i : ★ ℕ) (p : S.Pick), test retained i →
        (∀ j, S.twist p (x j) = ✧(η i (π (MvPolynomial.X j)))) →
        ∀ e : n.α ≃ (Labels.columns n).E, (∀ z, ☆(⬡(e z) = z)) →
        push (asMat ℂ (Labels.columns n).E (Labels.columns n).E ✧b *
          asMat ℂ (Labels.columns n).E (Labels.columns n).E ✧(period i))
          (((F S.K ψ).map (MatrixApprox.basisMap S.K⸨X⸩ e)).sp.vecScale (S.twist p)) =
            asFlt ℂ (Labels.columns n).E ✧(eA i) := by
  obtain ⟨steps, cols⟩ := d.columns h
  have anti (l : ℕ) : Antitone (F ℂ (η l)).sp := by
    rintro i j hij _ ⟨w, hw, rfl⟩
    exact ⟨w, d.antitone h (η l) hij hw, rfl⟩
  have table := active_asFlt (Z := n) steps cols π hπ (1 : Matrix n n R) η retained
    (fun l _ => by rw [root_id]; exact anti l) b period eA
    (fun l hl => by rw [root_id]; exact htab l hl)
  refine ((d.lift π hπ).and table).mono ?_
  intro M hm _ _ _ _ _ S _ mark x hx
  obtain ⟨ψ, hψ, read⟩ := hm.1 mark x hx
  refine ⟨ψ, hψ, read, fun i p hi agree e he => ?_⟩
  obtain ⟨θ, hθ, ht⟩ := hm.2 e he i hi (S.twist p) x agree
  have eq : θ = ψ := lift_at_centre_unique π hπ fun j => (hθ j).trans (hψ j).symm
  subst θ
  simpa only [root_id, relabel_eq_map] using ht

omit [Tangent.Current] in
private theorem scale_self {K I : Type} [Field K] (Y : ModuleFlag K I) :
    Y.vecScale (RingHom.id K) = Y :=
  funext fun _ => vecSpan_id _

/-- Direct evaluation at a displaced complex centre. Here the stage
field is the whole enlarged complex field. The point need not be
a marked return, or even algebraic over the field of a return. -/
theorem Plan.displaced_active [Finite ι] [IsNoetherianRing R] (d : Plan φ n B F)
    (h : ∀ s ∈ d.inputs, s.seed.OnChart)
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π)
    (η : ℕ → R →+* ℂ) (retained : Set ℕ) (b : Matrix n n ℂ)
    (period : ℕ → Matrix n n ℂ) (eA : ℕ → Tape ℂ n)
    (htab : ∀ l ∈ retained, eA l = push (b * period l) (F ℂ (η l)).sp) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype (Labels.columns n).E] (i : ★ℕ), test retained i →
      ∃ ψ : R →+* ★ℂ, (∀ j, ψ (π (MvPolynomial.X j)) = ✧(η i (π (MvPolynomial.X j)))) ∧
        (∃ e : n.α ≃ (Labels.columns n).E, ∀ z, ☆(⬡(e z) = z)) ∧
        ∀ e : n.α ≃ (Labels.columns n).E, (∀ z, ☆(⬡(e z) = z)) →
        push (asMat ℂ (Labels.columns n).E (Labels.columns n).E ✧b *
          asMat ℂ (Labels.columns n).E (Labels.columns n).E ✧(period i))
          (relabel e (F (★ℂ) ψ)).sp = asFlt ℂ (Labels.columns n).E ✧(eA i) := by
  obtain ⟨steps, cols⟩ := d.columns h
  have anti (l : ℕ) : Antitone (F ℂ (η l)).sp := by
    rintro i j hij _ ⟨w, hw, rfl⟩
    exact ⟨w, d.antitone h (η l) hij hw, rfl⟩
  have table := active_asFlt (Z := n) steps cols π hπ (1 : Matrix n n R) η retained
    (fun l _ => by rw [root_id]; exact anti l) b period eA
    (fun l hl => by rw [root_id]; exact htab l hl)
  refine (table.and (labels n)).mono ?_
  intro M hm _ _ _ i hi
  obtain ⟨e, he⟩ := hm.2
  let x := fun j => ✧(η i (π (MvPolynomial.X j)))
  obtain ⟨ψ, hψ, _⟩ := hm.1 e he i hi (RingHom.id (★ℂ)) x (fun _ => rfl)
  refine ⟨ψ, hψ, ⟨e, he⟩, fun e' he' => ?_⟩
  obtain ⟨θ, hθ, ht⟩ := hm.1 e' he' i hi (RingHom.id (★ℂ)) x (fun _ => rfl)
  have eq : θ = ψ := lift_at_centre_unique π hπ fun j => (hθ j).trans (hψ j).symm
  subst θ
  simpa only [root_id, scale_self] using ht

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
