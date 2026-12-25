import OAI.NumberTheory.Transcendence.Geo.An.Coprod
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Proofs.JointPeriods
import SectionConjecture.Standard.GeometricPi1.GaloisClosure
import SectionConjecture.Standard.GeometricPi1.LoopTorsor
import SectionConjecture.Standard.GeometricPi1.UnramifiedQuotient

/-!
# Unramified quotients and the topological fundamental group

Let `X` be a smooth projective curve over a countable algebraically closed field `k ⊆ ℂ`, with
function field `L`. By the Riemann existence theorem the finite groups `Q` that occur as Galois
groups of unramified extensions of `L` are the finite quotients of the fundamental group of the
compact Riemann surface `X(ℂ)` (`isUnramifiedQuotient_iff_fundamentalGroup`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open scoped Pointwise
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
  OAI.NumberTheory.Transcendence.Curves

namespace SectionConjecture.Standard.GeometricPi1

variable {k : Type} [Field k]

/-- A smooth projective curve as a separated scheme of finite type. -/
def sft (X : SmoothProjCurve k) : SFT (Sp k) :=
  have : IsSFT X.toOver.hom := {}
  ⟨X.toOver.left, X.toOver.hom⟩

/-- A morphism of curves as a morphism of separated schemes of finite type. -/
def sftMap {X Y : SmoothProjCurve k} (f : X.toOver ⟶ Y.toOver) : sft X ⟶ sft Y :=
  ⟨f.left, Over.w f⟩

variable {X Y Z : SmoothProjCurve k}

theorem sftMap_comp (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver) :
    sftMap (f ≫ g) = sftMap f ≫ sftMap g := rfl

theorem sftMap_id : sftMap (𝟙 X.toOver) = 𝟙 (sft X) := rfl

instance : Smooth (sft X).π := X.smooth
instance : IsProper (sft X).π := X.proper

theorem connectedSpace_sft : ConnectedSpace (sft X).X := by
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  exact inferInstanceAs (ConnectedSpace X.toOver.left)

instance : Connectivity := Connectivity.assembled

theorem finCovering_pt {V W : SFT (Sp k)} (f : V ⟶ W) [IsFinite f.hom] [Etale f.hom]
    (s : (Sp k).pt ℂ) : FinCovering (f.pt : V.pt s → W.pt s) :=
  .of_proper (f.hom.isProperMap_an f.over) (f.hom.isLocalHomeomorph_an f.over)

instance [IsAlgClosed k] (s : (Sp k).pt ℂ) : PathConnectedSpace ((sft X).pt s) := by
  have := (Connectivity.conn_iff (sft X) s).mpr connectedSpace_sft
  have := CManifold.slc ((sft X).pt s)
  exact .of_locallyPathConnectedSpace

variable [IsAlgClosed k] [CharZero k] {L : Type} [Field L] [Algebra k L]

omit [IsAlgClosed k] [CharZero k] in
/-- If `∐_g P → P ×_X P` is an isomorphism, then `G` acts simply transitively on the complex
points of the fibres of `P → X`. -/
theorem torsor_pt {P X : Scheme.{0}} (r : P ⟶ X) {G : Type} (a : G → (P ⟶ P))
    (ha : ∀ g, a g ≫ r = r)
    [IsIso (Sigma.desc fun g ↦ pullback.lift (a g) (𝟙 _) (by rw [ha g, Category.id_comp]) :
      (∐ fun _ : G ↦ P) ⟶ pullback r r)] :
    (∀ g h (e : P.pt ℂ), (a g).pt e = (a h).pt e → g = h) ∧
      ∀ e e' : P.pt ℂ, r.pt e = r.pt e' → ∃ g, (a g).pt e = e' := by
  set φ := (Sigma.desc fun g ↦ pullback.lift (a g) (𝟙 _) (by rw [ha g, Category.id_comp]) :
      (∐ fun _ : G ↦ P) ⟶ pullback r r)
  have hφ (g : G) (e : P.pt ℂ) : φ.pt ((Sigma.ι (fun _ : G ↦ P) g).pt e) =
      (pullback.lift (a g) (𝟙 _) (by rw [ha g, Category.id_comp]) : P ⟶ pullback r r).pt e := by
    rw [← Scheme.pt.pt_comp, Sigma.ι_comp_desc]
  have h1 (g : G) (e : P.pt ℂ) : (pullback.fst r r).pt
      (φ.pt ((Sigma.ι (fun _ : G ↦ P) g).pt e)) = (a g).pt e := by
    rw [hφ, ← Scheme.pt.pt_comp, pullback.lift_fst]
  have h2 (g : G) (e : P.pt ℂ) : (pullback.snd r r).pt
      (φ.pt ((Sigma.ι (fun _ : G ↦ P) g).pt e)) = e := by
    rw [hφ, ← Scheme.pt.pt_comp, pullback.lift_snd, Scheme.pt.pt_id]
  have hext (u v : (pullback r r).pt ℂ) (h : (pullback.fst r r).pt u = (pullback.fst r r).pt v)
      (h' : (pullback.snd r r).pt u = (pullback.snd r r).pt v) : u = v :=
    Scheme.pt.ext (pullback.hom_ext (congrArg Scheme.pt.hom h) (congrArg Scheme.pt.hom h'))
  refine ⟨fun g h e he ↦ ?_, fun e e' he ↦ ?_⟩
  · have h3 := φ.pt_injective (hext _ _ ((h1 g e).trans (he.trans (h1 h e).symm))
      ((h2 g e).trans (h2 h e).symm))
    have h4 := congrArg Scheme.pt.support h3
    rw [Scheme.pt.support_pt, Scheme.pt.support_pt] at h4
    exact (Sigma.mk.inj_iff.mp ((sigmaι_eq_iff _ _ _ _ _).mp h4)).1
  · obtain ⟨u, hu⟩ := (Scheme.Hom.pt_bijective φ).2
      ((IsPullback.of_hasPullback r r).ptLift e' e he.symm)
    obtain ⟨g, z, rfl⟩ := (sigmaOpenCover fun _ : G ↦ P).exists_pt u
    change G at g
    change P.pt ℂ at z
    change φ.pt ((Sigma.ι (fun _ : G ↦ P) g).pt z) = _ at hu
    have h3 := congrArg (pullback.snd r r).pt hu
    rw [h2, IsPullback.ptLift_snd] at h3
    have h4 := congrArg (pullback.fst r r).pt hu
    rw [h1, IsPullback.ptLift_fst, h3] at h4
    exact ⟨g, h4⟩

/-- The fibres of a covering with nonempty total space over a path connected space are nonempty. -/
theorem nonempty_fiber {M E : Type} [TopologicalSpace M] [TopologicalSpace E] {q : E → M}
    (hq : IsCoveringMap q) [PathConnectedSpace M] [Nonempty E] (x : M) :
    Nonempty (Pfiber q x) :=
  ⟨hq.monodromy (ProPath.route (PathConnectedSpace.joined (q (Classical.arbitrary E)) x))
    ⟨Classical.arbitrary E, rfl⟩⟩

/-- The surjection from the fundamental group to the Galois group of an unramified extension. -/
theorem exists_hom_galois (X : SmoothProjCurve k) (ηX : SAV.spec k L ⟶ X.toOver)
    (hηX : Flat ηX.left ∧ Mono ηX.left) {N : Type} [Field N] [Algebra k N] [Algebra L N]
    [IsScalarTower k L N] [FiniteDimensional L N] [IsGalois L N]
    (P : SmoothProjCurve k) (ηP : SAV.spec k N ⟶ P.toOver) (hηP : Flat ηP.left ∧ Mono ηP.left)
    (r : P.toOver ⟶ X.toOver)
    (hr : ηP ≫ r = SAV.specMap (IsScalarTower.toAlgHom k L N) ≫ ηX)
    (hfree : ∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : k, algebraMap k N c ∈ V) →
      ∀ g : Gal(N/L), g • V = V → g = 1) (s : (Sp k).pt ℂ) (x : (sft X).pt s) :
    ∃ φ : FundamentalGroup ((sft X).pt s) x →* Gal(N/L), Surjective φ ∧
      ∀ (Y : SFT (Sp k)) (p : Y ⟶ sft X) (q : sft P ⟶ Y) (hp : IsCoveringMap (p.pt (s := s))),
        q ≫ p = sftMap r → PathConnectedSpace (Y.pt s) →
          ∀ γ : FundamentalGroup ((sft X).pt s) x, φ γ = 1 →
            ∀ u : Pfiber (p.pt (s := s)) x, hp.monodromy γ u = u := by
  obtain ⟨hfin, het⟩ := isFinite_etale_of_free X P ηX hηX ηP hηP r hr hfree
  obtain ⟨m, hmη, -, hmm, hmr⟩ := exists_galoisAction_model X P ηX hηX ηP hηP r hr
  have hiso := isIso_sigmaDesc_of_galois X P ηX hηX ηP hηP r hr (Equiv.refl Gal(N/L))
    (fun g ↦ (m g).left) (fun g ↦ congr($(hmr g).left)) (fun g ↦ congr($(hmη g).left))
  have : IsFinite (sftMap r).hom := hfin
  have : Etale (sftMap r).hom := het
  have hcov := (finCovering_pt (sftMap r) s).covering
  obtain ⟨e₀⟩ := nonempty_fiber hcov x
  obtain ⟨hinj, htrans⟩ := torsor_pt r.left (fun g ↦ (m g).left) (fun g ↦ congr($(hmr g).left))
  obtain ⟨φ, hφ, h⟩ := exists_hom_of_torsor (P := (sft P).pt s) hcov x e₀
    (fun g ↦ (sftMap (m g)).pt)
    (fun g ↦ (sftMap (m g)).continuous_pt s)
    (fun g e ↦ by change (sftMap (m g) ≫ sftMap r).pt e = _; rw [← sftMap_comp, hmr])
    (fun g h e ↦ by rw [hmm, sftMap_comp, SFT.pt_comp])
    (fun g h e he ↦ hinj g h e.1 (congrArg Subtype.val he))
    (fun e e' he ↦ by
      obtain ⟨g, hg⟩ := htrans e.1 e'.1 (congrArg Subtype.val he)
      exact ⟨g, Subtype.ext hg⟩)
  refine ⟨φ, hφ, fun Y p q hp hqp hY ↦ h _ _ hp q.pt (q.continuous_pt s)
    (fun e ↦ by rw [← SFT.pt_comp, hqp]) hY⟩

/-- **Riemann existence.** The groups of the unramified Galois extensions of the function field of
a curve `X` over a countable algebraically closed field are the finite quotients of the
fundamental group of the Riemann surface `X(ℂ)`. -/
theorem isUnramifiedQuotient_iff_fundamentalGroup [Countable k] (hL : IsCurveFunctionField k L)
    (X : SmoothProjCurve k) (ηX : SAV.spec k L ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (s : (Sp k).pt ℂ) (x : (sft X).pt s) (Q : Type) [Group Q] [Finite Q] :
    IsUnramifiedQuotient k L Q ↔
      ∃ f : FundamentalGroup ((sft X).pt s) x →* Q, Surjective f := by
  constructor
  · rintro ⟨N, _, _, _, _, ⟨e⟩, hfree⟩
    let := Algebra.compHom N (algebraMap k L)
    have : IsScalarTower k L N := .of_algebraMap_eq fun _ ↦ rfl
    have hN : IsCurveFunctionField k N := curve_of_finite_extension_of_isAlgClosed (E := L) hL
    obtain ⟨P, ηP, hηP⟩ := hN.exists_smoothProjCurve
    obtain ⟨r, hr, -⟩ := exists_unique_model_hom P X ηP hηP ηX hηX
      (IsScalarTower.toAlgHom k L N)
    obtain ⟨φ, hφ, -⟩ := exists_hom_galois X ηX hηX P ηP hηP r hr hfree s x
    exact ⟨e.toMonoidHom.comp φ, e.surjective.comp hφ⟩
  · rintro ⟨f, hf⟩
    have := CManifold.slc ((sft X).pt s)
    obtain ⟨E, _, q, hq, _, hker⟩ := exists_covering_of_hom x f hf
    have := connectedSpace_sft (X := X)
    have : FiniteRET := FiniteRET.assembled
    obtain ⟨Y', p', e, _, _, hpe⟩ := FiniteRET.algebraize q hq.covering hq.finite_fiber
    have : ConnectedSpace Y'.X := (Connectivity.conn_iff Y' s).mp
      (e.surjective.connectedSpace e.continuous)
    let p : Over.mk Y'.π ⟶ X.toOver := Over.homMk p'.hom p'.over
    have : IsFinite p.left := ‹IsFinite p'.hom›
    have : Etale p.left := ‹Etale p'.hom›
    have : ConnectedSpace (Over.mk Y'.π).left := ‹ConnectedSpace Y'.X›
    obtain ⟨N, _, _, _, _, _, _, hfree, P, ηP, r, q', hηP, hr, hqp⟩ :=
      exists_galoisClosure hL X ηX hηX _ p
    obtain ⟨φ, hφ, h⟩ := exists_hom_galois X ηX hηX P ηP hηP r hr hfree s x
    let q₁ : sft P ⟶ Y' := ⟨q'.left, Over.w q'⟩
    have hq₁ : q₁ ≫ p' = sftMap r := SFT.Hom.ext congr($(hqp).left)
    have hcov : IsCoveringMap (p'.pt (s := s)) := (finCovering_pt p' s).covering
    have hle : φ.ker ≤ f.ker := by
      intro γ hγ
      have hE : PathConnectedSpace E := by
        have := Covering.locallyPath hq.covering
        exact .of_locallyPathConnectedSpace
      have hconn : PathConnectedSpace (Y'.pt s) := e.surjective.pathConnectedSpace e.continuous
      refine hker γ fun u ↦ ?_
      have h1 := h Y' p' q₁ hcov hq₁ hconn γ hγ
      have hpe' (v : E) : p'.pt (e v) = q v := congrFun hpe v
      have h2 := Covering.map_fiberOver hq.covering hcov e.continuous hpe' γ u
      refine Subtype.ext (e.injective (congrArg Subtype.val (h2.symm.trans (h1 _))))
    refine IsUnramifiedQuotient.of_surjective (Q' := Gal(N/L))
      ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, ⟨MulEquiv.refl _⟩, ?_⟩
      ((QuotientGroup.lift φ.ker f hle).comp
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom) ?_
    · intro V hV hVk
      exact hfree V hV fun c ↦ by
        rw [IsScalarTower.algebraMap_apply k L N]; exact hVk c
    · rw [MonoidHom.coe_comp]
      exact (QuotientGroup.lift_surjective_of_surjective _ _ hf hle).comp (MulEquiv.surjective _)

end SectionConjecture.Standard.GeometricPi1
