import SectionConjecture.LogBound.PlaneAnchor.CentralFamily

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- The node labels and both branch values of one restricted incidence
diagram. The last label represents the tree edge P. C2.5 of #2721,
trperiod, Lemma `lem:gen`. -/
theorem incidence_labels {H J : Hall} {s₀ : H.Mark}
    {S : PlaneSpread H.A (H.loc s₀).toRingHom} {d : ℕ} {W : S.Source d}
    (r : W.Restriction J) (x : J.Pt) :
    let t := J.seat x
    let I := r.I
    let C := fun b i => r.eo i ≫ I.r b
    let b := fun i => r.ea i ≫ I.b
    let k := fun i => r.ea i ≫ I.k
    ∃ E : (((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit) ≃ I.E.pt t,
      (∀ i z, (I.branch z).an t (E i) =
        Sum.elim (I.c.an t) (I.l.an t)
          (planeBranch C b k I.Q I.P I.jQ I.jP z i (SFT.basePt t))) ∧
      ∀ i, PSpace.Rep
        ((PlaneEquation.model W.a).incl ((W.m.hom.an _) (r.z.pt (I.i.an t (E i)))))
        ((x.toRingHom.comp r.p.ψ) ∘ W.ν i) := by
  intro t I C b k
  have bijective_basePt : ∀ {ι X : Type} {g : (Σ _ : ι, (SFT.base (Sp J.A)).pt t) → X},
      Function.Bijective g → Function.Bijective (fun e : ι => g ⟨e, SFT.basePt t⟩) := by
    intro ι X g hg
    refine ⟨fun e e' h => congrArg Sigma.fst (hg.injective h), fun y => ?_⟩
    obtain ⟨⟨e, w⟩, rfl⟩ := hg.surjective y
    exact ⟨e, by rw [Subsingleton.elim w (SFT.basePt t)]⟩
  have an_comp_apply : ∀ {X Y Z : SchFT J.A} (f : X ⟶ Y) (g : Y ⟶ Z) (y : X.pt t),
      (f ≫ g).an t y = g.an t (f.an t y) := by
    intro X Y Z f g y
    rw [SFT.comp_an]
    rfl
  have hP : (SFT.Cart.base (Sp.map r.p.ψ)).Comm r.c I.P S.P := r.links.1
  have hQ : (SFT.Cart.base (Sp.map r.p.ψ)).Comm r.c I.Q S.Q := r.links.2.1
  have hz : r.c.Comm r.z (I.c ≫ I.π) S.φ := r.links.2.2.2.2.1
  have hO : Function.Bijective
      (fun q : Σ _ : S.o, (SFT.base (Sp J.A)).pt t => (r.eo q.1).an t q.2) :=
    r.links.2.2.2.2.2.2.1 t
  have hA : Function.Bijective
      (fun q : Σ _ : S.a, (SFT.base (Sp J.A)).pt t => (r.ea q.1).an t q.2) :=
    r.links.2.2.2.2.2.2.2.1 t
  have hr : ∀ z e, (SFT.Cart.base (Sp.map r.p.ψ)).Comm r.c (r.eo e ≫ I.r z) (S.r z e) :=
    r.links.2.2.2.2.2.2.2.2.1
  have hb : ∀ e, (SFT.Cart.base (Sp.map r.p.ψ)).Comm r.c (r.ea e ≫ I.b) (S.b e) :=
    r.links.2.2.2.2.2.2.2.2.2.1
  have hU : Function.Bijective (fun _ : Unit => SFT.basePt t) :=
    ⟨fun _ _ _ => rfl, fun y => ⟨(), Subsingleton.elim _ _⟩⟩
  let w := SFT.basePt t
  let f : ((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit → I.E.pt t := fun i =>
    Sum.elim (Sum.elim (Sum.elim (fun z : I.O.pt t => I.o.an t z)
      (fun z : I.A.pt t => I.attach.an t z))
      (fun z : (SFT.base (Sp J.A)).pt t => I.eQ.an t z))
      (fun z : (SFT.base (Sp J.A)).pt t => I.eP.an t z)
      (Sum.map (Sum.map (Sum.map (fun e => (r.eo e).an t w) (fun e => (r.ea e).an t w))
        (fun _ => w)) (fun _ => w) i)
  have hf : Function.Bijective f :=
    (I.hE t).bijective.comp
      ((((bijective_basePt hO).sumMap (bijective_basePt hA)).sumMap hU).sumMap hU)
  have h₁ : ∀ i z, (I.branch z).an t (f i) =
      Sum.elim (I.c.an t) (I.l.an t) (planeBranch C b k I.Q I.P I.jQ I.jP z i w) := by
    rintro (((e | e) | u) | u) (_ | _)
    all_goals
      simp only [f, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, planeBranch, C, b, k,
        Bool.false_eq_true, ↓reduceIte, ← an_comp_apply, Category.assoc, I.ho, I.haC, I.haJ,
        I.hQC, I.hQJ, I.hPC, I.hPJ]
  refine ⟨Equiv.ofBijective f hf, h₁, fun i => ?_⟩
  have ht : ((Sp.map r.p.ψ).pt t).toRingHom = x.toRingHom.comp r.p.ψ := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    exact congrArg (fun g => g.comp r.p.ψ) (Sp.toRingHom_pt x.toRingHom)
  have hnode : r.z.pt (I.i.an t (f i)) = planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP i
      ((SFT.Cart.base (Sp.map r.p.ψ)).pt w) := by
    rw [← I.branch_π true, an_comp_apply, h₁]
    rcases i with ((e | e) | u) | u
    · exact (hz.pt _).trans (congrArg (S.φ.pt) ((hr true e).pt w))
    · exact (hz.pt _).trans (congrArg (S.φ.pt) ((hb e).pt w))
    · exact (hz.pt _).trans (congrArg (S.φ.pt) (hQ.pt w))
    · exact (hz.pt _).trans (congrArg (S.φ.pt) (hP.pt w))
  have := W.reps ((Sp.map r.p.ψ).pt t) i ((SFT.Cart.base (Sp.map r.p.ψ)).pt w)
  rw [ht, ← hnode] at this
  exact this

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
