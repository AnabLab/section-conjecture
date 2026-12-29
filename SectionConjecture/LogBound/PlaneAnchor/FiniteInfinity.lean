import SectionConjecture.LogBound.PlaneAnchor.CentralFamily
import SectionConjecture.LogBound.PlaneAnchor.InfinityPoints

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- C2.5 of #2721, trperiod, Lemma `lem:gen`. The polar set to avoid
on the full normalization is finite, before restricting to either component. -/
theorem finite_infinity_normalization {H J : Hall} {s₀ : H.Mark}
    {S : PlaneSpread H.A (H.loc s₀).toRingHom} {d : ℕ} {W : S.Source d}
    (r : W.Restriction J) (x : J.Pt) :
    Set.Finite {y : r.I.N.pt (J.seat x) |
      ¬PSpace.InChart ((model W.a).incl ((W.m.hom.an _)
        (r.z.pt (r.I.π.an (J.seat x) y)))) 1} := by
  set s := J.seat x
  set u := (Sp.map r.p.ψ).pt s
  set b : Terms d → ℂ := u.toRingHom ∘ W.a
  have hs : MvPolynomial.eval ![1, 0, 0] (form b) ≠ 0 := by
    have h := (r.inf.map s.toRingHom).ne_zero
    rw [map_infinityTest, infinityTest] at h
    change MvPolynomial.eval _ (form (((Sp.map r.p.ψ).pt s).toRingHom ∘ W.a)) ≠ 0
    rw [Sp.map_pt, Sp.toRingHom_pt]
    exact left_ne_zero_of_mul h
  have hπ (w : r.I.Z.pt s) : (r.I.π.an s ⁻¹' {w}).Finite := by
    by_cases hw : w ∈ Set.range (r.I.i.an s)
    · obtain ⟨e, rfl⟩ := hw
      refine (Set.finite_range fun b : Bool => (r.I.branch b).an s e).subset fun y hy => ?_
      obtain ⟨b, hb, -⟩ := r.I.onNodes s e y hy
      exact ⟨b, hb⟩
    · obtain ⟨y₀, -, hy₀⟩ := r.I.offNodes s w hw
      exact (Set.finite_singleton y₀).subset fun y hy => hy₀ y hy
  let f : r.I.N.pt s → S.Z.pt u := fun y => r.z.pt (r.I.π.an s y)
  have hf (w : S.Z.pt u) : (f ⁻¹' {w}).Finite := by
    change (r.I.π.an s ⁻¹' (r.z.pt ⁻¹' {w})).Finite
    exact (Set.subsingleton_singleton.preimage r.z.pt_bijective.1).finite.preimage'
      fun w _ => hπ w
  let g : S.Z.pt u → (PSpace (Fin 3)).pt ℂ := fun z => (model W.a).incl ((W.m.hom.an u) z)
  have hl : Function.LeftInverse (W.m.inv.an u) (W.m.hom.an u) := fun z => by
    rw [← ContinuousMap.comp_apply, ← SFT.comp_an, Iso.hom_inv_id, SFT.id_an,
      ContinuousMap.id_apply]
  have hg : Function.Injective g := ((model W.a).injective_incl u).comp hl.injective
  have hT := (infinity_points b hs).image (fun x => (model b).incl x)
  refine ((hT.preimage hg.injOn).preimage' fun w _ => hf w).subset fun y hy => ?_
  obtain ⟨i, hi⟩ := PSpace.exists_inChart (g (f y))
  have hmem : g (f y) ∈ (model b).image (Sp.pt (RingHom.id ℂ)) := by
    rw [point_iff b _ hi.rep, Sp.toRingHom_pt]
    change MvPolynomial.eval _ (form (u.toRingHom ∘ W.a)) = 0
    rw [← map_form, MvPolynomial.eval_map]
    exact (point_iff W.a u hi.rep).mp ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ := hmem
  refine ⟨x', fun e => hy ?_, hx'⟩
  change PSpace.InChart (g (f y)) 1
  rw [← hx']
  exact PSpace.inChart_iff.mpr e

/-- C2.5 of #2721, trperiod, Lemma `lem:gen`. The polar set to avoid
on the normalization is finite on every retained fibre. -/
theorem finite_infinity {H J : Hall} {s₀ : H.Mark}
    {S : PlaneSpread H.A (H.loc s₀).toRingHom} {d : ℕ} {W : S.Source d}
    (r : W.Restriction J) (x : J.Pt) :
    Set.Finite {y : r.I.C.pt (J.seat x) |
      ¬PSpace.InChart ((model W.a).incl ((W.m.hom.an _)
        (r.z.pt ((r.I.c ≫ r.I.π).an (J.seat x) y)))) 1} := by
  have inj : Function.Injective (r.I.c.an (J.seat x)) := fun _ _ h =>
    Sum.inl_injective ((r.I.hN (J.seat x)).injective h)
  rw [SFT.comp_an]
  exact (finite_infinity_normalization r x).preimage inj.injOn

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
