import SectionConjecture.LogBound.PlaneAnchor.NormalizationSum
import SectionConjecture.LogBound.PlaneAnchor.IncidenceSpread
import OAI.NumberTheory.Transcendence.Geo.Betti.Projective

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Smoothing
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Betti Analytic

/-- At an arbitrary fibre keep the joining component itself. Its first
Betti group is determined by transport from the distinguished fibre. -/
theorem label_normalization_at {H : Hall} (I : IncidenceSpread H) (s : (Sp H.A).pt ℂ)
    {G : Type} [Fintype G] [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    [Plots (I.C.pt s)] [Plots (I.J.pt s)]
    [CompactSpace (I.C.pt s)] [CompactSpace (I.J.pt s)]
    [ConnectedSpace (I.C.pt s)] [ConnectedSpace (I.J.pt s)]
    (rc : BettiRegular (I.C.pt s)) (rj : BettiRegular (I.J.pt s)) (rz : BettiRegular (I.Z.pt s))
    (dc : PureDim (I.C.pt s) 1) (dj : PureDim (I.J.pt s) 1)
    (e : Option G ≃ I.E.pt s) (node : C(Option G, I.Z.pt s))
    (eq : ∀ i, node i = I.i.an s (e i))
    (curve : ∀ i, (I.branch true).an s (e i) ∈ Set.range (I.c.an s))
    (tree : (I.branch false).an s (e none) ∈ Set.range (I.l.an s)) :
    ∃ n : Normalization node ((I.c ≫ I.π).an s),
      (∀ i, node i ∈ Set.range ((I.c ≫ I.π).an s)) ∧
      node none ∈ Set.range (n.π.comp (n.inc false)) ∧
      (∀ i, ∃ a b : n.N, ∀ y, n.π y = node i → y = a ∨ y = b) ∧
      Nonempty (n.J ≃ₜ I.J.pt s) := by
  have hb (b : Bool) (x : I.E.pt s) : I.π.an s ((I.branch b).an s x) = I.i.an s x := by
    rw [← I.branch_π b, SFT.comp_an, ContinuousMap.comp_apply]
  have hi : Function.Injective (I.i.an s) := (I.i.isClosedEmbedding_pt s).injective
  have hnode : Function.Injective node := fun x y h =>
    e.injective (hi ((eq x).symm.trans (h.trans (eq y))))
  let g : C(Option G × Bool, Option G) := ⟨Prod.fst, continuous_fst⟩
  let a : C(Option G × Bool, I.N.pt s) :=
    ⟨fun r => (I.branch r.2).an s (e r.1), continuous_of_discreteTopology⟩
  have sq : Excises g a node (I.π.an s) := by
    refine ⟨fun w => ?_, hnode, ?_, fun z y h => ?_, fun x hx => ?_⟩
    · change node w.1 = I.π.an s ((I.branch w.2).an s (e w.1))
      rw [hb, eq]
    · rintro ⟨x, b⟩ ⟨x', b'⟩ h
      change (I.branch b).an s (e x) = (I.branch b').an s (e x') at h
      have hx : x = x' := by
        apply e.injective
        apply hi
        rw [← hb b (e x), h, hb]
      subst x'
      obtain ⟨c, -, hc⟩ := I.onNodes s _ _ (hb b (e x))
      rw [hc b rfl, hc b' h.symm]
    · change node z = I.π.an s y at h
      rw [eq] at h
      obtain ⟨c, hc, -⟩ := I.onNodes s (e z) y h.symm
      exact ⟨(z, c), rfl, hc⟩
    · apply I.offNodes s x
      rintro ⟨v, rfl⟩
      exact hx ⟨e.symm v, by rw [eq, e.apply_symm_apply]⟩
  have fac : (I.π.an s).comp (I.c.an s) = (I.c ≫ I.π).an s := (SFT.comp_an _ _ _).symm
  refine ⟨Smoothing.Normalization.ofSum (I.c.an s) (I.l.an s) (I.hN s) rc rj rz dc dj
    (I.π.an s) g a sq fac, fun i => ?_, ?_, fun i => ?_, ⟨Homeomorph.refl _⟩⟩
  · obtain ⟨c0, hc0⟩ := curve i
    refine ⟨c0, ?_⟩
    rw [SFT.comp_an, ContinuousMap.comp_apply, hc0, hb, eq]
  · obtain ⟨l0, hl0⟩ := tree
    refine ⟨l0, ?_⟩
    change I.π.an s (I.l.an s l0) = node none
    rw [hl0, hb, eq]
  · refine ⟨(I.branch true).an s (e i), (I.branch false).an s (e i), fun y hy => ?_⟩
    change I.π.an s y = node i at hy
    rw [eq] at hy
    obtain ⟨c, hc, -⟩ := I.onNodes s (e i) y hy
    cases c
    · exact Or.inr hc.symm
    · exact Or.inl hc.symm

/-- The topological normalization and all its branch tests, with the
given node labels and tree used in projective_marking. C2.5 of #2721,
trperiod, Lemma `lem:gen`. -/
theorem label_normalization {H : Hall} (I : IncidenceSpread H) (s : (Sp H.A).pt ℂ)
    {G : Type} [Fintype G] [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    [Plots (I.C.pt s)] [Plots (I.J.pt s)]
    [CompactSpace (I.C.pt s)] [CompactSpace (I.J.pt s)]
    [ConnectedSpace (I.C.pt s)] [ConnectedSpace (I.J.pt s)]
    (rc : BettiRegular (I.C.pt s)) (rj : BettiRegular (I.J.pt s)) (rz : BettiRegular (I.Z.pt s))
    (dc : PureDim (I.C.pt s) 1) (dj : PureDim (I.J.pt s) 1)
    (e : Option G ≃ I.E.pt s) (node : C(Option G, I.Z.pt s))
    (eq : ∀ i, node i = I.i.an s (e i))
    (curve : ∀ i, (I.branch true).an s (e i) ∈ Set.range (I.c.an s))
    (tree : (I.branch false).an s (e none) ∈ Set.range (I.l.an s))
    (line : I.J.pt s ≃ₜ (PSpace.rel (Fin 2) (Sp H.A)).pt s) :
    ∃ n : Normalization node ((I.c ≫ I.π).an s),
      (∀ i, node i ∈ Set.range ((I.c ≫ I.π).an s)) ∧
      node none ∈ Set.range (n.π.comp (n.inc false)) ∧
      (∀ i, ∃ a b : n.N, ∀ y, n.π y = node i → y = a ∨ y = b) ∧
      Nonempty (n.J ≃ₜ (PSpace.rel (Fin 2) (Sp H.A)).pt s) := by
  obtain ⟨n, meets, root, cells, ⟨j⟩⟩ :=
    I.label_normalization_at s rc rj rz dc dj e node eq curve tree
  exact ⟨n, meets, root, cells, ⟨j.trans line⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
