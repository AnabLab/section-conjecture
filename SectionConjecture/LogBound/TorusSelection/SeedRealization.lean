import SectionConjecture.LogBound.TorusSelection.SeedPrefix
import SectionConjecture.LogBound.TraceCharts.SeedLines

/-!
# Realization of the seed lines on the translated cover

Doubt 13 (#3672), the hypothesis `good r` of `SeedChart`. Trmark 186–209,
[M] 6264–6275. Each seed of the ordinary diagram carries its integral system on
the total space of an original cage `C₀ t` over its own hall `J₀ t`. The base of
the cage reaches the line chart of the seed by `ψ t : (J₀ t).A →+* T t`, which
carries the holes, the auxiliary section and the cusp of `C₀ t` to those of the
moving line `Q t`; the line coordinate is kept. On the one translated cover `r`
the line of every seed is descended to a finite model (`TraceCharts.SeedLine`),
the base map descends to a morphism of halls `f t`, the descended line is the
pullback of the original cage along `f t`, and the induced morphism of total
spaces is lifted to a pass. The systems pulled along these passes, with frames
chosen anew for the same pullback, are the frames of the seeds on their lines
(`SeedFamily.ofPasses`), the same for all occurrences. The comparison at a cusp
vertex is separate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts
open scoped Polynomial

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {ε : ℝ}

/-- On constants, the moving chart includes into `T` through `f` and `p`. -/
theorem _root_.SectionConjecture.LogBound.MarkedCharts.MovingChart.incl_fieldMap
    {k' E T : Type} [Field k'] [CharZero k'] [CommRing E] [CommRing T] {g : ℕ}
    {f' : MvPolynomial (Fin g) k' →+* E} {A : MarkedCharts.RationalChart f'}
    {p' : E[X] →+* T} {q : T →+* E} (D : MarkedCharts.MovingChart A p' q) (a : A.F) :
    D.incl (D.fieldMap a) = p' (Polynomial.C (f' (MvPolynomial.C (a : k')))) := by
  let := A.param
  change D.incl (algebraMap A.R[X] D.R (Polynomial.C _)) = _
  rw [D.comm, Polynomial.map_C, RingHom.comp_apply, A.incl_algebraMap, MvPolynomial.map_C]
  rfl

/-- A ring map whose values lie in the range of an injective ring map factors through it. -/
private theorem factors_of_range {A R T : Type} [CommRing A] [CommRing R] [CommRing T]
    (u : R →+* T) (hu : Function.Injective u) (v : A →+* T) (h : ∀ x, v x ∈ u.range) :
    ∃ w : A →+* R, u.comp w = v := by
  let eu := RingEquiv.ofBijective u.rangeRestrict
    ⟨fun _ _ he => hu (congrArg Subtype.val he), u.rangeRestrict_surjective⟩
  let j := v.codRestrict u.range h
  refine ⟨eu.symm.toRingHom.comp j, ?_⟩
  exact RingHom.ext fun x => congrArg Subtype.val (eu.apply_symm_apply (j x))

/-- **A hall map into the étale neighbourhood descends to the moving chart.** If finitely many
generators of `J.A` over `J.E` land in the image of the moving chart, and every constant of `J`
is the image of a constant of the chart field (`σ'`), then `ψ` factors through the chart, `J.E`
lies in the chart field inside `ℂ`, and the factored map is the chart field on constants. -/
theorem _root_.SectionConjecture.LogBound.MarkedCharts.MovingChart.exists_descend
    {k' E T : Type} [Field k'] [CharZero k'] [CommRing E] [CommRing T] {g : ℕ}
    {f' : MvPolynomial (Fin g) k' →+* E} {A : MarkedCharts.RationalChart f'}
    {p' : E[X] →+* T} {q : T →+* E} (D : MarkedCharts.MovingChart A p' q) (σ' : k' →+* ℂ)
    (J : Hall) (ψ : J.A →+* T) (s : Finset J.A) (hs : Algebra.adjoin J.E (s : Set J.A) = ⊤)
    (hD : ψ '' (s : Set J.A) ⊆ Set.range D.incl)
    (hc : ∀ x : J.E, ∃ a : A.F, σ' a = x ∧
      ψ (algebraMap J.E J.A x) = p' (Polynomial.C (f' (MvPolynomial.C (a : k'))))) :
    ∃ g₀ : J.A →+* D.R, D.incl.comp g₀ = ψ ∧ ∃ hle : J.E ≤ A.field σ',
      ∀ x : J.E, g₀ (algebraMap J.E J.A x) =
        D.fieldMap ((IntermediateField.equivMap A.F σ'.toRatAlgHom).symm
          (IntermediateField.inclusion hle x)) := by
  have hc' : ∀ x : J.E, ∃ a : A.F, σ' a = x ∧
      ψ (algebraMap J.E J.A x) = D.incl (D.fieldMap a) := fun x => by
    obtain ⟨a, ha, hψ⟩ := hc x
    exact ⟨a, ha, hψ.trans (D.incl_fieldMap a).symm⟩
  have hrange : ∀ x, ψ x ∈ D.incl.range := by
    let R' : Subalgebra J.E J.A :=
      { D.incl.range.comap ψ with
        algebraMap_mem' := fun x => by
          obtain ⟨a, -, ha⟩ := hc' x
          exact ⟨_, ha.symm⟩ }
    have hle' : Algebra.adjoin J.E (s : Set J.A) ≤ R' :=
      Algebra.adjoin_le fun x hx => hD ⟨x, hx, rfl⟩
    intro x
    exact hle' (hs ▸ Algebra.mem_top)
  obtain ⟨g₀, hg₀⟩ := factors_of_range D.incl D.inj ψ hrange
  have hle : J.E ≤ A.field σ' := fun x hx => by
    obtain ⟨a, ha, -⟩ := hc' ⟨x, hx⟩
    exact (_root_.IntermediateField.mem_map (S := A.F)).mpr ⟨a, a.2, ha⟩
  refine ⟨g₀, hg₀, hle, fun x => ?_⟩
  obtain ⟨a, ha, hψ⟩ := hc' x
  have h2 : a = (IntermediateField.equivMap A.F σ'.toRatAlgHom).symm
      (IntermediateField.inclusion hle x) :=
    ((IntermediateField.equivMap A.F σ'.toRatAlgHom).symm_apply_eq.mpr
      (Subtype.ext ha.symm)).symm
  apply D.inj
  exact (RingHom.congr_fun hg₀ _).trans (hψ.trans (congrArg (fun z => D.incl (D.fieldMap z)) h2))

/-- **The descended line is the pullback.** If the moving line is the image of a punctured line
`C₀` under a map `ψ` that factors through the moving chart as `g₀`, then the descended line of
the model is the image of `C₀` under `g₀`. -/
theorem _root_.SectionConjecture.LogBound.MarkedCharts.LineModel.line_eq_map
    {k' E T J' : Type} [Field k'] [CharZero k'] [CommRing E] [CommRing T] {g : ℕ}
    {f' : MvPolynomial (Fin g) k' →+* E} {p' : E[X] →+* T} {q : T →+* E}
    {N : PuncturedLineData T} {c : T} {w : J' → E} (M : MarkedCharts.LineModel f' p' q N c w)
    {A₀ : Type} [CommRing A₀] (C₀ : PuncturedLineData A₀) (ψ : A₀ →+* T) (g₀ : A₀ →+* M.D.R)
    (hg : M.D.incl.comp g₀ = ψ) (hN : C₀.map ψ = N) : M.line = C₀.map g₀ := by
  classical
  subst hN
  apply PuncturedLineData.ext
  · apply Finset.coe_injective
    apply (Set.image_injective.mpr M.D.inj)
    rw [M.holes_eq, PuncturedLineData.map_holes, PuncturedLineData.map_holes,
      Finset.coe_image, Finset.coe_image, Set.image_image]
    exact Set.image_congr fun x _ => (RingHom.congr_fun hg x).symm
  · apply M.D.inj
    rw [M.aux_eq, PuncturedLineData.map_aux, PuncturedLineData.map_aux]
    exact (RingHom.congr_fun hg _).symm

/-- **The systems of the seeds in their original halls** (ordinary diagram, trmark 189–208).
The integral system of a seed lives on the total space of its cage `C₀ t` over its own hall
`J₀ t` (`frames t`). The base map `ψ t` carries the cage to the moving line of the seed over its
line chart (holes and auxiliary section, `line_eq`; the line coordinate is kept), and the
constants of `J₀ t` to the constants of `k` under `σ` (`const`). The auxiliary section of the
moving line specializes to that of the line (`aux_eq`). The cusp of `C₀ t` is a hole above
`S.c₀ t`; its comparison is separate. -/
structure SeedSystems (S : SeedInput B ε) (σ : k →+* ℂ) where
  J₀ : S.Seed → Hall
  C₀ : ∀ t, Cage (J₀ t)
  frames : ∀ t, SeedFrames (C₀ t).W
  ψ : ∀ t, (J₀ t).A →+* S.T t
  line_eq : ∀ t, (C₀ t).map (ψ t) = S.Q t
  aux_eq : ∀ t, S.spec t (S.Q t).aux = (S.line t).aux
  const : ∀ t, ∀ x : (J₀ t).E, ∃ a : k, σ a = x ∧
    ψ t (algebraMap (J₀ t).E (J₀ t).A x) =
      S.lift t (Polynomial.C (B.spreadChart (MvPolynomial.C a)))

variable {S : SeedInput B ε} {σ : k →+* ℂ}

/-- **The realization on one translated cover** ([M] 6264–6275). For every seed: the descended
line with the given lifts (`line`); a morphism of halls `base t` from its hall to the original
hall through which `ψ t` factors (`base_eq`); the descended line is the pullback of the original
cage (`cage_eq`); and one pass `pass t` from the total space of the descended line to that of the
original cage, over `base t` and keeping the line coordinate (`pass_base`, `pass_w`), i.e. the
pass lifts `Cage.pullHom`. The pass is kept with its lift, hence with its starting mark. -/
structure SeedSystems.Realization (Y : SeedSystems S σ)
    (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ) where
  line : ∀ t, SeedLine (r.atSeed t) (S.lift t) (S.spec t) (S.line t) (S.Q t) (S.c₀ t)
  base : ∀ t, Hom (line t).hall (Y.J₀ t)
  base_eq : ∀ t, (line t).M.D.incl.comp (base t).ψ = Y.ψ t
  cage_eq : ∀ t, (line t).cage = (Y.C₀ t).pull (base t)
  pass : ∀ t, Pass (line t).cage.W (Y.C₀ t).W
  pass_base : ∀ t, (Y.C₀ t).baseHom.comp (pass t).toHom = (base t).comp (line t).cage.baseHom
  pass_w : ∀ t, (pass t).ψ (Y.C₀ t).w = (line t).cage.w

namespace SeedSystems.Realization

variable {Y : SeedSystems S σ} {r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ}
  (R : Y.Realization r)

/-- The descended lines of all the seeds over the one cover `r`. -/
def lines : SeedLines r := ⟨S.T, S.lift, S.spec, S.line, S.Q, S.c₀, R.line⟩

/-- The frames of the seeds on the halls of their lines: the systems pulled along the passes,
with frames chosen anew for the same pullback (`SeedFrames.pull`). -/
def frames (t : S.Seed) : SeedFrames (R.lines.line t).cage.W := (Y.frames t).pull (R.pass t)

omit [Algebra.IsAlgebraic ℚ k] in
/-- The frame comparison: the system on the line is the pullback of the original system along
the pass, and its frames are frame torsors of this pullback. -/
theorem frames_system (t : S.Seed) :
    (R.frames t).system = (Y.frames t).system.pull (R.pass t) := rfl

/-- The seeds on their lines, one occurrence for each seed (`SeedFamily.ofPasses`). -/
def family : R.lines.Frames S.Seed := SeedFamily.ofPasses Y.frames R.pass id

omit [Algebra.IsAlgebraic ℚ k] in
/-- **The fixed vertex at the cusp.** On a translated cover, a fixed vertex whose prescribed
section is the cusp of its seed is read as the cusp of the descended line (for
`SeedLine.sampled_cusp`). -/
theorem centre_cusp
    {i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (hr : S.Translated σ i r) {t : S.Seed} {j : _}
    (hj : j ∉ ((S.routes t).diagram (S.boxes t)).move) (hc : S.w₀ t j = S.cusp t) :
    (R.line t).M.centre j = (R.line t).M.cusp :=
  (R.line t).M.centre_cusp (by rw [hr.1 t j hj, hc]; exact (S.cusp_eq t).symm)

end SeedSystems.Realization

/-- A cage equal to a pullback carries a pass lifting `Cage.pullHom`: over the morphism of bases
and keeping the line coordinate. -/
theorem exists_pass_of_eq_pull {H J : Hall} (C : Cage J) (C' : Cage H) (g : Hom H J)
    (h : C' = C.pull g) :
    ∃ P : Pass C'.W C.W, C.baseHom.comp P.toHom = g.comp C'.baseHom ∧ P.ψ C.w = C'.w := by
  subst h
  obtain ⟨P, hP⟩ := (C.pullHom g).exists_pass
  refine ⟨P, ?_, ?_⟩
  · rw [hP]
    exact C.pullHom_base g
  · rw [hP]
    exact C.pullHom_w g

/-- **One seed.** Descend the line of the seed with the field of `J₀ t` inside the field of the
model and the images of finitely many generators of `(J₀ t).A` in its finite list; then `ψ t`
factors through the descended base, and the descended line is the pullback of `C₀ t`. -/
theorem SeedSystems.exists_line (Y : SeedSystems S σ)
    (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    (hl : ∀ t, (r.atSeed t).Listed (S.line t) (S.cusp t)) (hB : Nonempty B.Fibre)
    (t : S.Seed) :
    ∃ (R : SeedLine (r.atSeed t) (S.lift t) (S.spec t) (S.line t) (S.Q t) (S.c₀ t))
      (g : Hom R.hall (Y.J₀ t)), R.M.D.incl.comp g.ψ = Y.ψ t ∧
        R.cage = (Y.C₀ t).pull g := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra (Y.J₀ t).E (Y.J₀ t).A).FG)
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : IntermediateField ℚ k, ∀ a, a ∈ F₀ ↔ σ a ∈ (Y.J₀ t).E :=
    ⟨(Y.J₀ t).E.comap σ.toRatAlgHom, fun _ => Iff.rfl⟩
  have : FiniteDimensional ℚ F₀ :=
    FiniteDimensional.of_injective
      ({ toFun := fun a => (⟨σ (a : k), (hF₀ a).1 a.2⟩ : (Y.J₀ t).E)
         map_add' := fun a b => Subtype.ext (map_add σ (a : k) b)
         map_smul' := fun c a => Subtype.ext (map_rat_smul σ c (a : k)) } :
        F₀ →ₗ[ℚ] (Y.J₀ t).E)
      (fun a b h => Subtype.ext (σ.injective (congrArg Subtype.val h)))
  obtain ⟨M, hF, -, hD⟩ := exists_lineModel_over F₀ B.spreadChart_etale (S.etale t)
    (S.spec_lift t) (S.Q t) (S.c₀ t) (r.atSeed t).w ∅ Set.finite_empty
    (Y.ψ t '' (s : Set (Y.J₀ t).A)) (s.finite_toSet.image _)
  have hconst : ∀ x : (Y.J₀ t).E, ∃ a : M.A.F, σ a = x ∧
      Y.ψ t (algebraMap (Y.J₀ t).E (Y.J₀ t).A x) =
        S.lift t (Polynomial.C (B.spreadChart (MvPolynomial.C (a : k)))) := fun x => by
    obtain ⟨a, ha, hψ⟩ := Y.const t x
    exact ⟨⟨a, hF ((hF₀ a).2 (by rw [ha]; exact x.2))⟩, ha, hψ⟩
  obtain ⟨g₀, hg₀, hle, hcomm⟩ := M.D.exists_descend σ (Y.J₀ t) (Y.ψ t) s hs hD hconst
  have hlist : (r.atSeed t).Listed (S.line t) (S.spec t (S.c₀ t)) := by
    rw [S.cusp_eq t]
    exact hl t
  exact ⟨⟨M, hB, S.hole t, S.central t, hlist⟩, ⟨g₀, hle, hcomm⟩, hg₀,
    M.line_eq_map (Y.C₀ t) (Y.ψ t) g₀ hg₀ (Y.line_eq t)⟩

/-- **The seed lines are realized on every translated cover.** Descend each line
(`exists_line`), with the field of `J₀ t` inside the field of the model and the images under
`ψ t` of finitely many generators of `(J₀ t).A` in the finite list of the model; then `ψ t`
factors through the descended base, the descended line is the pullback by injectivity, and
`Hom.exists_pass` lifts `Cage.pullHom` (`exists_pass_of_eq_pull`). -/
theorem SeedSystems.exists_realization (Y : SeedSystems S σ)
    (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ)
    (hl : ∀ t, (r.atSeed t).Listed (S.line t) (S.cusp t)) (hB : Nonempty B.Fibre) :
    Nonempty (Y.Realization r) := by
  choose line g hg hc using Y.exists_line r hl hB
  choose pass h₁ h₂ using fun t => exists_pass_of_eq_pull (Y.C₀ t) (line t).cage (g t) (hc t)
  exact ⟨⟨line, g, hg, hc, pass, h₁, h₂⟩⟩

/-- **One cover for the prefix.** A translated cover of all the seeds (`exists_translated`) on
which the seed lines are realized; it serves `seed_prefix` with
`good r := Nonempty (Y.Realization r)`. -/
theorem SeedSystems.exists_translated_realized (Y : SeedSystems S σ)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (hi : IsUnit ((B.chart.y i).val - 1)) (hB : Nonempty B.Fibre) :
    ∃ r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ,
      S.Translated σ i r ∧ Nonempty (Y.Realization r) := by
  obtain ⟨r, hr⟩ := S.exists_translated σ i hi
  exact ⟨r, hr, Y.exists_realization r hr.2.1 hB⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
