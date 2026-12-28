import SectionConjecture.LogBound.TorusSelection.LocalSite
import SectionConjecture.LogBound.TorusSelection.GateOpens
import SectionConjecture.LogBound.TraceCharts.SeedField

/-!
# The model certificate of the seed site

Doubt 13 of #3672, `Certificates.opensTask` of `Coverage.assemble` for #2098.
Trmean 126–133 and 190–268, trperiod 981–1013.

The model on a working box keeps the local site of `local_seeds`, so its `Q`,
`A`, `S.Matches A`, `Y`, the order and the prices of every seed. The field and
cut data that GateOpens takes as given come from that site:

* the field: the arc field `Q.ground.F` and one field for the lines of all seeds
  over it (`SeedLines.joint_field`): with its projection tests, every automorphism
  fixing it lifts to one pair of automorphisms of the common localization and cover
  that fixes the moving charts and central bases of all seeds at once;
* the cuts: the target cut and the reading cut of `reads_both`, for the
  perturbation chart, the mixed patch, its right data and the reindexing of the
  site, on the translated cover `r.P.Cover` of the common pullback;
* every working box lies in the good rows of the divisors of these cuts, in the
  local guard and in the domain of the list.

The price side reads the charge `(ruleCharge model.site.Q).value`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}
variable [NumberField f.π.F] [Algebra f.π.F ℂ]

open TorusExpansion TorusSamples PeriodBoxes
open TraceCharts Projection.Geometry AlgebraicGeometry
open InverseChart LocalSplitting.Receiver Pullback Vertical.Family

attribute [local instance] PairPatch.ring PairPatch.alg Requirements.fin

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Opens is monotone in the predicate on the working boxes. -/
theorem Opens.mono {z : LocalAt u} {P P' : WorkingAt z → Prop} (h : Opens z P)
    (hP : ∀ q, P q → P' q) : Opens z P' := by
  intro Xp
  obtain ⟨E₁, h₁, H⟩ := h Xp
  refine ⟨E₁, h₁, fun D E t hE le hr hi Hl L hc => ?_⟩
  obtain ⟨U₀, hU⟩ := H D E t hE le hr hi Hl L hc
  exact ⟨U₀, fun w hs => hP _ (hU w hs)⟩

variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}
  {Λ : Type}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r} {C₀ : ℕ}
  {z : LocalAt u}

namespace SeedSite

variable [Finite ϑ] (s : SeedSite r C Ls F Menus C₀ z)

/-- The field imposed on every model: the arc field and the one field of the lines of all
seeds over it. -/
def field : IntermediateField ℚ k :=
  letI := s.Q.ground.finite
  s.Q.ground.F ⊔ (Ls.joint_field f.π.toProjector s.Q.ground.F).choose

omit [NumberField f.π.F] [Algebra f.π.F ℂ] in
theorem field_finite : FiniteDimensional ℚ s.field := by
  let := s.Q.ground.finite
  have := (Ls.joint_field f.π.toProjector s.Q.ground.F).choose_spec.2.1
  exact IntermediateField.finiteDimensional_sup _ _

/-- The field and cut data of GateOpens, supplied by the site. No neighbourhood
of the local point and no `p`-adic field is required beyond the field. -/
def requirements : Requirements z where
  K := s.field
  finite := s.field_finite
  E₀ := ⊥
  prior := inferInstance
  ι := Empty
  fin := inferInstance
  origin := s.Dp.q
  cuts := Empty.elim
  positive := x.positive.trans_le f.dimension
  near := fun _ _ => Set.univ
  mem := fun _ _ => Filter.univ_mem

end SeedSite

variable (r C Ls F Menus C₀) in
/-- **The model certificate.** The site of `local_seeds` at `z`, and the target
and reading cuts of its patch, which every working box of `q` avoids. Each box
reads both charts on the translated cover of the common pullback. -/
structure ModelCert [Finite ϑ] (q : WorkingAt z) where
  site : SeedSite r C Ls F Menus C₀ z
  U : Cut f.π.A
  V : Cut f.π.A
  target : (targetCart f.π.toProjector).hom ⁻¹ᵁ V.locus ≤ (principalEmb l.T r.P.d).opensRange
  holds : ((site.requirements.prependCut U).prependCut V).Holds q
  reads : ∀ (j : ℕ) (p₀ : Nat.Primes) (c N : ℕ) (P b t : ℝ), 0 < b → 0 < t →
    ∀ᶠ κ : ℝ in atTop, site.Dp.ReadsBoth l.T site.S.b site.patch site.right site.pe
      (r.P.Cover Bᵣ.ring) ((site.requirements.prependCut U).prependCut V).cuts
      (x.positive.trans_le f.dimension) (q.w j).w.c p₀ c N P b t κ

/-- **Local from the seed site.** If every seed site at `z` is a local site of `K`, then
`K.localTask` holds, for any chart certificate (`local_seeds`). -/
theorem local_task_seeds [Finite ϑ] [∀ t, Finite (Jᵣ t)] [∀ t, Nonempty (Jᵣ t)]
    (K : Certificates e)
    (hMenus : ∀ t ν patch right, ∃ c₃ : ℕ, ∀ c ≥ c₃, Menus t ν patch right c) (hC₀ : 0 < C₀)
    (hsite : ∀ {a : StageAt e} {u : RegisterAt a} (z : LocalAt u),
      Nonempty (SeedSite r C Ls F Menus C₀ z) → K.site z) :
    K.localTask := by
  intro a u _
  have h := local_seeds u r C Ls F Menus hMenus C₀ hC₀
  intro t₀ ht δ hδ hδ₁
  obtain ⟨X, η, hη, hX⟩ := h t₀ ht δ hδ hδ₁
  refine ⟨X, η, hη, fun B hB hr hv W hw => ?_⟩
  filter_upwards [hX B hB hr hv W hw] with J hJ
  intro hj
  obtain ⟨N, hN, H, hH, hs⟩ := hJ hj
  exact ⟨N, hN, H, hH, fun s hNs hsH data hl => hsite _ (hs s hNs hsH data hl)⟩

/-- **Opens from the seed site.** If the local sites are the seed sites and the
models contain the model certificates, then the opens are supplied. -/
theorem opens_seeds [Finite ϑ] (K : Certificates e)
    (hsite : ∀ {a : StageAt e} {u : RegisterAt a} (z : LocalAt u), K.site z →
      Nonempty (SeedSite r C Ls F Menus C₀ z))
    (hmodel : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z),
      Nonempty (ModelCert r C Ls F Menus C₀ q) → K.model q) :
    K.opensTask := by
  intro a u z hz
  obtain ⟨s⟩ := hsite z hz
  exact Opens.mono (s.requirements.opens_readable s.Dp s.S.b r.P.regular s.patch s.pv s.hvp
    s.right s.pe s.hargs (r.P.Cover Bᵣ.ring))
    fun q ⟨U, V, hV, hh, hr⟩ => hmodel q ⟨⟨s, U, V, hV, hh, hr⟩⟩

namespace ModelCert

variable [Finite ϑ] {q : WorkingAt z} (h : ModelCert r C Ls F Menus C₀ q)

omit [NumberField f.π.F] in
/-- Every model contains the arc field of its site. -/
theorem contains_arc : Contains q.E h.site.Q.ground.F :=
  fun a ha => h.holds.2.1 a (le_sup_left (a := h.site.Q.ground.F) ha)

omit [NumberField f.π.F] in
/-- Every model contains the one field of the lines of all seeds. -/
theorem contains_seeds :
    letI := h.site.Q.ground.finite
    Contains q.E (Ls.joint_field f.π.toProjector h.site.Q.ground.F).choose :=
  fun a ha => h.holds.2.1 a (le_sup_right (a := h.site.Q.ground.F) ha)

include h in
omit [NumberField f.π.F] in
/-- Each working open lies in the local guard and the domain of the list. -/
theorem guard (j : ℕ) :
    (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W ⊆
      q.Xp.guard q.D ∩ MarkedJets.domain q.Hl := fun _ hy =>
  let hy' := (h.holds.2.2 j).1 hy
  ⟨hy'.1.2, hy'.2⟩

omit [NumberField f.π.F] in
/-- The prices of the site's interpolation hold on every working open. -/
theorem priced (j : ℕ) :
    ∀ᶠ i in atTop, h.site.Y.Priced (a.r.level i) (a.r.round.k i) ∧
      ∀ {t n : ℕ} (P : MarkedDraws.Packet a.r q.E q.D z.B
          (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W t i n)
        (Z : ∀ b : P.Label, MarkedCentres.Centre P b q.Hl),
        h.site.Y.CorrectsRecords (P := P) (H := q.Hl) h.site.R₀' h.site.δ' Z :=
  h.site.priced q.Xp q.included (fun _ hy => (h.guard j hy).1) h.contains_arc

end ModelCert

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
