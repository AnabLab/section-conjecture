import SectionConjecture.LogBound.TorusSelection.JointDesks
import SectionConjecture.LogBound.TorusSelection.ModelSite
import SectionConjecture.LogBound.MarkedCentres.ChangeConstants

/-!
# The change of constants fixes all horizontal copies

`Horizontal.Sources.on_spread` reads every horizontal copy for a change of
place `g` that fixes the original base values of those copies
(`Horizontal.Sources.Fixed`). They are base values of lines of the joint
realization, so `g` fixes them as soon as it fixes the one field of the lines of
all seeds (`SeedLines.joint_field`). Every model certificate of these lines
contains that field (`ModelCert.contains_seeds`), and any two labels of a packet
agree on it (`MarkedCentres.common_image`). Hence every change of constants
between two labels satisfies `Fixed`, and the reading holds for it.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion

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
  {B : TorusCharts.Centre U N K L'} {ε : ℝ}

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

attribute [local instance] Clarity.holds

namespace Horizontal.Sources

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
  {ok : Inputs P} {D : Subtype P} {ι : Type} [Finite ι]
  (A : Sources ok D ι) {H : Horizontal B} (E : H.Placement D.1)
  {S : SeedInput B ε} (Y : SeedSystems S H.emb)
  {r : (S.withDesks H ι).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
  (R : (A.systems E Y).Realization r)

/-- A change of place fixing the field of the lines of all seeds over `F₀`
fixes the original base values of every horizontal copy, at every lift. -/
theorem fixed_of_joint_field (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
    (g : k ≃+* k) (hg : ∀ x ∈ (R.lines.joint_field f.π.toProjector F₀).choose, g x = x) :
    A.Fixed E Y R g := by
  obtain ⟨_, _, _, _, t, ht, fix, _⟩ := (R.lines.joint_field f.π.toProjector F₀).choose_spec
  exact fun τ u => fix g (fun x hx => hg x (ht x hx)) (.inl τ) u

section Models

open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

variable [Algebra f.π.F ℂ] {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
  {q : WorkingAt z} {C : ArcChart l (fun g : e.Y => g.val)} {Λ : Type}
  {F : R.lines.Frames Λ} {Menus : SeedMenus (e := e) r} {C₀ : ℕ} {j i : ℕ}
  {Pk : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
    q.t i (q.w j).w.q}

/-- **The change of constants between two labels fixes every horizontal
copy.** Let a model certificate be given on the lines of the joint realization.
Any `g` with `toQ_ℓ₀ ∘ g = toQ_ℓ`, for two labels of a packet, fixes the field of
the lines of all seeds, hence the original base values of every copy. -/
theorem fixed_of_change (M : ModelCert r C R.lines F Menus C₀ q)
    (Ce : ∀ ℓ : Pk.Label, MarkedCentres.Centre Pk ℓ q.Hl) (ℓ ℓ₀ : Pk.Label) (g : k ≃+* k)
    (eq : (Ce ℓ₀).ext.toQ.comp g.toRingHom = (Ce ℓ).ext.toQ) : A.Fixed E Y R g := by
  let : FiniteDimensional ℚ M.site.Q.ground.F := M.site.Q.ground.finite
  refine A.fixed_of_joint_field E Y R M.site.Q.ground.F g fun x hx =>
    (Ce ℓ₀).ext.toQ.injective ?_
  exact (DFunLike.congr_fun eq x).trans
    (MarkedCentres.common_image Ce ℓ ℓ₀ ⟨x, hx⟩ M.contains_seeds)

variable {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}

set_option maxHeartbeats 400000 in
/-- **Two labels read all horizontal copies.** On a model certificate of the
lines of the joint realization, one change of constants relates the embeddings of
the two labels, and one extension of it to `ℂ` reads every horizontal copy with
the given desk marks. -/
theorem reads_change (hr : (S.withDesks H ι).Translated H.emb n r)
    (δ : D.1.A →+* B.ring) (hd : H.spec.comp E.ψ = δ) (marks : B.Fibre → D.1.Mark)
    (hm : ∀ x, D.1.eval (marks x) = H.emb.comp (x.toRingHom.comp δ))
    (M : ModelCert r C R.lines F Menus C₀ q)
    (Ce : ∀ ℓ : Pk.Label, MarkedCentres.Centre Pk ℓ q.Hl) (ℓ ℓ₀ : Pk.Label) :
    ∃ (g : k ≃+* k) (φ : ℂ ≃+* ℂ),
      (Ce ℓ₀).ext.toQ.comp g.toRingHom = (Ce ℓ).ext.toQ ∧
      φ.toRingHom.comp H.emb = H.emb.comp g.toRingHom ∧ A.Reads E Y R g marks φ := by
  let : FiniteDimensional ℚ M.site.Q.ground.F := M.site.Q.ground.finite
  have hK : TorusCharts.Contains (f := f) q.E
      (R.lines.joint_field f.π.toProjector M.site.Q.ground.F).choose :=
    M.contains_seeds
  obtain ⟨g, fix, eq⟩ := MarkedCentres.change_constants Ce hK ℓ ℓ₀
  obtain ⟨φ, hφ, _⟩ := LiftPairing.paired_root_returns H.emb (H.emb.comp g.toRingHom)
  exact ⟨g, φ, eq, hφ, A.read E Y R hr g δ hd marks hm
    (A.fixed_of_joint_field E Y R M.site.Q.ground.F g fix) φ hφ⟩

end Models

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
