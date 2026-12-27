import SectionConjecture.LogBound.SeedEstimates.TopWindow
import SectionConjecture.LogBound.SeedEstimates.VertexFrames
import SectionConjecture.LogBound.SeedCategory.PlanTable

/-!
# Direct displaced evaluation with a pinned top slot

For #2721, trmark 122–161 and the Addendum. The top of this particular vertex
assignment is fixed as a function of the disk coordinate. The agreement on the
rim alone would leave the value at the centre unspecified.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid PadCalculus
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push pull std Shows Fits)
open SectionConjecture.LogBound.JointPlan.Centres
open SectionConjecture.LogBound.JointPlan.Centres.TableTapes (relabel column_val displaced_dormant)
open SectionConjecture.LogBound.Active.Stage (test)
open SectionConjecture.LogBound.ScalarCopy.Labels (columns)
open Transport OrientationData Filter Topology
open scoped LaurentSeries

variable {R P ι : Type} [CommRing R] [Tangent.Current]
variable [Finite ι] {D : Bare R P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}

namespace Bare.Window

variable (w : D.Window d)

/-- Displaced evaluation in the star-complex field. A scale is mentioned only for
the consumer at the root of the actual tree. No goodness, reference lift or twist is
needed. The conjugated grading is the one used in centre_nearCases. -/
def Reads (ρ : ℕ → P) (retained : Set ℕ) (eA eD : ℕ → Tape ℂ D.root.n) : Prop :=
  (∀ l ∈ retained, w.Ordinary (ρ l) (eA l) (eD l)) ∧
  ∀ᵂ M, ∀ [IndexWorld M] [Fintype (columns D.root.n).E]
    (i : ★ℕ), test retained i →
    let J := (columns D.root.n).E
    let b := asGL ℂ J ✧(w.b)
    let H := asGL ℂ J ✧((D.root.shot (ρ i)).H)
    let L := asGL ℂ J ✧((D.root.shot (ρ i)).P)
    let B := asMat ℂ J (Fin w.m) (tableChange (Z := D.root.n) w.change)
    let A₀ := asFlt ℂ J ✧(eA i)
    let G₀ := asFlt ℂ J ✧(eD i)
    ∃ ψ : R →+* ★ℂ, (∀ j, ψ (D.π (MvPolynomial.X j)) =
        ✧(D.φ (ρ i) (D.π (MvPolynomial.X j)))) ∧
      (∃ e : D.root.n.α ≃ J, ∀ j, ☆(⬡(e j) = j)) ∧
      (∀ e : D.root.n.α ≃ J, (∀ j, ☆(⬡(e j) = j)) →
        push (b.val * L.val) (relabel e (D.root.flag (★ℂ) ψ)).sp = A₀) ∧
      Casts H w.N ∧ push b.val (quiescent H) = G₀ ∧
      quiescent (b * H * b⁻¹) = G₀ ∧
      push b.val (w.topFlag ρ i 0) = A₀ ∧
      (∀ [BandRules M] [AutWorld M] {S : Transport.Scale} {Ctr I : Type}
        [Fintype I] [DecidableEq I] [FrameIx I]
        (f : D.root.n.α ≃ I) (e : D.root.n.α ≃ J),
        Coordinates D.root.n f → (∀ j, ☆(⬡(e j) = j)) →
        let a := f.symm.trans e
        ∀ (c : Ctr) (Φ : d.tree.VertexFrames S Ctr) (A : Ctr → ★ℂ → Tape (★ℂ) I),
        Φ d.tree.top = OrdinaryTree.atIndex (S := S) A →
        A c = (fun z => relabel a.symm (w.topFlag ρ i z)) →
        ∀ (X : ComparisonFamily S.diagram I) (Y : ModuleFlag S.K⸨X⸩ I)
          (g : S.Pick → GL I (★ℝ)),
          push b.val (relabel a (Φ d.tree.top c X Y g 0)) = A₀ ∧
          ∀ z, relabel a (Φ d.tree.top c X Y g z) = w.topFlag ρ i z) ∧
      Function.Bijective B.mulVecLin ∧
      ∀ {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
        ∃ A : AnalyticFrame p (Fin w.m), A.d = w.deg ∧
          (∀ z, InSmallDisc p z → push B (A.F z) = push b.val (w.topFlag ρ i z)) ∧
          push B (A.F 0) = A₀

omit [Tangent.Current] in
private theorem relabel_symm {I J K : Type} [Field K] (a : I ≃ J) (G : Tape K J) :
    relabel a (relabel a.symm G) = G := by
  funext j
  exact (Submodule.map_symm_eq_iff (LinearEquiv.funCongrLeft K K a)).mpr rfl

/-- The period in the original ordered display. -/
private theorem period_val (ρ : ℕ → P) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype (columns D.root.n).E] (i : ★ℕ),
      (asGL ℂ (columns D.root.n).E ✧((D.root.shot (ρ i)).P)).val =
      asMat ℂ (columns D.root.n).E (columns D.root.n).E ✧((D.root.shot (ρ i)).P.val) := by
  eventually M =>
  intro _ _ i
  rw [‡(asGL_val ℂ)]
  congr 1
  unfold columns
  transfer +merge
  rfl

/-- Evaluate the actual centre with no marked return assumption on its endpoint. -/
theorem reads (hd : D.Exhibits d) (hc : ∀ s ∈ D.inputs, s.seed.OnChart)
    (ρ : ℕ → P) (retained : Set ℕ) (eA eD : ℕ → Tape ℂ D.root.n)
    (h : ∀ l ∈ retained, w.Ordinary (ρ l) (eA l) (eD l)) :
    w.Reads ρ retained eA eD := by
  let : Nonempty P := ⟨ρ 0⟩
  let : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ D.π D.onto
  have a := d.displaced_active (by rw [hd.inputs]; exact hc) D.π D.onto
    (fun l => D.φ (ρ l)) retained w.b.val (fun l => (D.root.shot (ρ l)).P.val)
    eA (fun l hl => (h l hl).2.2.1)
  have g := displaced_dormant (Z := D.root.n) w.b (fun l => D.root.shot (ρ l))
    eD retained w.N (fun l hl => w.hodge _ (h l hl).1) (fun l hl => (h l hl).2.2.2.1)
  have t := w.top ρ retained eA eD h
  have v := column_val (Z := D.root.n) w.b
  have u := period_val (D := D) ρ
  refine ⟨h, ?_⟩
  eventually M =>
  intro _ _ i hi
  obtain ⟨ψ, hψ, he, ha⟩ := ‡a i hi
  obtain ⟨cast, dorm, cong⟩ := ‡g i hi
  obtain ⟨h₀, bij, frame⟩ := ‡t i hi
  refine ⟨ψ, hψ, he, ?_, cast, dorm, cong, h₀, ?_, bij, frame⟩
  · intro e he'
    rw [‡v, ‡u]
    exact ha e he'
  · intro _ _ S Ctr I _ _ _ f e _ _ a c Φ A hΦ hA X Y g
    simp [hΦ, OrdinaryTree.atIndex, hA, relabel_symm, h₀]

end Bare.Window
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
