import SectionConjecture.LogBound.SeedEstimates.AllVertices

/-!
# Reading the prescribed fuel occurrences at the sampling points

The input readings may have used any representatives of the specified
transferred flags. The sigma equality pins them to the readings of the tree.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows OrdinaryTree
open scoped LaurentSeries Alphabet

universe v w

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {B : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {d : Plan φ m B F} {l : d.Charts} {u : d.Curves}

/-- A flag witness in the actual frame of one fuel occurrence. -/
def Plan.isFuel (d : Plan φ m B F) (l : d.Charts) (u : d.Curves) (i : d.tree.Code)
    [M : World] (y : ★P) (z : ★ℂ) {I : Type} [FrameIx I] (A : iFlt ℂ I) : Prop :=
  ☆((⟨⬡(ixOf I), A⟩ : Σ k : FI, ModuleFlag ℂ k) = d.fuelRead l u i y z)

/-- The frame, the flag and its occurrence must all agree. -/
theorem Plan.fuel_unique (d : Plan φ m B F) (l : d.Charts) (u : d.Curves) :
    ∀ᵂ M, ∀ (i : d.tree.Code) {I : Type} [FrameIx I] (y : ★P) (z : ★ℂ) (A B : iFlt ℂ I),
      d.isFuel l u i y z A → d.isFuel l u i y z B → A = B := by
  have one (i : d.tree.Code) : ∀ᵂ M, ∀ {I : Type} [FrameIx I] (y : ★P) (z : ★ℂ)
      (A B : iFlt ℂ I), d.isFuel l u i y z A → d.isFuel l u i y z B → A = B := by
    eventually M =>
    intro I _ y z A B h k
    unfold isFuel at h k
    transfer +merge [h, k]
    exact eq_of_heq (Sigma.mk.inj (h.trans k.symm)).2
  have all := Filter.eventually_all.mpr one
  eventually M =>
  intro i I _ y z A B
  exact ‡all i y z A B

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {s : Stage R P S} {Ctr : Type v}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    {ev : Evaluation s.realizes d.tree X A D} {y : Ctr → ★P}
    {Φ : d.tree.VertexFrames S Ctr} {pk : Ctr → S.Pick}
    {a : ★ Arena} {t : Temp} {β : ★ℝ} {r : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog S.k) a t} {μ : Measure S.k β r N b.toValuedLattice}
    {K : Band} {c : Ctr} {wβ : β ∈ Set.Icc S.b₀ S.b₁} {L : Type} {ph : L → S.Phase β}
    {U : Wire} {x : L → U.Register a}

/-- A reading in the ordinary flag at an exact address of the source tree.
Its shift is taken at the reference pick for this centre. -/
def Plan.fuelMeasured (d : Plan φ m B F) (l : d.Charts) (u : d.Curves)
    (i : d.tree.Code) (ν : FuelNode S d.tree.Code) (y : ★P) (p : S.Pick)
    (b : RegisterModel (sLog S.k) a t) (μ : Measure S.k β r N b.toValuedLattice)
    (K : Band) (wβ : β ∈ Set.Icc S.b₀ S.b₁) (ph : L → S.Phase β)
    (x : L → U.Register a) : Prop :=
  ∃ H : L → iFlt ℂ ν.J, (∀ j, d.isFuel l u i y (ph j).s (H j)) ∧
    Reads b x (fun j => untwist (ν.Y.across p (ph j).turn p 0)
      (μ.run K (bettiCase ν.Y (asFlt ℂ ν.J (H j)) ν.E ⟨p, β, wβ, ph j⟩)))

theorem Plan.atFuel.framed (h : d.atFuel l u y ev Φ)
    (uniq : ∀ (i : d.tree.Code) {I : Type} [FrameIx I] (y : ★P) (z : ★ℂ) (A B : iFlt ℂ I),
      d.isFuel l u i y z A → d.isFuel l u i y z B → A = B)
    (i : d.tree.Code)
    (read : d.fuelMeasured l u i (ev.node i) (y c) (pk c) b μ K wβ ph x) :
    let ν := ev.node i
    FramedReads pk (Φ (d.tree.leafVertex i)) b μ K c wβ ph x ν.Y ν.G ν.E := by
  obtain ⟨H, hH, read⟩ := read
  refine read.congr fun j => ?_
  obtain ⟨G, hg, eq⟩ := h i c _ (ph j).nonzero
  rw [uniq i _ _ _ _ (hH j) hg]
  unfold leafFlags at eq
  rw [eq]

/-- The untwisted reading with the prescribed active tape. The equality to
the ordinary tape is in the very frame in which the meter is evaluated. -/
def Plan.rootMeasured (d : Plan φ m B F) (l : d.Charts) (u : d.Curves)
    (y : ★P) (p : S.Pick) (X : ComparisonFamily S.diagram I) (D : S.Pick → GL I (★ℝ))
    (b : RegisterModel (sLog S.k) a t) (μ : Measure S.k β r N b.toValuedLattice)
    (K : Band) (ph : L → S.Phase β) (x : L → U.Register a) : Prop :=
  ∃ H : L → iFlt ℂ I, (∀ j, d.isRead l u y (ph j).s (H j)) ∧
    let U j : Case I := ⟨asFlt ℂ I (H j), quiescent (X.H p), D p⟩
    (∀ j, (U j).Good S.k) ∧
    Reads b x (fun j => untwist (1 : GL I (★ℚ_[2])) (μ.run K (U j)))

theorem Plan.plays.measured {Q : ℕ} {Ψ : NodeFrames S Ctr}
    (h : d.plays l u y X A D Ψ) (fixed : X.Still)
    (cost : FramedCosts pk Ψ X A D Q) (read : FramedReads pk Ψ b μ K c wβ ph x X A D) :
    d.rootMeasured l u (y c) (pk c) X D b μ K ph x := by
  obtain ⟨good, actual⟩ := read.still cost fixed
  choose H hH eq using fun j => h c _ (ph j).nonzero
  refine ⟨H, hH, fun j => ?_, actual.congr fun j => ?_⟩
  · simpa only [eq] using good j
  · simp only [eq]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
