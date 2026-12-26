import SectionConjecture.LogBound.LeafLinks.All
import SectionConjecture.LogBound.PassiveWindows.ArchLeaves

/-!
# The full alphabet of the sampled tree at infinity

Trmean 53–58 and 74–88. Addendum W1 and W5. The template gates of
the very same leaves give the evaluated letters and the clipping letters.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open FinitePanels PassiveWindows ArchProducts PlacementMean Schanuel.Pairing
open scoped Alphabet Classical

local instance : InterpolationSystem := recovery.sky

variable {P d n : ℕ} {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {I R : Type} {E : SignalTerms.Tree (I ⊕ R)}
    {J K : Type} [Field K] [Fintype J] {Y : c.ι → Type}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {units : (I ⊕ R) → ∀ i, (Matrix (Y i) (Y i) (Puiseux J K))ˣ}
    {port : Circle → Port J K .arch}
    (S : Factors.SampledLeaves p z E Y units port)
    (s : (I ⊕ R) → LeafColumns.Source c.F c.X) (θ : Circle → Spin)

attribute [local instance] WindowErrors.Arch.nonzero
variable [NeZero P] {g : (I ⊕ R) → ℕ} (f : ∀ l, Fin (g l) → unitInterval)
    (G : GHZ.System c.F.W) (t : ℝ)
    (hg : ∀ l u, S.gate l u = LeafColumns.column (s l).tracks p.t (fun _ => θ u))
    (hx : ∀ l, S.x l = (s l).x ⊠ hallO c.F.C p.t.reg)

variable {A : ∀ l, Fin (g l) → ThermalReg c.F.W.thermalScale}
    (cf : ∀ l j i, GHZ.Config (A l j i)) (π : ∀ l i, c.X.post i ≃ ∀ j, A l j i)
    {Jv Kv : Type} [Field Kv] [Fintype Jv] {B : Type} (Pr : B → Type)
    [∀ q, Fintype (Pr q)] [∀ q, DecidableEq (Pr q)]
    (entry : ∀ q, I → (Matrix (Pr q) (Pr q) (Puiseux Jv Kv))ˣ)
    (prep : ∀ q, I ⊕ R → Slot n × List Bool → Equiv.Perm (Pr q))
    (enum : c.ι → B) (p₀ : c.ι → Port Jv Kv .arch)
    (rel : ∀ i, (beltP P c.w.m ◇ (c.X.post ◇ ampR c.X.post n)) i ≃ Pr (enum i))

/-- The active matrix of a leaf, in the Fourier basis of the full belt. -/
def fourier (c : ProductDisks.Chart w k P d) (x : LeafColumns.Source c.F c.X)
    (θ : Circle → Spin) (z : UnitAddTorus (Fin d)) :
    beltP P c.w.m ◇ c.X.post ⇝ beltP P c.w.m ◇ c.X.post :=
  invG (dftGate (fun i => P * c.w.m i) ⨷ idG) ⨟ sampled c x θ z ⨟
    (dftGate (fun i => P * c.w.m i) ⨷ idG)

local notation "U₀" => fun l => fourier c (s l) θ z
local notation "raw" => fun (l : I ⊕ R) i => Sum.elim (entry (enum i)) (fun _ => 1) l

set_option maxHeartbeats 400000 in
/-- Assemble the letters from the extended leaf evaluations alone.
The shears give the right preparations also on the reference tree.
The clipping letter uses the identity permutation. -/
def archLeaves {Q : ThermalReg c.F.W.thermalScale}
    (hd : p.t.reg.post = ampR c.X.post n ◇ Q)
    (hpre : ∀ l, (s l).x.toCell =
      run (MatrixIso.perm (X := row (A l)) (Y := c.X.post) fun i => (π l i).symm)
        (templates G (A l) fun j => (f l j : ℝ) * t))
    (ha : ∀ l, ∀ᶠ i in c.F.W.U,
      (p₀ i).Absolute ((raw) l i).val ∧ (p₀ i).Absolute ((raw) l i).inv)
    (he : ∀ l, ∀ᶠ i in c.F.W.U,
      (invG assocG ⨟ ((U₀) l ⨷ idG) ⨟ assocG :
        beltP P c.w.m ◇ (c.X.post ◇ ampR c.X.post n) ⇝ _).mat i =
      ((p₀ i).evalM ((raw) l i).val).submatrix (rel i) (rel i))
    (hp : ∀ l r, ∀ᶠ i in c.F.W.U, prep (enum i) l r =
      (rel i).permCongr (templatesPorts π cf n (l, some r) i)) :
    ArchLeaves S n f G c.X.post t A cf π Pr entry prep enum p₀ rel
      (templatesGate (U₀) (fun l => shearGate (π l) (cf l)) n) where
  g₀ l := sampled c (s l) θ z
  absolute := ha
  eval := he
  prep_eq := hp
  atoms l r := by
    have h := templatesGate_evaluated (W := c.F.W) (P := P) (m := c.w.m)
      (X := c.X.post) (P' := fun i => Pr (enum i)) (D := A) (U₀) π cf n p₀ rel (raw)
      (fun l => (ha l).mono fun _ hi => hi.1) he (l, some r)
    filter_upwards [h, hp l r] with i hi hi'
    rw [hi']
    exact hi
  clip l := by
    have h := templatesGate_evaluated (W := c.F.W) (P := P) (m := c.w.m)
      (X := c.X.post) (P' := fun i => Pr (enum i)) (D := A) (U₀) π cf n p₀ rel (raw)
      (fun l => (ha l).mono fun _ hi => hi.1) he (l, none)
    filter_upwards [h] with i hi
    have h₀ : (rel i).permCongr (templatesPorts π cf n (l, none) i) = 1 := by
      ext x
      simp [templatesPorts, ArchProducts.expansionPorts]
    rw [h₀, map_one, mul_one] at hi
    exact hi
  S := Q ◇ (c.Y ◇ p.q.reg).post
  j := layout (W := c.F.W) (X := c.X.post) hd (trays (A := c.X) (R := c.Y) c.join p.t p.q)
  s := cellO c.F.W Q ⊠ p.a.toCell
  link l := by
    rw [← hpre l]
    exact sampled_link S s θ hg hx hd l

end
end SectionConjecture.LogBound.LeafLinks
