import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.PartI.Defect
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.Complex

/-!
# First jets on the special fibre (#734, Lemma 2.3 `lem:firstjet`, weak form)

Draft §2, `intnorms.tex` l.232–311. For a smooth scheme `𝒵` over `O_k` (`k/ℚ_p` finite and
unramified), `jet(𝒵)` is the scheme over `F̄_p` representing `R ↦ 𝒵(W₂(R))`, through a residue
embedding and its unramified Witt lift `O_k → W(F̄_p)`. Lemma 2.3: "In `jet(𝒜)` the scheme
`jet(𝒳) ∩ [p] jet(𝒜)` is finite, with the second factor the scheme-theoretic image."

The proof of Lemma 2.5 (l.383–410) uses only a consequence for the jets of points
`V(t) = [p]·([M p^{n-1}] U(t))` over `F̄_p[[t]]/(t^N)`. Such a point lies in the image of `[p]` on
points, and the lemma is applied through "`V(t) mod p` takes its residual value in a fixed finite
set and is constant to order at least `N/c` in `t`, with `c` fixed". `LocalCover.firstJet` states
exactly this consequence, for points over `R = F̄_p[t]/(t^N)`, which needs no jet scheme. It
follows from Lemma 2.3: a finite `F̄_p`-scheme has finitely many points, and its local rings are
killed by a fixed power `c` of their maximal ideals. A map from `Spec R` sends the maximal
ideal to elements `f` with `f^c = 0`, that is, into `(t^{⌈N/c⌉})`.

* `wittZero R : W₂(R) → R` is the zeroth Witt coordinate, induced by `WittVector.constantCoeff`.
* `truncPoly p N = F̄_p[t]/(t^N)`, with `truncPolyMap` for `m ≤ N`.
* `jetBase θ N : O_k → W(F̄_p) → W(F̄_p[t]/(t^N)) → W₂(F̄_p[t]/(t^N))` is the structure map of
  `W₂(R)`-points, for a ring map `θ : O_k → W(F̄_p)`. Every such `θ` is the Witt lift of a
  residue embedding: it kills `p` after `W(F̄_p) → F̄_p`, and `O_k/p` is the residue field
  because `k` is unramified.

Searched Mathlib, TauCeti and OAI: Mathlib has (truncated) Witt vectors, but none of them has
Greenberg functors or arithmetic jet spaces.
-/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Polynomial

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

/-- The zeroth Witt coordinate `W₂(R) → R`, a ring map. -/
def wittZero (R : Type) [CommRing R] : TruncatedWittVector p 2 R →+* R :=
  (WittVector.truncate 2).liftOfSurjective (WittVector.truncate_surjective p 2 R)
    ⟨WittVector.constantCoeff, fun x hx ↦ by
      rw [RingHom.mem_ker] at hx ⊢
      have h := WittVector.coeff_truncate (n := 2) x 0
      rw [hx, TruncatedWittVector.coeff_zero] at h
      exact h.symm⟩

/-- `F̄_p[t]/(t^N)`. -/
abbrev truncPoly (N : ℕ) : Type := F̄[X] ⧸ Ideal.span {(X : F̄[X]) ^ N}

/-- The quotient map `F̄_p[t]/(t^N) → F̄_p[t]/(t^m)` for `m ≤ N`. -/
def truncPolyMap {m N : ℕ} (h : m ≤ N) : truncPoly p N →+* truncPoly p m :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow X h))

variable {O : Type} [CommRing O]

/-- The structure map `O → W(F̄_p) → W(F̄_p[t]/(t^N)) → W₂(F̄_p[t]/(t^N))` of jets over
`F̄_p[t]/(t^N)`, for a Witt lift `θ : O → W(F̄_p)`. -/
def jetBase (θ : O →+* WittVector p F̄) (N : ℕ) :
    O →+* TruncatedWittVector p 2 (truncPoly p N) :=
  (WittVector.truncate 2).comp ((WittVector.map (algebraMap F̄ (truncPoly p N))).comp θ)

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
  [IsScalarTower ℚ_[p] k ℂ_[p]] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **First jets, in the form used for Lemma 2.5** (`lem:firstjet`, draft §2 l.251–311). Let `p` be
odd, `k/ℚ_p` finite unramified, `X/k` of genus `g ≥ 2` with good models `𝒳 → 𝒜` over `O_k`,
and `θ : O_k → W(F̄_p)` a Witt lift. There are a finite set `S` of `F̄_p`-points of `𝒜` and
`c` such that, whenever `(c + 1) m ≤ N`, the following holds. For `Q ∈ 𝒜(W₂(F̄_p[t]/(t^N)))` with
`[p] Q` on `𝒳`, the image of `[p] Q` in `𝒜(F̄_p[t]/(t^m))` is the constant point of some `s ∈ S`.

Proof in the draft: `jet(𝒳) → X₀` is a torsor under `F^* T_{X₀^{(p)}}` without sections, even on
finite covers, so `jet(𝒳)` contains no complete curve. The image of `[p]` on `jet(𝒜)` is proper,
so `jet(𝒳) ∩ [p] jet(𝒜)` is finite. -/
theorem firstJet (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄) :
    ∃ (S : Finset (Spec (.of F̄) ⟶ 𝒢.jac.sch.left)) (c : ℕ),
      ∀ (N m : ℕ) (hmN : (c + 1) * m ≤ N) (Q : 𝒢.jac.PointOf (jetBase p θ N)),
        (∃ x : Spec (.of (TruncatedWittVector p 2 (truncPoly p N))) ⟶ 𝒢.curve.sch.left,
          x ≫ 𝒢.abel.left = (Additive.toMul (p • Q)).left) →
        ∃ s ∈ S,
          Spec.map (CommRingCat.ofHom ((truncPolyMap p (le_trans (Nat.le_mul_of_pos_left m
              (Nat.succ_pos c)) hmN)).comp (wittZero p (truncPoly p N)))) ≫
            (Additive.toMul (p • Q)).left =
          Spec.map (CommRingCat.ofHom (algebraMap F̄ (truncPoly p m))) ≫ s := by
  sorry

end SectionConjecture.LocalCover
