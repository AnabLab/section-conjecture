import SectionConjecture.LogBound.SeedCategory.StratumTransfer
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Lifting the centre to the coefficient ring of an ordinary Laurent diagram

For #2721, StandardTree item 3. The coefficient ring R has a fixed finite presentation
over ℚ. Ordinary centres give ring maps φ into ℂ. At an internal centre we only need
the images of the coordinates to lie in the image of the chosen embedding τ. The
finitely many relations then hold in the source of τ, even when the centre is special.
The same lift works for any prescribed finite list of pivot coefficients.

In particular we do not transfer a homomorphism whose domain is the ordinary R.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open OAI.AlgebraicGeometry.ZilberPink Nonstandard
open MvPolynomial

private theorem nat_value (n : ℕ) :
    ∀ᵂ M, ∀ [BaseArith M], (✧((n : ℕ) : ℂ) : ★ ℂ) = (n : ★ ℂ) := by
  induction n with
  | zero =>
    eventually M =>
    intro _
    transfer
    simp
  | succ n ih =>
    eventually M =>
    intro _
    conv_rhs => rw [Nat.cast_succ, ← ‡ih]
    transfer
    simp

private theorem int_value (n : ℤ) :
    ∀ᵂ M, ∀ [BaseArith M], (✧((n : ℤ) : ℂ) : ★ ℂ) = (n : ★ ℂ) := by
  cases n with
  | ofNat n =>
    eventually M =>
    intro _
    change _ = ((n : ℤ) : ★ ℂ)
    conv_rhs => rw [Int.cast_natCast, ← ‡(nat_value n)]
    transfer
    simp
  | negSucc n =>
    eventually M =>
    intro _
    conv_rhs => rw [Int.cast_negSucc, ← ‡(nat_value (n+1))]
    transfer
    simp

private theorem rat_value (q : ℚ) :
    ∀ᵂ M, ∀ [BaseArith M], (✧((q : ℚ) : ℂ) : ★ ℂ) = (q : ★ ℂ) := by
  eventually M =>
  intro _
  conv_rhs => rw [Rat.cast_def, ← ‡(int_value q.num), ← ‡(nat_value q.den)]
  transfer
  exact Rat.cast_def q

variable {R ι : Type} [CommRing R]

private theorem polynomial_value {P : Type} (φ : P → R →+* ℂ) (π : MvPolynomial ι ℚ →+* R)
    (p : MvPolynomial ι ℚ) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ P) (f : MvPolynomial ι ℚ →+* ★ ℂ),
      (∀ j, f (X j) = ✧(φ i (π (X j)))) → f p = ✧(φ i (π p)) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    eventually M =>
    intro _ i f _
    have h := DFunLike.congr_fun (RingHom.ext_rat (f.comp C) (Rat.castHom (★ ℂ))) q
    change f (C q) = (q : ★ ℂ) at h
    rw [h, ← ‡(rat_value q)]
    transfer
    exact DFunLike.congr_fun (RingHom.ext_rat (Rat.castHom ℂ) ((φ i).comp (π.comp C))) q
  | add p q hp hq =>
    eventually M =>
    intro _ i f hx
    rw [map_add, ‡hp i f hx, ‡hq i f hx]
    transfer
    simp
  | mul_X p j hp =>
    eventually M =>
    intro _ i f hx
    rw [map_mul, ‡hp i f hx, hx j]
    transfer
    simp

/-- Relations need only be checked on generators of the ordinary defining ideal.
Any finite set of extra coefficients can be read at the same time. -/
theorem lift_at_centre {P : Type} [Finite ι] (φ : P → R →+* ℂ) (π : MvPolynomial ι ℚ →+* R)
    (hπ : Function.Surjective π) (S : Set R) (hS : S.Finite) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ P) {K : Type} [Field K] [CharZero K]
      (τ : K →+* ★ ℂ) (x : ι → K), (∀ j, τ (x j) = ✧(φ i (π (X j)))) →
      ∃ ψ : R →+* K, (∀ j, ψ (π (X j)) = x j) ∧ ∀ a ∈ S, τ (ψ a) = ✧(φ i a) := by
  classical
  have hsurj := hπ
  choose rep hrep using hsurj
  obtain ⟨s, hs, eq⟩ := Submodule.fg_def.mp (Ideal.fg_of_isNoetherianRing (RingHom.ker π))
  have zero : ∀ᵂ M, ∀ [BaseArith M] (i : ★ P), (✧(φ i 0) : ★ ℂ) = 0 := by
    eventually M =>
    intro _ i
    transfer
    simp
  have rel := (Filter.eventually_all_finite hs).mpr fun p _ => polynomial_value φ π p
  have read := (Filter.eventually_all_finite hS).mpr fun a _ => polynomial_value φ π (rep a)
  refine ((rel.and read).and zero).mono ?_
  intro M ev _ _ i K _ _ τ x hx
  let e := eval₂Hom (Rat.castHom K) x
  have he (j : ι) : e (X j) = x j := eval₂Hom_X' _ _ _
  have hcomp (j : ι) : (τ.comp e) (X j) = ✧(φ i (π (X j))) := by
    rw [RingHom.comp_apply, he, hx]
  have hker : RingHom.ker π ≤ RingHom.ker e := by
    rw [← eq]
    apply Submodule.span_le.mpr
    intro p hp
    have hp' : π p = 0 := by
      apply RingHom.mem_ker.mp
      rw [← eq]
      exact Submodule.subset_span hp
    have hv := ev.1.1 p hp i (τ.comp e) hcomp
    exact RingHom.mem_ker.mpr (τ.injective (hv.trans (by rw [hp', map_zero τ]; exact ev.2 i)))
  let g : {g : MvPolynomial ι ℚ →+* K // RingHom.ker π ≤ RingHom.ker g} := ⟨e, hker⟩
  let ψ := π.liftOfSurjective hπ g
  have lift (p : MvPolynomial ι ℚ) : ψ (π p) = e p := π.liftOfSurjective_comp_apply hπ g p
  refine ⟨ψ, fun j => (lift _).trans (he j), ?_⟩
  intro a ha
  have hv := ev.1.2 a ha i (τ.comp e) hcomp
  rw [RingHom.comp_apply, ← lift, hrep] at hv
  exact hv

/-- In particular the lift is common to all filtration steps and all finite tests
with this coordinate vector. -/
theorem lift_at_centre_unique {K : Type} [Field K] (π : MvPolynomial ι ℚ →+* R)
    (hπ : Function.Surjective π) {ψ ψ' : R →+* K}
    (he : ∀ j, ψ (π (X j)) = ψ' (π (X j))) : ψ = ψ' := by
  have hc : ψ.comp π = ψ'.comp π := MvPolynomial.ringHom_ext
    (fun q => DFunLike.congr_fun (RingHom.ext_rat ((ψ.comp π).comp C)
      ((ψ'.comp π).comp C)) q) he
  ext a
  obtain ⟨p, rfl⟩ := hπ a
  exact DFunLike.congr_fun hc p

open scoped LaurentSeries PowerSeries
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
open SectionConjecture.LogBound.Active.Stage (test)

/-- Read the ordinary arrows of a marked diagram at all the picks. The lift is
determined by one coordinate vector and works for every marking with those twisted
coordinates. Neither finiteness of the pick type nor genericity is required. -/
theorem lift_at_marks {P : Type} [Finite ι] (φ : P → R →+* ℂ)
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π) (S : Set R) (hS : S.Finite) :
    ∀ᵂ M, ∀ [BaseArith M] {Pick K : Type} [Nonempty Pick] [Field K] [CharZero K]
      (τ : Pick → K →+* ★ ℂ) (mark : Pick → ★ P) (x : ι → K),
      (∀ p j, τ p (x j) = ☆(φ ⬡(mark p) (π (X j)))) →
      ∃ ψ : R →+* K, (∀ j, ψ (π (X j)) = x j) ∧
        ∀ p, ∀ a ∈ S, τ p (ψ a) = ☆(φ ⬡(mark p) a) := by
  refine (lift_at_centre φ π hπ S hS).mono ?_
  intro M h _ _ Pick K hp _ _ τ mark x hx
  obtain ⟨p⟩ := hp
  obtain ⟨ψ, hψ, -⟩ := h (mark p) (τ p) x (hx p)
  refine ⟨ψ, hψ, fun q => ?_⟩
  obtain ⟨θ, hθ, read⟩ := h (mark q) (τ q) x (hx q)
  have eq : ψ = θ := lift_at_centre_unique π hπ fun j => (hψ j).trans (hθ j).symm
  exact eq.symm ▸ read

/-- The specialization comparison of #3813 with only the coordinates of the chart
specified. The homomorphism is obtained before the step, flag and pivot are chosen.
No injectivity of the chart evaluation or common choice of pivot is required. -/
theorem sp_of_coordinates [Finite ι] [IsNoetherianRing R]
    {m n r : Type} [Fintype m] [Fintype n] [Fintype r]
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π)
    (f : Matrix m n R) (A : Matrix n r R⟦X⟧) (φ : ℕ → R →+* ℂ) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ) {K : Type} [Field K] [CharZero K]
      (τ : K →+* ★ ℂ) (x : ι → K), (∀ j, τ (x j) = ✧(φ i (π (X j)))) →
      ∃ ψ : R →+* K, (∀ j, ψ (π (X j)) = x j) ∧
      ∀ (F : ModuleFlag K⸨X⸩ n) (j : ℤ),
        F j = Submodule.span K⸨X⸩ (Set.range fun t a => spec ψ A a t) →
        ∃ (k ν : ℕ) (I : Fin k → m) (J : Fin k → r),
          test {l | OnStratum (f.map (algebraMap R R⟦X⟧) * A) (φ l) k ν I J} i ∧
          (ModuleFlag.map (castL (f.map ψ)) F).sp.vecScale τ j = Submodule.span (★ ℂ)
            (Set.range fun t a =>
              (✧(pivotVec (f.map (algebraMap R R⟦X⟧) * A) (φ i) ν I J t a) : ★ ℂ)) := by
  obtain ⟨S, hS, step⟩ := sp_vecScale_transfer f A φ
  have lift := lift_at_centre φ π hπ S hS
  eventually M =>
  intro _ i K _ _ τ x hx
  obtain ⟨ψ, hψ, read⟩ := ‡lift i τ x hx
  exact ⟨ψ, hψ, ‡step i τ ψ read⟩

end SectionConjecture.LogBound.SeedCategory.Pivot
