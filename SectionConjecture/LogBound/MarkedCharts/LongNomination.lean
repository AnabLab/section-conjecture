import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.Branches
import SectionConjecture.LogBound.MarkedCharts.LevelFactors

/-!
# Extending the prescribed short marking on both lifts

Trmark 386–395. Lift the generator just once. Independently extend
the point roots to the long level on each side before embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open TorusActions

variable {K : Type} [Field K] [IsAlgClosed K]
    {I : Type} {b l : ℕ}

private theorem takeRoot (z : Kˣ) (n : ℕ) : ∃ r : Kˣ, r ^ (2 ^ n : ℕ) = z := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (z : K) (by positivity : 0 < (2 ^ n : ℕ))
  have h : v ≠ 0 := fun e => z.ne_zero (by rw [← hv, e, zero_pow (by positivity)])
  exact ⟨Units.mk0 v h, Units.ext (by simpa using hv)⟩

/-- Fix the same lift of the short generator on both sides, including
the trivial short level. The half power is the equation of the cover. -/
theorem extend_generator {z : Kˣ} (hz : IsPrimitiveRoot z (2 ^ l)) (hl : l ≤ b + 1) :
    ∃ ζ : Kˣ, ζ ^ (2 ^ b : ℕ) = -1 ∧ ζ ^ (2 ^ (b + 1 - l) : ℕ) = z := by
  cases l with
  | zero =>
    obtain ⟨ζ, hζ⟩ := takeRoot (-1 : Kˣ) b
    have e : z = 1 := by simpa using hz.pow_eq_one
    exact ⟨ζ, hζ, by rw [Nat.sub_zero, pow_succ, pow_mul, hζ, e]; simp⟩
  | succ l =>
    obtain ⟨ζ, hζ⟩ := takeRoot z (b + 1 - (l + 1))
    refine ⟨ζ, ?_, hζ⟩
    have h : IsPrimitiveRoot (z ^ (2 ^ l : ℕ)) 2 :=
      hz.pow (by positivity) (pow_succ 2 l)
    have e : z ^ (2 ^ l : ℕ) = -1 :=
      Units.ext (IsPrimitiveRoot.coe_units_iff.mpr h).eq_neg_one_of_two_right
    rw [← e, ← hζ, ← pow_mul, ← pow_add, show b + 1 - (l + 1) + l = b by omega]

/-- Choose all coordinate roots over the original algebraic closure.
The long level is fixed before any continuation or reduction. -/
theorem extend_points {y : I → Kˣ} (a : Endpoint (2 ^ l) y) (hl : l ≤ b + 1) :
    ∃ r : I → Kˣ, (∀ i, r i ^ (2 ^ (b + 1) : ℕ) = y i) ∧
      ∀ i, r i ^ (2 ^ (b + 1 - l) : ℕ) = a.r i := by
  choose r hr using fun i => takeRoot (a.r i) (b + 1 - l)
  refine ⟨r, fun i => ?_, hr⟩
  rw [← a.power i, ← hr i, ← pow_mul, ← pow_add, Nat.sub_add_cancel hl]

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings PadicSchanuel.Radicals
open EtalePathAction (Line)

variable {R N : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1))))) (u : I → Rˣ)
    {a : R →+* K} (g : ∀ n, Sol a (F n).A)

/-- At a tame finite place the long principal branch reduces to the
specified short principal branch. -/
theorem reduce_branch {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) (odd : v 2 = 1)
    {z t r : ℂ} (ht : Branch (2 ^ (b + 1)) v z t) (hr : Branch (2 ^ l) v z r)
    (hl : l ≤ b + 1) : t ^ (2 ^ (b + 1 - l) : ℕ) = r := by
  apply Branch.unique _ hr
  refine Branch.of_finite hv (by simp [odd]) hr.small ?_ (near_pow hv (ht.finite hv) _)
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hl, ht.pow]

/-- Nominate before any embedding. Given the evaluated coordinates
and the short local radicals, produce the long principal increments
and the actual readings after continuation, with the original system
sections unchanged at the centre. Use the same `ζ` on both sides. -/
theorem from_short (ζ : Kˣ) (hz : ζ ^ (2 ^ b : ℕ) = -1)
    (s : Endpoint (2 ^ l) (fun i => Units.map a.toMonoidHom (u i))) (hl : l ≤ b + 1) :
    ∃ t : Frames (family F u) a, (∀ n, t (.inl n) = g n) ∧
      ∀ (σ : K →+* ℂ) (y : R →+* ℂ) (w : Line (σ.comp a) y)
        (v : AbsoluteValue ℂ ℝ), IsNonarchimedean v → v 2 = 1 →
      ∀ z r : I → ℂ, (∀ i, Branch (2 ^ l) v (z i) (r i)) →
        (∀ i, σ (a (u i)) * (1 + z i) = y (u i)) →
      ∃ (δ : I → ℂˣ) (hδ : ∀ i, Units.map (σ.comp a).toMonoidHom (u i) *
          δ i ^ (2 ^ (b + 1) : ℕ) = Units.map y.toMonoidHom (u i)),
        let f := transport F u δ w hδ (fun j => (t j).map σ)
        let e := (roots F u y).atLevel hl f
        (∀ i, Branch (2 ^ (b + 1)) v (z i) (δ i)) ∧
        (e.ζ : ℂ) = σ (ζ ^ (2 ^ (b + 1 - l) : ℕ)) ∧
        ∀ i, (e.r i : ℂ) = σ (s.r i) * r i := by
  have hz' : ζ ^ (2 ^ b : ℕ) = Units.map a.toMonoidHom (-1 : Rˣ) := by
    rw [hz]
    apply Units.ext
    change -1 = a (-1)
    simp
  obtain ⟨p, hp, he⟩ := extend_points s hl
  refine ⟨nominate F u g ζ hz' p hp, fun _ => rfl, ?_⟩
  intro σ y w v hv odd z r hr hy
  have H (i : I) := branchRoot_spec (N := 2 ^ (b + 1))
    (Or.inr ⟨hv, by simp [odd]⟩) (hr i).small
  let δ (i : I) : ℂˣ := Units.mk0 _ (H i).ne
  have hδ (i : I) : Units.map (σ.comp a).toMonoidHom (u i) *
      δ i ^ (2 ^ (b + 1) : ℕ) = Units.map y.toMonoidHom (u i) := by
    apply Units.ext
    change σ (a (u i)) * branchRoot (2 ^ (b + 1)) v (z i) ^ (2 ^ (b + 1) : ℕ) = _
    rw [(H i).pow]
    exact hy i
  refine ⟨δ, hδ, fun i => H i, ?_, ?_⟩
  · rw [(nominated F u g ζ hz' p hp σ w δ hδ hl).1, Units.val_pow_eq_pow_val, map_pow]
    rfl
  · intro i
    rw [(nominated F u g ζ hz' p hp σ w δ hδ hl).2, mul_pow, ← map_pow, he]
    exact congrArg (σ (s.r i) * ·) (reduce_branch hv odd (H i) (hr i) hl)

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
