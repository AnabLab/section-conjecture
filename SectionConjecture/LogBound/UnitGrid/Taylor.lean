import SectionConjecture.LogBound.UnitGrid.Minor
import SectionConjecture.LogBound.UnitGrid.Power

/-!
# Transport of integral interpolation identities

Lemma 23.3 (`lem:mass`), the proof of (23.6). The choice of
square minor is independent of the target Taylor coefficient.
After extending scalars even the coefficients of the input
polynomial can be arbitrary.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

open Matrix
variable {n D : ℕ} {K R I : Type} [CommRing R] [CommRing K]

/-- Row of the linear functional taking one Taylor coefficient. -/
def row (D : ℕ) (x : Fin n → R) (a : Fin n →₀ ℕ) (j : Power n D) : R :=
  (shift x (monomial j.val 1)).coeff a

theorem row_map (φ : R →+* K) (x : Fin n → R) (a : Fin n →₀ ℕ) :
    φ ∘ row D x a = row D (φ ∘ x) a := by
  funext j
  simp only [Function.comp_apply, row, ← MvPolynomial.coeff_map,
    map_shift, map_monomial, map_one]

theorem row_dot (x : Fin n → R) (a : Fin n →₀ ℕ) (v : Power n D → R) :
    row D x a ⬝ᵥ v = (shift x (Power.pack v)).coeff a := by
  rw [dotProduct, Power.pack, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : monomial j.val (v j) = C (v j) * monomial j.val 1 := by
    rw [C_mul_monomial, mul_one]
  rw [h, map_mul, shift_C, coeff_C_mul, mul_comm]
  rfl

/-- A family of Taylor coefficient tests on the source grid. -/
def samples (D : ℕ) (z : I → Fin n → R) (a : I → Fin n →₀ ℕ) : Matrix I (Power n D) R :=
  Matrix.of fun i => row D (z i) (a i)

theorem samples_apply (φ : R →+* K) (z : I → Fin n → R) (a : I → Fin n →₀ ℕ)
    (v : Power n D → K) (i : I) :
    ((samples D z a).map φ *ᵥ v) i = (shift (φ ∘ z i) (Power.pack v)).coeff (a i) := by
  change (φ ∘ row D (z i) (a i)) ⬝ᵥ v = _
  rw [row_map, row_dot]

/-- Transport a row identity over R to every K-polynomial of
the prescribed degree. -/
theorem row_identity (φ : R →+* K) (z : I → Fin n → R) (a : I → Fin n →₀ ℕ)
    (x : Fin n → R) (b : Fin n →₀ ℕ) (e : Power n D → I) (c : Power n D → R)
    (h : c ᵥ* (samples D z a).submatrix e id = row D x b)
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ D) :
    (shift (φ ∘ x) P).coeff b =
      ∑ j, φ (c j) * (shift (φ ∘ z (e j)) P).coeff (a (e j)) := by
  let B := (samples D z a).submatrix e id
  let v (j : Power n D) := P.coeff j.val
  have hh : (φ ∘ c) ᵥ* B.map φ = row D (φ ∘ x) b := by
    rw [← row_map]
    funext j
    rw [← RingHom.map_vecMul]
    exact congrArg φ (congrFun h j)
  rw [← show Power.pack v = P from Power.pack_coeff P hP,
    ← row_dot, ← hh, ← dotProduct_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => congrArg (φ (c j) * ·) (samples_apply φ z a v (e j))

variable [IsLocalRing R] {L : ℕ}

/-- Short integral recovery from the Taylor coefficients of order
less than m. The list of rows is shared for all x and b. -/
theorem taylor_recovery (φ : R →+* K) (u : Fin n → Fin L → R)
    (hu : ∀ i, Function.Injective (IsLocalRing.residue R ∘ u i))
    (s : Finset (Fin n → Fin L)) (m D : ℕ) (hn : 0 < n) (hL : 0 < L)
    (hs : D * L ^ (n-1) < s.card * m) :
    ∃ (z : Power n D → Fin n → Fin L) (a : Power n D → Fin n →₀ ℕ),
      (∀ j, z j ∈ s) ∧ (∀ j, order (a j) < m) ∧
      ∀ (x : Fin n → R) (b : Fin n →₀ ℕ), ∃ c : Power n D → R,
        ∀ P : MvPolynomial (Fin n) K, P.totalDegree ≤ D →
          (shift (φ ∘ x) P).coeff b =
            ∑ j, φ (c j) * (shift (fun i => φ (u i (z j i))) P).coeff (a j) := by
  let I := ↥s × Power n (m-1)
  let w (i : I) (k : Fin n) := u k (i.1.val k)
  let a (i : I) := i.2.val
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hs
  have hk (v : Power n D → IsLocalRing.ResidueField R)
      (h : (samples D w a).map (IsLocalRing.residue R) *ᵥ v = 0) : v = 0 := by
    apply Power.pack_inj
    by_contra hp
    have hd := Nat.mul_le_mul_right (L ^ (n-1)) (Power.degree_pack v)
    obtain ⟨y, hy, d, hdm, he⟩ := detects _ hp _ hu s m hn hL (hd.trans_lt hs)
    let i : I := (⟨y, hy⟩, ⟨d, by omega⟩)
    exact he ((samples_apply (IsLocalRing.residue R) w a v i).symm.trans (congrFun h i))
  obtain ⟨e, he⟩ := recover _ hk
  refine ⟨fun j => (e j).1.val, a ∘ e, fun j => (e j).1.property, ?_, ?_⟩
  · intro j
    exact lt_of_le_of_lt (e j).2.le (by omega)
  · intro x b
    obtain ⟨c, hc⟩ := he (row D x b)
    exact ⟨c, row_identity φ w a x b e c hc⟩

end
end SectionConjecture.LogBound.UnitGrid
