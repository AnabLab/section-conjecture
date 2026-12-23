import SectionConjecture.LogBound.Division.Multiplication

/-!
# The division pullback on points over arbitrary algebras

In (12.6) the vertical shift is the discrepancy of two lifts in
the vector extension. Express it as an equality in the extension,
so that the formula is valid on nonreduced algebras and compatible
with every base change. The independent logarithm slots are shifted
by one when they are included in the ambient affine embedding.
-/

open SAV

namespace SectionConjecture.LogBound.Division

open AV Vertical Vertical.Family

noncomputable section

variable {k R S : Type} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  {G : AbVar k} {O : OriginChart G} {σ ρ : Type} {n D : ℕ}

/-- A group chart point, the horizontal log slots and the vertical
log slots. The latter two are independent of the group variables. -/
structure Tuple (O : OriginChart G) (ρ : Type) (n : ℕ) (R : Type) [CommRing R] [Algebra k R] where
  q : O.R →ₐ[k] R
  z : ρ → R
  v : Fin n → R

namespace Tuple

/-- The tuple x of Lemma 12.2, with any list of regular chart entries. -/
def entries (x : Tuple O ρ n R) (u : σ → O.R) : σ ⊕ ρ ⊕ Fin n → R :=
  Sum.elim (x.q ∘ u) (Sum.elim (fun i => 1 + x.z i) (fun i => 1 + x.v i))

/-- Evaluate all slots under one algebra map. -/
def map (f : R →ₐ[k] S) (x : Tuple O ρ n R) : Tuple O ρ n S :=
  ⟨f.comp x.q, f ∘ x.z, f ∘ x.v⟩

theorem map_entries (f : R →ₐ[k] S) (x : Tuple O ρ n R) (u : σ → O.R) :
    (map f x).entries u = f ∘ x.entries u := by
  funext i
  rcases i with i | i | i <;> simp [map, entries]

/-- Including algebra generators in the embedding makes the
tuple recoverable over all rings, including the dual numbers. -/
theorem injective (u : σ → O.R) (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    Function.Injective (fun x : Tuple O ρ n R => x.entries u) := by
  rintro ⟨q, z, v⟩ ⟨q', z', v'⟩ h
  have hq : q = q' := by
    apply AlgHom.ext_of_adjoin_eq_top hu
    rintro _ ⟨i, rfl⟩
    exact congrFun h (.inl i)
  have hz : z = z' := funext fun i =>
    add_left_cancel (show 1 + z i = 1 + z' i from congrFun h (.inr (.inl i)))
  have hv : v = v' := funext fun i =>
    add_left_cancel (show 1 + v i = 1 + v' i from congrFun h (.inr (.inr i)))
  rw [hq, hz, hv]

end Tuple

variable {V : Family G n} {s : V.Normalized O}

/-- The relation between the input and output in (12.6). -/
structure Maps (s : V.Normalized O) (D : ℕ) (x y : Tuple O ρ n R) : Prop where
  point : D • G.map x.q (chartPoint O) = G.map y.q (chartPoint O)
  horizontal : D • x.z = y.z
  vertical : V.ι R (y.v - D • x.v) = V.map y.q s.val - D • V.map x.q s.val

namespace Maps

variable {x y : Tuple O ρ n R}

/-- The correction term commutes with evaluation, without any choice
of a splitting besides the given section. -/
theorem map (h : Maps s D x y) (f : R →ₐ[k] S) : Maps s D (x.map f) (y.map f) where
  point := by
    change D • G.map (f.comp x.q) _ = G.map (f.comp y.q) _
    rw [G.map_comp, G.map_comp, ← map_nsmul, h.point]
  horizontal := by
    change D • (f ∘ x.z) = f ∘ y.z
    rw [← h.horizontal]
    funext i
    simp
  vertical := by
    have he := congrArg (V.map f) h.vertical
    rw [V.vector, map_sub, map_nsmul, V.comp, V.comp] at he
    have hv : f ∘ (y.v - D • x.v) = (y.map f).v - D • (x.map f).v := by
      funext i
      simp [Tuple.map]
    rw [hv] at he
    exact he

open Infinitesimal

variable {K : Type} [Field K] [Algebra k K]

/-- No loss of vertical or horizontal information in the linear
coefficient D. The dual-number ring itself need not be a field. -/
theorem scalar (hd : (D : K) ≠ 0) {ι : Type} {a b : ι → Dual K}
    (he : D • a = D • b) : a = b := by
  have hu : IsUnit (D : Dual K) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (base K K (D : Dual K))
    rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr hd
  funext i
  apply hu.mul_right_inj.mp
  simpa only [Pi.smul_apply, nsmul_eq_mul] using congrFun he i

/-- Injectivity on the tangent vectors to the whole pullback (12.6),
including the section discrepancy and the logarithm coordinates. -/
theorem cancel [CharZero K] (hd : (D : K) ≠ 0) {x x' y : Tuple O ρ n (Dual K)}
    (h : Maps s D x y) (h' : Maps s D x' y)
    (hb : x.map (base k K) = x'.map (base k K)) : x = x' := by
  have hq : x.q = x'.q := by
    apply Infinitesimal.injective O
    apply Infinitesimal.cancel hd _ (h.point.trans h'.point.symm)
    have he : (base k K).comp x.q = (base k K).comp x'.q := congrArg Tuple.q hb
    rw [← G.map_comp, ← G.map_comp, he]
  have hz : x.z = x'.z := scalar hd (h.horizontal.trans h'.horizontal.symm)
  have hv : x.v = x'.v := by
    apply scalar hd
    have he := h.vertical
    rw [hq, ← h'.vertical] at he
    exact sub_right_inj.mp (V.injective _ he)
  cases x
  cases x'
  simp only [Tuple.mk.injEq]
  exact ⟨hq, hz, hv⟩

end Maps

end
end SectionConjecture.LogBound.Division
