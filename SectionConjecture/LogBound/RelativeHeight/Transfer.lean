import SectionConjecture.LogBound.Division.Numerators
import SectionConjecture.LogBound.Division.Tower
import SectionConjecture.LogBound.RelativeHeight.Roots
import SectionConjecture.LogBound.RelativeHeight.Tangent

/-!
# Transfer a division equation to sequences

For Lemma 12.2 (`lem:equations`) the fixed chart formula works
over arbitrary algebras. Apply it over the entire product before
passing to the ultrapower. This avoids assuming that a group
variety preserves products of rings.
-/

open SAV MvPolynomial
open Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace SectionConjecture.LogBound.RelativeHeight

noncomputable section

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {U : Ultrafilter ℕ} {b : ℕ → ℝ}

open AV Vertical Vertical.Family Division

variable {k σ ρ : Type} [Field k] [Algebra k K]
  {G : AbVar k} {O : OriginChart G} {u : σ → O.R} {n : ℕ}
  {V : Family G n} {s : V.Normalized O} {F : Formula k σ n}

/-- Assemble the components of a tuple in the product ring. -/
def collect (x : ℕ → Tuple O ρ n K) : Tuple O ρ n (ℕ → K) :=
  ⟨AlgHom.pi (fun i => (x i).q), fun j i => (x i).z j, fun j i => (x i).v j⟩

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
/-- On the fixed open, apply the formula over the product ring.
Uniqueness identifies the result at each coordinate. -/
theorem product {D : ℕ} (hF : Formula.Computes s u D F)
    (x y : ℕ → Tuple O ρ n K) (hx : ∀ i, IsUnit (aeval ((x i).q ∘ u) F.den))
    (hy : ∀ i, Maps s D (x i) (y i)) :
    Maps s D (collect x) (collect y) := by
  let e := Pi.evalAlgHom k (fun _ : ℕ => K)
  have h : IsUnit (aeval ((collect x).entries u) (F.bottom ρ)) := by
    rw [Formula.bottom_eval]
    apply Pi.isUnit_iff.mpr
    intro i
    change IsUnit (e i (aeval _ _))
    rw [comp_aeval_apply]
    exact hx i
  obtain ⟨a, ha, _⟩ := Formula.realize hF (collect x) h
  have he (i) : a.map (e i) = y i := (ha.map (e i)).unique (hy i)
  have he' : a = collect y := by
    cases a with
    | mk q z v =>
      apply Tuple.mk.injEq _ _ _ _ _ _ |>.mpr
      refine ⟨?_, ?_, ?_⟩
      · ext r i
        exact DFunLike.congr_fun (congrArg Tuple.q (he i)) r
      · funext j i
        exact congrFun (congrArg Tuple.z (he i)) j
      · funext j i
        exact congrFun (congrArg Tuple.v (he i)) j
  rwa [he'] at ha

/-- Height control of every target entry implies height control
of every source entry, including the shifted logarithms. -/
theorem reverse {D : ℕ} (hD : 0 < D) (hF : Formula.Computes s u D F)
    (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (x y : ℕ → Tuple O ρ n K) (hx : ∀ i, IsUnit (aeval ((x i).q ∘ u) F.den))
    (hy : ∀ i, Maps s D (x i) (y i)) (hb : ∀ i, 1 ≤ b i)
    (hc : ∀ j, Controlled b (seqGerm U (fun i => (y i).entries u j)))
    (j : Slots σ ρ n) : Controlled b (seqGerm U (fun i => (x i).entries u j)) := by
  let := ultraGermCharZero (A := K) U
  let := ((constGerm U).comp (algebraMap k K)).toAlgebra
  let g : (ℕ → K) →ₐ[k] UltraGerm U K :=
    { toRingHom := Germ.coeRingHom _
      commutes' := fun _ => rfl }
  have hk (a) : algebraMap k (UltraGerm U K) a ∈ field U K hb :=
    constant hb U (algebraMap k K a)
  have he (z : ℕ → Tuple O ρ n K) (l) : ((collect z).map g).entries u l =
      seqGerm U (fun i => (z i).entries u l) := by
    rw [Tuple.map_entries]
    rcases l with l | l | l <;> rfl
  have hd : (D : UltraGerm U K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [← he x j]
  apply closed hb
  apply algebraic hk hu hd ((product hF x y hx hy).map g) _ j
  intro l
  rw [he]
  exact hc l

end
end SectionConjecture.LogBound.RelativeHeight
