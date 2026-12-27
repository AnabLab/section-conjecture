import SectionConjecture.LogBound.MovingGates.Route

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison
open MarkedCharts

private theorem map_finRange_outer {A : Type} {n : ℕ} (f : Fin (n + 2) → A) :
    (List.finRange (n + 2)).map f =
      f 0 :: (((List.finRange n).map fun i => f i.castSucc.succ) ++ [f (Fin.last (n + 1))]) := by
  rw [List.finRange_succ (n := n + 1), List.finRange_succ_last (n := n)]
  simp only [List.map_cons, List.map_append, List.map_map, List.map_nil,
    Function.comp_def, Fin.succ_last]

/-- On a closed marked path with trivial endpoint shears, the fixed interior markings and
shears determine a matrix in each direction. The full transports are obtained by adjoining
the two steps meeting the moving marking in the order of transport. This is the endpoint variation in
`trcal.tex` l.289–312 and the marked-loop construction in `trmark.tex` l.269–304. -/
theorem exists_forward_backward_middle {S : Bottom} {M : MarkedChart S}
    {X R : Type} [Fintype X] [DecidableEq X] [CommRing R]
    (C : qbar →+* R) (ρ : M.G → Equiv.Perm X) (D m n : ℕ)
    (shear : Fin (n + 3) → Equiv.Perm X) (hfirst : shear 0 = 1)
    (hlast : shear (Fin.last (n + 2)) = 1) (v : Fin (n + 1) → M.F.A →+* R) :
    ∃ A B : Matrix (X × Fin D) (X × Fin D) R,
      ∀ (γ : Fin (n + 3) → M.F.A →+* R) (y : M.F.A →+* R),
        γ 0 = y → γ (Fin.last (n + 2)) = y →
        (∀ i : Fin (n + 1), γ (i.castSucc.succ) = v i) →
        forward C ρ D m shear γ =
          step C ρ D m (v (Fin.last n)) y * A * step C ρ D m y (v 0) ∧
        backward C ρ D m shear γ =
          step C ρ D m (v 0) y * B * step C ρ D m y (v (Fin.last n)) := by
  let mid (i : Fin (n + 1)) : Fin (n + 3) := i.castSucc.succ
  refine ⟨forward C ρ D m (shear ∘ mid) v, backward C ρ D m (shear ∘ mid) v, ?_⟩
  intro γ y hγfirst hγlast hγmid
  change ∀ i, γ (mid i) = v i at hγmid
  have hzero : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := Fin.ext rfl
  have hnear : (0 : Fin (n + 2)).succ = mid 0 := Fin.ext rfl
  have hfar : (Fin.last (n + 1)).castSucc = mid (Fin.last n) := Fin.ext rfl
  have hmidLeft (i : Fin n) : (i.castSucc.succ).castSucc = mid i.castSucc := Fin.ext rfl
  have hmidRight (i : Fin n) : (i.castSucc.succ).succ = mid i.succ := Fin.ext rfl
  have hone : (shearMat D (1 : Equiv.Perm X) : Matrix (X × Fin D) (X × Fin D) R) = 1 := by
    change ((Equiv.refl (X × Fin D)).toPEquiv.toMatrix :
      Matrix (X × Fin D) (X × Fin D) R) = 1
    rw [Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  constructor
  · let f (i : Fin (n + 2)) :=
      shearMat D (shear i.succ) * step C ρ D m (γ i.castSucc) (γ i.succ)
    have hstart : f 0 = shearMat D (shear (mid 0)) * step C ρ D m y (v 0) := by
      dsimp only [f]
      rw [hzero, hnear, hγfirst, hγmid]
    have hend : f (Fin.last (n + 1)) = step C ρ D m (v (Fin.last n)) y := by
      dsimp only [f]
      rw [Fin.succ_last, hfar, hlast, hone, one_mul, hγmid, hγlast]
    have hmid : (fun i : Fin n => f i.castSucc.succ) =
        (fun i => shearMat D (shear (mid i.succ)) * step C ρ D m (v i.castSucc) (v i.succ)) := by
      funext i
      dsimp only [f]
      rw [hmidLeft, hmidRight, hγmid i.castSucc, hγmid i.succ]
    change ((List.finRange (n + 2)).map f).reverse.prod * shearMat D (shear 0) = _
    rw [map_finRange_outer, hmid, hstart, hend, hfirst, hone]
    simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
      List.prod_append, List.prod_singleton, mul_one, forward, Function.comp_apply, mul_assoc]
  · let b (i : Fin (n + 2)) :=
      shearMat D (shear i.castSucc)⁻¹ * step C ρ D m (γ i.succ) (γ i.castSucc)
    have hstart : b 0 = step C ρ D m (v 0) y := by
      dsimp only [b]
      rw [hzero, hnear, hfirst, inv_one, hone, one_mul, hγmid, hγfirst]
    have hend : b (Fin.last (n + 1)) =
        shearMat D (shear (mid (Fin.last n)))⁻¹ * step C ρ D m y (v (Fin.last n)) := by
      dsimp only [b]
      rw [Fin.succ_last, hfar, hγlast, hγmid]
    have hmid : (fun i : Fin n => b i.castSucc.succ) =
        (fun i => shearMat D (shear (mid i.castSucc))⁻¹ *
          step C ρ D m (v i.succ) (v i.castSucc)) := by
      funext i
      dsimp only [b]
      rw [hmidLeft, hmidRight, hγmid i.castSucc, hγmid i.succ]
    change ((List.finRange (n + 2)).map b).prod * shearMat D (shear (Fin.last (n + 2)))⁻¹ = _
    rw [map_finRange_outer, hmid, hstart, hend, hlast, inv_one, hone]
    simp only [List.prod_cons, List.prod_append, List.prod_nil, mul_one, backward,
      Function.comp_apply, mul_assoc]

end SectionConjecture.LogBound.MovingGates
