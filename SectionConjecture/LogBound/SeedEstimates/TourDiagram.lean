import SectionConjecture.LogBound.SeedEstimates.TourWord

/-!
# The translated cover for the subdivided paths

Trmark 163–186. Use all edges of every excursion, and all vertex–hole
pairs except the forced coincidence of the cusp with itself. The three
fixed names are allowed to take coincident values at nonadjacent sites.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open Vertical AV MvPolynomial TorusCharts Metric

variable {k : Type} [Field k] {G : AbVar k} {g N : ℕ} {U₀ : Universal G g}
    {U : ScalarOpen U₀.family} {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {I Q : Type} {m : ℕ}

/-- Puncture tests omit just the cusp on its own section. -/
abbrev Tests (I : Type) (m : ℕ) (q₀ : Q) :=
  {p : Vertex I m × Q // p.1 ≠ cusp ∨ p.2 ≠ q₀}

def fixedVertex (b : Option Bool → H.ring) : Vertex I m → H.ring :=
  Sum.elim b (fun _ => 0)

variable (b : Option Bool → H.ring) (hole : Q → H.ring) (q₀ : Q)
    (sep : ∀ x : H.Fibre, ∀ e q, e ≠ none ∨ q ≠ q₀ → x (b e) ≠ x (hole q))
    (v : H.Fibre → Places I m → ℂ) {δ : ℝ} (hδ : 0 < δ)

def diagram (sep : ∀ x : H.Fibre, ∀ e q, e ≠ none ∨ q ≠ q₀ → x (b e) ≠ x (hole q))
    (v : H.Fibre → Places I m → ℂ) (hδ : 0 < δ) :
    H.Paths (Vertex I m) (I × Fin (m + 2)) (Tests I m q₀) where
  move := Set.range Sum.inr
  fixed x j := x (fixedVertex b j)
  region x := Sum.elim (fun _ => Set.univ) (fun i => ball (v x i) δ)
  opens _ _ hj := by obtain ⟨_, rfl⟩ := hj; exact isOpen_ball
  inhabited _ _ hj := by obtain ⟨_, rfl⟩ := hj; exact ⟨_, mem_ball_self hδ⟩
  edge i := (label m i.1 i.2.castSucc, label m i.1 i.2.succ)
  distinct i := (consecutive i.1 i.2).1
  puncture t := (t.val.1, hole t.val.2)
  adjacent _ i h k := ((consecutive i.1 i.2).2.elim h k).elim
  separate x t h := by
    rcases t with ⟨⟨e | i, q⟩, ht⟩
    · apply sep x e q
      rcases ht with he | hq
      · exact .inl fun eq => he (congrArg Sum.inl eq)
      · exact .inr hq
    · exact (h ⟨i, rfl⟩).elim

variable {O : OriginChart G} {r₀ : U₀.family.Normalized O}
    {ι : Type} {z₀ : ι → O.R} {σ : k →+* ℂ}
    (R : (diagram b hole q₀ sep v hδ).OnCover r₀ z₀ σ)

include R in
theorem edge_ne (x : H.Fibre) (i : I) (j : Fin (m + 2)) :
    σ (x (R.w (label m i j.castSucc))) ≠ σ (x (R.w (label m i j.succ))) := by
  obtain ⟨u, rfl⟩ := (R.P.fibreEquiv H.ring).surjective x
  have unit := ((R.edge (i, j)).map u).ne_zero
  apply fun e => unit ?_
  rw [map_sub, map_sub]
  exact sub_eq_zero.mpr (σ.injective e)

include R in
theorem near_sample (x : H.Fibre) (p : Places I m) :
    dist (σ (x (R.w (.inr p)))) (v x p) < δ := by
  obtain ⟨u, rfl⟩ := (R.P.fibreEquiv H.ring).surjective x
  exact R.interior u _ ⟨p, rfl⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
