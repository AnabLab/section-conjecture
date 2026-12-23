module

public import SectionConjecture.Standard.HodgeHom
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation

/-!
# Realizing the rational commutant on étale cohomology

Identify the Betti basis with the dual of a rational marking. A lattice
endomorphism acts by its transpose on this basis. Transport the resulting
matrix across the Betti–étale comparison by naturality.
-/

public section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cell OAI.NumberTheory.Transcendence.Betti
open OAI.NumberTheory.Transcendence.Groups
open scoped BigOperators

namespace SectionConjecture.Standard

/-- Pullback on degree-one étale cohomology by a geometric group endomorphism. -/
@[expose] noncomputable def cohomologyEnd {L : Type} [Field L] {G : AGp (Sp L)}
    (ℓ : ℕ) [Fact ℓ.Prime] (f : G.End) :
    Module.End ℚ_[ℓ] ((Cell.single G.alg).ET ℓ 1) :=
  (Cell.Along.single (𝟙 (Sp L)) f.alg.hom
    (by rw [Category.comp_id]; exact f.alg.over)).pullET ℓ 1

/-- The pullback matrix in the Betti basis of a marking is the transpose
of the matrix of the geometric endomorphism on the rational lattice. -/
theorem pullB_mark_betti_of_rep {G : AGp (Sp qbar)} (hG : G.AbVar)
    {ι : Type} [Fintype ι] [DecidableEq ι] [AGp.ExpTheory] (m : G.Mark Theta.qc ι)
    (f : G.End) (P : Matrix ι ι ℚ) (hr : m.Rep m (f.d Theta.qc) P.transpose) :
    letI := hG.connected Theta.qc
    ∀ j, (Cell.Along.single (𝟙 (Sp qbar)) f.alg.hom (by simp)).pullB ℚ 1
        (by simp) (m.betti j) = ∑ i, P i j • m.betti i := by
  intro j
  have := hG.connected Theta.qc
  rw [Cell.Along.single_vert f.alg, Cell.Along.pullB_vert]
  apply (G.singlePt Theta.qc ℚ 1).injective
  simp only [AGp.singlePt_pull, MixedTate.Andre.singlePt_betti hG, map_sum, map_smul]
  let b := m.bettiAlg hG ℚ
  let d : C(G.pt Theta.qc, G.pt Theta.qc) := ⟨_, AGp.continuous_pt f Theta.qc⟩
  have hd : f.alg.an Theta.qc = d := ContinuousMap.ext fun _ ↦ AGp.alg_pt _ _
  have hM : LinearMap.toMatrix b b (pullH ℚ d 1) = P := by
    calc
      _ = LinearMap.toMatrix b b (pullH ℚ (f.alg.an Theta.qc) 1) :=
        congrArg (fun c : C(G.alg.pt Theta.qc, G.alg.pt Theta.qc) ↦
          LinearMap.toMatrix b b (pullH ℚ c 1)) hd.symm
      _ = _ := (hr.toMatrix_pull hG ℚ hG).trans (by ext i j; simp)
  change pullH ℚ d 1 (b j) = ∑ i, P i j • b i
  calc
    _ = ∑ i, b.repr (pullH ℚ d 1 (b j)) i • b i := (b.sum_repr _).symm
    _ = _ := Finset.sum_congr rfl fun i _ ↦ congrArg (fun c : ℚ ↦ c • b i)
      ((LinearMap.toMatrix_apply b b (pullH ℚ d 1) i j).symm.trans (congrFun (congrFun hM i) j))

/-- A rational matrix for Betti pullback by a geometric endomorphism gives its
matrix for étale pullback in the comparison basis. -/
theorem toMatrix_cohomologyEnd_of_betti
    {L : Type} [Field L] [IsAlgClosed L] {G : AGp (Sp L)}
    (p : ℕ) [Fact p.Prime] (f : G.End) (s : (Sp L).pt ℂ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → (Cell.single G.alg).HB s ℚ 1)
    (b : Module.Basis ι ℚ_[p] ((Cell.single G.alg).ET p 1))
    (hb : ∀ j, b j = (Cell.single G.alg).BET s p 1 (v j))
    (P : Matrix ι ι ℚ)
    (H : ∀ j, (Cell.Along.single (𝟙 (Sp L)) f.alg.hom
      (by rw [Category.comp_id]; exact f.alg.over)).pullB ℚ 1 (by simp) (v j) =
        ∑ i, P i j • v i) :
    LinearMap.toMatrix b b (cohomologyEnd p f) = P.map (algebraMap ℚ ℚ_[p]) := by
  have : ArtinKit := ArtinKit.assembled
  let X := Cell.single G.alg
  let u : Cell.Along X X (𝟙 (Sp L)) :=
    Cell.Along.single _ f.alg.hom (by rw [Category.comp_id]; exact f.alg.over)
  have he (j : ι) : cohomologyEnd p f (b j) =
      ∑ i, (algebraMap ℚ ℚ_[p] (P i j)) • b i := by
    change u.pullET p 1 (b j) = _
    rw [hb j, ← u.BET_pullB p 1 (Scheme.pt.pt_id s), H, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hb i, map_smul]
    exact (algebraMap_smul ℚ_[p] (P i j) _).symm
  ext i j
  rw [LinearMap.toMatrix_apply, he]
  simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

/-- In a geometric comparison basis, a rational matrix centralizing the
Mumford–Tate group is realized up to an integral multiple on degree-one étale
cohomology by a geometric endomorphism (Proposition 11.1, `eq:matrix`). -/
theorem exists_cohomologyEnd_of_commutes_mt {G : AGp (Sp qbar)} (hG : G.AbVar)
    {n : Type} [Fintype n] [DecidableEq n]
    (r : (Cell.single G.alg).Frames (algebraMap qbar ℂ) 1 n) (M : MHS n)
    (hW : ∀ w v, v ∈ M.W w ↔ v ∈ (r.arch ⊤).W id w)
    (hF : ∀ q v, v ∈ M.F q ↔ v ∈ (r.arch ⊤).F id q)
    (p : ℕ) [Fact p.Prime] (b : Module.Basis n ℚ_[p] ((Cell.single G.alg).ET p 1))
    (hb : ∀ j, b j = (Cell.single G.alg).BET Theta.qc p 1 (r.b j))
    (P : Matrix n n ℚ)
    (hP : ∀ g ∈ M.mt, g.val * P.map (algebraMap ℚ ℂ) =
      P.map (algebraMap ℚ ℂ) * g.val) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : G.End,
      LinearMap.toMatrix b b (cohomologyEnd p f) = N • P.map (algebraMap ℚ ℚ_[p]) := by
  have : MumfordTate.ArchTheory := MumfordTate.ArchTheory.assembled
  have : AGp.ExpTheory := AGp.ExpTheory.assembled
  have : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ
  have := hG.connected Theta.qc
  obtain ⟨m, hm⟩ := MixedTate.Andre.exists_mark_betti hG r.b
  obtain ⟨N, hN, f, hf⟩ := exists_hom_nsmul_of_commutes_mt hG m r hm M hW hF P hP
  have hH := pullB_mark_betti_of_rep hG m f (N • P)
    (by rw [Matrix.transpose_smul]; exact hf)
  refine ⟨N, hN, f, ?_⟩
  refine (toMatrix_cohomologyEnd_of_betti p f Theta.qc m.betti b
    (fun j ↦ by rw [← hm]; exact hb j) (N • P) hH).trans ?_
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, map_nsmul]

end SectionConjecture.Standard

end
