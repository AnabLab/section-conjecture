import SectionConjecture.LogBound.TorusCharts.FixedSections

/-!
# Approximate the moving vertices inside a prescribed subring

Trmark 163–186. Choose separated values in the open patches at every
lift. Perturb these values simultaneously using functions of the original
spread that are available on the chart, then invert the actual differences.
The fixed functions are preserved exactly.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre.Paths

noncomputable section

open Vertical AV MvPolynomial Set Filter Topology

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
    {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} {J I H : Type} (D : B.Paths J I H)
    [Finite J] [Fintype I] [Fintype H] [IsAlgClosed k] [CharZero k]
    (σ : k →+* ℂ) (w₀ : J → B.ring)
    (h₀ : ∀ x : B.Fibre, ∀ j ∉ D.move, x (w₀ j) = D.fixed x j)
    (C : Subring B.ring) (dense : DenseRange (fun a : C => fun x : B.Fibre => σ (x a.val)))

include h₀ dense in
theorem approximate :
    ∃ w : J → B.ring, (∀ j ∉ D.move, w j = w₀ j) ∧ (∀ j ∈ D.move, w j ∈ C) ∧
      (∀ x : B.Fibre, ∀ j ∈ D.move, σ (x (w j)) ∈ D.region x j) ∧
      (∀ x : B.Fibre, ∀ i, x (w (D.edge i).1) ≠ x (w (D.edge i).2)) ∧
      ∀ x : B.Fibre, ∀ l, x (w (D.puncture l).1) ≠ x (D.puncture l).2 := by
  classical
  let : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  choose v fixed interior edge hole using D.choose σ
  let u (j : J) (x : B.Fibre) := σ (v x j)
  let read (g : J → B.Fibre → ℂ) (j : J) (x : B.Fibre) :=
    if j ∈ D.move then g j x else σ (x (w₀ j))
  have here (j) (x) : read u j x = σ (v x j) := by
    unfold read
    split
    · rfl
    · next h => rw [h₀ x j h, fixed x j h]
  have cont (j) (x) : Continuous (fun g => read g j x) := by
    unfold read
    split
    · exact (continuous_apply x).comp (continuous_apply j)
    · exact continuous_const
  have near : ∀ᶠ g in 𝓝 u, ∀ x : B.Fibre,
      (∀ j ∈ D.move, read g j x ∈ D.region x j) ∧
      (∀ i, read g (D.edge i).1 x ≠ read g (D.edge i).2 x) ∧
      (∀ l, read g (D.puncture l).1 x ≠ σ (x (D.puncture l).2)) := by
    refine eventually_all.mpr fun x => Eventually.and ?_ (Eventually.and ?_ ?_)
    · refine eventually_all.mpr fun j => ?_
      by_cases h : j ∈ D.move
      · have mem : read u j x ∈ D.region x j := (here j x).symm ▸ interior x j h
        exact ((cont j x).continuousAt.eventually ((D.opens x j h).mem_nhds mem)).mono
          fun _ hm _ => hm
      exact .of_forall fun _ h' => (h h').elim
    · refine eventually_all.mpr fun i => (isOpen_ne_fun (cont _ x) (cont _ x)).mem_nhds ?_
      simp only [mem_ofPred, here, ne_eq, σ.injective.eq_iff]
      exact edge x i
    · refine eventually_all.mpr fun l => (isOpen_ne_fun (cont _ x) continuous_const).mem_nhds ?_
      simp only [mem_ofPred, here, ne_eq, σ.injective.eq_iff]
      exact hole x l
  have all : DenseRange (fun a : J → C => fun j => fun x : B.Fibre => σ (x (a j).val)) :=
    DenseRange.piMap (fun _ : J => dense)
  obtain ⟨_, good, g, rfl⟩ := mem_closure_iff_nhds.mp (all u) _ near
  let w (j) := if j ∈ D.move then (g j).val else w₀ j
  have use (j) (x) : read (fun i z => σ (z (g i).val)) j x = σ (x (w j)) := by
    unfold w read
    split <;> rfl
  refine ⟨w, fun j h => ite_eq_right h, fun j h => ?_, ?_, ?_, ?_⟩
  · unfold w
    rw [ite_eq_left h]
    exact (g j).property
  · intro x j hj
    rw [← use]
    exact (good x).1 j hj
  · intro x i he
    exact (good x).2.1 i ((use _ _).trans ((congrArg σ he).trans (use _ _).symm))
  · intro x l he
    exact (good x).2.2 l ((use _ _).trans (congrArg σ he))

include h₀ dense in
/-- Invert the actual differences once on the original base, with no
change in the approximants or in the prescribed endpoints. -/
theorem translate_available {O : OriginChart G} (s : V.family.Normalized O)
    {ι : Type} (z : ι → O.R) (hz : Algebra.adjoin k (Set.range z) = ⊤) :
    ∃ R : D.OnCover s z σ, (∀ j ∉ D.move, R.w j = w₀ j) ∧
      ∀ j ∈ D.move, R.w j ∈ C := by
  obtain ⟨w, fixed, mem, inside, adj, sep⟩ := D.approximate σ w₀ h₀ C dense
  let g : I ⊕ H → B.ring := Sum.elim (fun i => w (D.edge i).1 - w (D.edge i).2)
    (fun h => w (D.puncture h).1 - (D.puncture h).2)
  have good (x : B.Fibre) (i) : x (g i) ≠ 0 := by
    cases i with
    | inl i => simpa [g] using sub_ne_zero.mpr (adj x i)
    | inr h => simpa [g] using sub_ne_zero.mpr (sep x h)
  obtain ⟨P, ⟨pres⟩, units⟩ := B.chart.presented_on_fibre s z hz g
    ((CentreFibre.avoid_iff B.chart.centre g).mpr good)
  have unit (i) : IsUnit (P.fromSpread B.ring (g i)) :=
    P.isUnit_fromSpread B.ring _ (fun x hx b hb => units x hx b hb i)
  refine ⟨⟨w, P, pres, ?_, ?_, fun i => unit (.inl i), fun l => unit (.inr l)⟩, fixed, mem⟩
  · intro x j hj
    rw [← P.fibreEquiv_apply, fixed j hj, h₀ _ j hj]
  · intro x j hj
    rw [← P.fibreEquiv_apply]
    exact inside _ j hj

end
end SectionConjecture.LogBound.TorusCharts.Centre.Paths
