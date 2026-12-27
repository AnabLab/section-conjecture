import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Generic projection of a curve with separated jets

`Z` is a constructible family, of dimension at most one, of pairs (value vector, tangent vector)
in a finite-dimensional space.  If the jets of `Z` are separated (`tangent`, `pairs`, `triples`),
then a general pair `u` of linear functionals maps `Z` to a nodal curve of the plane: the tangent
vectors stay nonzero, no three distinct points have the same image, and two distinct points with
the same image have linearly independent tangent images (`Projection.nodal`).

This is step C2.1 of the curve construction in the plan on issue #2721.  The avoidance lemma is an
explicit hypothesis `avoid`.  We apply it to four families of linear equations in `u`:

* one point, the tangent image vanishes: 2 equations, parameters of dimension at most 1;
* three distinct points with the same image: 4 equations, dimension at most 3;
* two distinct points with the same image and tangent images on a line of slope `c`:
  4 equations, dimension at most 3 (the slope is a parameter);
* two distinct points with the same image and vertical tangent images: 4 equations, dimension at
  most 2.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Projection

open OAI.NumberTheory.Transcendence.Groups

variable {ι : Type} [Fintype ι]

/-- The projection to the plane given by the pair `u` of linear functionals. -/
def read (u : (ι → ℂ) × (ι → ℂ)) (p : ι → ℂ) : ℂ × ℂ :=
  (u.1 ⬝ᵥ p, u.2 ⬝ᵥ p)

namespace NodalFromAvoidance

/-- The avoidance hypothesis for a regular family of `m` linear equations
`u.1 ⬝ᵥ a t k + u.2 ⬝ᵥ b t k = 0` in a pair `u` of linear functionals: if the equations are
independent at every parameter `t` of `S` and `S` has dimension less than `m`, then a general `u`
solves them for no `t`. -/
theorem exists_open_pair
    (avoid : ∀ {κ : Type} [Fintype κ] {T : Type} [Preaffine T] [Affine T]
      {Z : Set T} (_ : ZConstructible Z) {m : ℕ} (_ : zdim Z < m)
      (M : T → Matrix (Fin m) κ ℂ) (_ : ∀ i j, Regular fun t => M t i j)
      (_ : ∀ t ∈ Z, Function.Surjective (M t).mulVec),
      ∃ U : Set (κ → ℂ), ZOpen U ∧ U.Nonempty ∧
        ∀ u ∈ U, ∀ t ∈ Z, (M t).mulVec u ≠ 0)
    {T : Type} [Preaffine T] [Affine T] {S : Set T} (hS : ZConstructible S) {m : ℕ}
    (hd : zdim S < m) (a b : T → Fin m → ι → ℂ)
    (ha : ∀ k, Regular fun t => a t k) (hb : ∀ k, Regular fun t => b t k)
    (hs : ∀ t ∈ S, ∀ y : Fin m → ℂ, ∃ u : (ι → ℂ) × (ι → ℂ),
      ∀ k, u.1 ⬝ᵥ a t k + u.2 ⬝ᵥ b t k = y k) :
    ∃ U : Set ((ι → ℂ) × (ι → ℂ)), ZOpen U ∧ U.Nonempty ∧
      ∀ u ∈ U, ∀ t ∈ S, ¬ ∀ k, u.1 ⬝ᵥ a t k + u.2 ⬝ᵥ b t k = 0 := by
  let M : T → Matrix (Fin m) (ι ⊕ ι) ℂ := fun t k => Sum.elim (a t k) (b t k)
  have key (t : T) (v w : ι → ℂ) (k : Fin m) :
      (M t).mulVec (Sum.elim v w) k = v ⬝ᵥ a t k + w ⬝ᵥ b t k := by
    change Sum.elim (a t k) (b t k) ⬝ᵥ Sum.elim v w = _
    rw [sumElim_dotProduct_sumElim, dotProduct_comm (a t k), dotProduct_comm (b t k)]
  obtain ⟨U, hU, ⟨w, hw⟩, h⟩ := avoid hS hd M
    (by
      rintro k (j | j)
      · exact (ha k).apply j
      · exact (hb k).apply j)
    (by
      intro t ht y
      obtain ⟨u, hu⟩ := hs t ht y
      exact ⟨Sum.elim u.1 u.2, funext fun k => (key t _ _ k).trans (hu k)⟩)
  refine ⟨(fun u => Sum.elim u.1 u.2) ⁻¹' U, hU.preimage zInducing_sumElim.regular,
    ⟨(w ∘ Sum.inl, w ∘ Sum.inr), ?_⟩, ?_⟩
  · simpa using hw
  · intro u hu t ht h0
    exact h _ hu t ht (funext fun k => (key t _ _ k).trans (h0 k))

omit [Fintype ι] in
/-- Two nonempty Zariski opens of the space of pairs of functionals have nonempty intersection. -/
theorem nonempty_inter {U V : Set ((ι → ℂ) × (ι → ℂ))} (hU : ZOpen U) (hV : ZOpen V)
    (h : U.Nonempty) (h' : V.Nonempty) : (U ∩ V).Nonempty := by
  have hi : ZIrreducible (Set.univ : Set ((ι → ℂ) × (ι → ℂ))) := by
    simpa using (zIrreducible_univ_pi_complex (ι := ι)).prod
      (zIrreducible_univ_pi_complex (ι := ι))
  simpa using hi.nonempty_inter hU hV (by simpa using h) (by simpa using h')

/-- The locus where two regular maps to a separated space differ is constructible. -/
theorem zConstructible_ne {X Y : Type} [Preaffine X] [Affine X] [Preaffine Y] [ZSeparated Y]
    {f g : X → Y} (hf : Regular f) (hg : Regular g) : ZConstructible {x | f x ≠ g x} :=
  (hf.zClosed_eq hg).compl.zConstructible

/-- A product of constructible sets is constructible. -/
theorem zConstructible_prod {X Y : Type} [Preaffine X] [Affine X] [Preaffine Y] [Affine Y]
    {s : Set X} {t : Set Y} (hs : ZConstructible s) (ht : ZConstructible t) :
    ZConstructible (s ×ˢ t) :=
  (hs.preimage regular_fst).inter (ht.preimage regular_snd)

end NodalFromAvoidance

open NodalFromAvoidance in
/-- Points in Z are affine value and nonzero tangent vectors in the
linear series, with one chosen tangent scale per point. -/
theorem nodal
    (avoid : ∀ {κ : Type} [Fintype κ] {T : Type} [Preaffine T] [Affine T]
      {Z : Set T} (hz : ZConstructible Z) {m : ℕ} (hd : zdim Z < m)
      (M : T → Matrix (Fin m) κ ℂ) (hm : ∀ i j, Regular fun t => M t i j)
      (hs : ∀ t ∈ Z, Function.Surjective (M t).mulVec),
      ∃ U : Set (κ → ℂ), ZOpen U ∧ U.Nonempty ∧
        ∀ u ∈ U, ∀ t ∈ Z, (M t).mulVec u ≠ 0)
    {Z : Set ((ι → ℂ) × (ι → ℂ))} (hc : ZConstructible Z)
    (hd : zdim Z ≤ 1)
    (tangent : ∀ p ∈ Z, p.2 ≠ 0)
    (pairs : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      Function.Surjective fun u : ι → ℂ =>
        (u ⬝ᵥ (p.1 - q.1), u ⬝ᵥ p.2, u ⬝ᵥ q.2))
    (triples : ∀ p ∈ Z, ∀ q ∈ Z, ∀ r ∈ Z, p ≠ q → p ≠ r → q ≠ r →
      Function.Surjective fun u : ι → ℂ => (u ⬝ᵥ (p.1 - q.1), u ⬝ᵥ (p.1 - r.1))) :
    ∃ U : Set ((ι → ℂ) × (ι → ℂ)), ZOpen U ∧ U.Nonempty ∧ ∀ u ∈ U,
      (∀ p ∈ Z, read u p.2 ≠ 0) ∧
      (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → read u p.1 = read u q.1 →
        (read u p.2).1 * (read u q.2).2 ≠ (read u q.2).1 * (read u p.2).2) ∧
      (∀ p ∈ Z, ∀ q ∈ Z, ∀ r ∈ Z, read u p.1 = read u q.1 →
        read u p.1 = read u r.1 → p = q ∨ p = r ∨ q = r) := by
  -- the parameter sets: ordered pairs and triples of distinct points
  let P : Set (((ι → ℂ) × (ι → ℂ)) × ((ι → ℂ) × (ι → ℂ))) := (Z ×ˢ Z) ∩ {x | x.1 ≠ x.2}
  have hP : ZConstructible P :=
    (zConstructible_prod hc hc).inter (zConstructible_ne regular_fst regular_snd)
  have dP : zdim P ≤ 2 := by
    have h1 : zdim P ≤ zdim (Z ×ˢ Z) := zdim_mono Set.inter_subset_left
    have h2 := zdim_prod_le (s := Z) (u := Z)
    omega
  let Q : Set ((((ι → ℂ) × (ι → ℂ)) × ((ι → ℂ) × (ι → ℂ))) × ((ι → ℂ) × (ι → ℂ))) :=
    (P ×ˢ Z) ∩ ({x | x.1.1 ≠ x.2} ∩ {x | x.1.2 ≠ x.2})
  have hQ : ZConstructible Q :=
    (zConstructible_prod hP hc).inter ((zConstructible_ne regular_fst.fst regular_snd).inter
      (zConstructible_ne regular_fst.snd regular_snd))
  have dQ : zdim Q < 4 := by
    have h1 : zdim Q ≤ zdim (P ×ˢ Z) := zdim_mono Set.inter_subset_left
    have h2 := zdim_prod_le (s := P) (u := Z)
    omega
  have dS : zdim (P ×ˢ (Set.univ : Set ℂ)) < 4 := by
    have h1 := zdim_prod_le (s := P) (u := (Set.univ : Set ℂ))
    rw [zdim_univ_complex] at h1
    omega
  -- tangent images are nonzero
  obtain ⟨U₁, o₁, n₁, h₁⟩ := exists_open_pair avoid hc (m := 2) (by omega)
    (fun p => ![p.2, 0]) (fun p => ![0, p.2])
    (by intro k; fin_cases k <;> simp <;> fun_prop)
    (by intro k; fin_cases k <;> simp <;> fun_prop)
    (by
      classical
      intro p hp y
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (tangent p hp)
      have hi : p.2 i ≠ 0 := hi
      refine ⟨(Pi.single i (y 0 / p.2 i), Pi.single i (y 1 / p.2 i)), ?_⟩
      intro k
      fin_cases k <;> simp [hi])
  -- no triple points
  obtain ⟨U₂, o₂, n₂, h₂⟩ := exists_open_pair avoid hQ dQ
    (fun x => ![x.1.1.1 - x.1.2.1, 0, x.1.1.1 - x.2.1, 0])
    (fun x => ![0, x.1.1.1 - x.1.2.1, 0, x.1.1.1 - x.2.1])
    (by intro k; fin_cases k <;> simp <;> fun_prop)
    (by intro k; fin_cases k <;> simp <;> fun_prop)
    (by
      rintro ⟨⟨p, q⟩, r⟩ ⟨⟨⟨⟨hp, hq⟩, hpq⟩, hr⟩, hpr, hqr⟩ y
      have hs := triples p hp q hq r hr hpq hpr hqr
      obtain ⟨v, hv⟩ := hs (y 0, y 2)
      obtain ⟨w, hw⟩ := hs (y 1, y 3)
      simp only [Prod.mk.injEq] at hv hw
      refine ⟨(v, w), ?_⟩
      intro k
      fin_cases k <;> simp [hv.1, hv.2, hw.1, hw.2])
  -- no double point with both tangent images on a line of slope `c`
  obtain ⟨U₃, o₃, n₃, h₃⟩ := exists_open_pair avoid
    (zConstructible_prod hP (zConstructible_univ (X := ℂ))) dS
    (fun x => ![x.1.1.1 - x.1.2.1, 0, -(x.2 • x.1.1.2), -(x.2 • x.1.2.2)])
    (fun x => ![0, x.1.1.1 - x.1.2.1, x.1.1.2, x.1.2.2])
    (by intro k; fin_cases k <;> simp <;> fun_prop)
    (by intro k; fin_cases k <;> simp <;> fun_prop)
    (by
      rintro ⟨⟨p, q⟩, c⟩ ⟨⟨⟨hp, hq⟩, hpq⟩, -⟩ y
      have hs := pairs p hp q hq hpq
      obtain ⟨v, hv⟩ := hs (y 0, 0, 0)
      obtain ⟨w, hw⟩ := hs (y 1, y 2, y 3)
      simp only [Prod.mk.injEq] at hv hw
      refine ⟨(v, w), ?_⟩
      intro k
      fin_cases k <;> simp [hv.1, hv.2.1, hv.2.2, hw.1, hw.2.1, hw.2.2])
  -- no double point with both tangent images vertical
  obtain ⟨U₄, o₄, n₄, h₄⟩ := exists_open_pair avoid hP (m := 4) (by omega)
    (fun x => ![x.1.1 - x.2.1, 0, x.1.2, x.2.2])
    (fun x => ![0, x.1.1 - x.2.1, 0, 0])
    (by intro k; fin_cases k <;> simp <;> fun_prop)
    (by intro k; fin_cases k <;> simp <;> fun_prop)
    (by
      rintro ⟨p, q⟩ ⟨⟨hp, hq⟩, hpq⟩ y
      have hs := pairs p hp q hq hpq
      obtain ⟨v, hv⟩ := hs (y 0, y 2, y 3)
      obtain ⟨w, hw⟩ := hs (y 1, 0, 0)
      simp only [Prod.mk.injEq] at hv hw
      refine ⟨(v, w), ?_⟩
      intro k
      fin_cases k <;> simp [hv.1, hv.2.1, hv.2.2, hw.1])
  refine ⟨(U₁ ∩ U₂) ∩ (U₃ ∩ U₄), (o₁.inter o₂).inter (o₃.inter o₄),
    nonempty_inter (o₁.inter o₂) (o₃.inter o₄) (nonempty_inter o₁ o₂ n₁ n₂)
      (nonempty_inter o₃ o₄ n₃ n₄), ?_⟩
  rintro u ⟨⟨u₁, u₂⟩, u₃, u₄⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp h
    obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h
    simp only [read, Prod.fst_zero, Prod.snd_zero] at ha hb
    refine h₁ u u₁ p hp fun k => ?_
    fin_cases k <;> simp [ha, hb]
  · intro p hp q hq hpq h ht
    obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h
    simp only [read] at ha hb ht
    have hslope (c : ℂ) (h2 : u.2 ⬝ᵥ p.2 = c * (u.1 ⬝ᵥ p.2))
        (h3 : u.2 ⬝ᵥ q.2 = c * (u.1 ⬝ᵥ q.2)) : False := by
      refine h₃ u u₃ ((p, q), c) ⟨⟨⟨hp, hq⟩, hpq⟩, trivial⟩ fun k => ?_
      fin_cases k <;> simp [dotProduct_sub, ha, hb, h2, h3]
    by_cases hv : u.1 ⬝ᵥ p.2 = 0
    · by_cases hw : u.1 ⬝ᵥ q.2 = 0
      · refine h₄ u u₄ (p, q) ⟨⟨hp, hq⟩, hpq⟩ fun k => ?_
        fin_cases k <;> simp [dotProduct_sub, ha, hb, hv, hw]
      · have hz : u.2 ⬝ᵥ p.2 = 0 := by
          rw [hv, zero_mul] at ht
          exact (mul_eq_zero.mp ht.symm).resolve_left hw
        exact hslope (u.2 ⬝ᵥ q.2 / u.1 ⬝ᵥ q.2) (by rw [hz, hv, mul_zero])
          (div_mul_cancel₀ _ hw).symm
    · refine hslope (u.2 ⬝ᵥ p.2 / u.1 ⬝ᵥ p.2) (div_mul_cancel₀ _ hv).symm ?_
      field_simp
      linear_combination ht
  · intro p hp q hq r hr h h'
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h
    obtain ⟨ha', hb'⟩ := Prod.ext_iff.mp h'
    simp only [read] at ha hb ha' hb'
    refine h₂ u u₂ ((p, q), r) ⟨⟨⟨⟨hp, hq⟩, hne.1⟩, hr⟩, hne.2.1, hne.2.2⟩ fun k => ?_
    fin_cases k
    · simp [dotProduct_sub, ha]
    · simp [dotProduct_sub, hb]
    · simp [dotProduct_sub, ha']
    · simp [dotProduct_sub, hb']

end SectionConjecture.LogBound.PlaneAnchor.Projection
