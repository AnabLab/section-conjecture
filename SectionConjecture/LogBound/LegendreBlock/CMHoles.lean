import SectionConjecture.LogBound.LegendreBlock.DomainLine
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Two additional CM punctures on the moving Legendre line

Fxstart 10–31 and trmark 155–209. The moving parameters here are in w.
We keep each original moving section in that variable and remove the
two square roots of −1 for the scalar cubic of parameter −w². This
construction does not substitute w² into the moving factors.

Install the two extra sections in the central tests. After the original
domain construction, lift them as constants and shrink once at the
differences. The entire zero section survives the extra localization.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.LegendreBlock

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open PeriodFlags TorusCharts.GenericData MarkedCharts
open scoped Classical

section Transport

variable {A B I : Type} [CommRing A] [CommRing B]
    {P : PuncturedLineData A} {y : I → A}

/-- The equations for the torus parameters persist in a larger list of
punctures. Separation makes the images of any two old holes distinct. -/
theorem Holes.map_into [Nontrivial B] (d : Holes P y) (f : A →+* B)
    (Q : PuncturedLineData B) (aux : Q.aux = 1)
    (inside : ∀ z ∈ P.holes, f z ∈ Q.holes) : Holes Q (f ∘ y) := by
  have inj := P.injOn_holes f
  refine ⟨aux, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [PuncturedLineData.cusp, map_zero] using inside 0 d.cusp
  · simpa only [map_ofNat] using inside 2 d.pos
  · simpa only [map_neg, map_ofNat] using inside (-2) d.neg
  · intro eq
    exact d.two (inj d.pos d.cusp (by rw [map_ofNat, map_zero, eq]))
  · intro i n hn
    obtain ⟨z, hz, hpos, hneg, eq⟩ := d.moving i n hn
    refine ⟨f z, inside z hz, ?_, ?_, ?_⟩
    · exact fun h => hpos (inj hz d.pos (by rw [map_ofNat, h]))
    · exact fun h => hneg (inj hz d.neg (by rw [map_neg, map_ofNat, h]))
    · simpa only [map_mul, map_sub, map_ofNat, map_natCast, Function.comp_apply] using
        congrArg f eq

/-- An old section avoids both CM values after every specialization
to a domain, including at the marked endpoints. -/
theorem avoids_cm_pair [IsDomain B] {a i : A} (ha : a ∈ P.holes) (hp : i ∈ P.holes)
    (hn : -i ∈ P.holes) (hi : i ^ 2 = -1) (ne : a ^ 2 ≠ -1)
    (f : A →+* B) : f a ^ 2 ≠ -1 := by
  intro h
  have same : f a ^ 2 = f i ^ 2 := by rw [h, ← map_pow, hi, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with e | e
  · exact ne ((congrArg (fun z : A => z ^ 2) (P.injOn_holes f ha hp e)).trans hi)
  · have eq : a = -i := P.injOn_holes f ha hn (e.trans (map_neg f i).symm)
    apply ne
    rw [eq, neg_sq, hi]

end Transport

namespace Sections

variable {F Ω K A J B : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K] [Algebra K Ω] [CommRing A] [CommRing B] {h d r : ℕ}
    {S : FlagData F h} {T : FrameData S d r} {σ : F →+* Ω} {xb : J → Ω}
    {ρ : A →+* K} {base : A →+* B}
    {e : B →+* markingField K (entries T σ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J (Index h)) A)}

/-- A moving pole cannot be a square root of −1. Differentiating its
square would make it constant in its own coordinate direction. -/
theorem pole_not_cm (S : FlagData F h) (p : Index h) : pole S p ^ 2 ≠ -1 := by
  intro hp
  have dz : S.δ p.1 (pole S p) = 0 := by
    have eq := congrArg (S.δ p.1) hp
    rw [pow_two, Derivation.leibniz, smul_eq_mul, ← two_mul, map_neg,
      Derivation.map_one_eq_zero, neg_zero] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left two_ne_zero)).resolve_left
      (nonzero S p)
  have eq := congrArg (S.δ p.1) (equation S p)
  have d₂ : S.δ p.1 2 = 0 := by simpa using (S.δ p.1).map_natCast 2
  have n : ((p.2.val + 1 : ℕ) : F) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p.2.val
  rw [Derivation.leibniz, dz, smul_zero, zero_add, smul_eq_mul, map_sub, d₂,
    Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero,
    S.δ_y, if_pos rfl, smul_eq_mul, mul_one, zero_sub] at eq
  exact mul_ne_zero (nonzero S p) (neg_ne_zero.mpr n) eq

local notation "Pol" => MvPolynomial (ListIndex h d r J (Index h)) A

/-- Add the two signs of a polynomial lifting a chosen scalar root. -/
def cmListed (u : Pol) : Finset Pol := insert u (insert (-u) (listed h d r J A))

/-- The extra tests still form a finite set. -/
theorem cm_tests_finite (u : Pol) : (lineTests (cmListed u) 1).Finite :=
  lineTests_finite _ _

/-- Every old test occurs on the enlarged list. -/
theorem cm_sub (u : Pol) (sub : lineTests (cmListed u) 1 ⊆ τ) :
    lineTests (listed h d r J A) 1 ⊆ τ := by
  have inc : ∀ z ∈ listed h d r J A, z ∈ cmListed u := fun _ hz =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
  have add : insert (1 : Pol) (↑(listed h d r J A) : Set Pol) ⊆
      insert 1 (↑(cmListed u) : Set Pol) := by
    rintro z (rfl | hz)
    · exact .inl rfl
    · exact .inr (inc z hz)
  rintro z (hz | ⟨x, hx, y, hy, hn, rfl⟩)
  · exact sub (.inl (add hz))
  · exact sub (.inr ⟨x, add hx, y, inc y hy, hn, rfl⟩)

omit [CharZero Ω] in
/-- In particular the ground ring can already supply the scalar. -/
theorem cm_constant (ρ : A →+* K) (T : FrameData S d r) (σ : F →+* Ω)
    (xb : J → Ω) (u : A) (hu : u ^ 2 = -1) :
    generic ρ (entries T σ xb) (MvPolynomial.C u) ^ 2 = -1 := by
  rw [← map_pow, ← map_pow, hu, map_neg, map_one, map_neg, map_one]

omit [CharZero Ω] in
/-- Enlarge any prior finite list of tests before choosing the spread.
No additional entry is needed over an algebraically closed ground field. -/
theorem cm_request {k : Type} [Field k] [IsAlgClosed k] (c : k →+* A)
    (ρ : A →+* K) (T : FrameData S d r) (σ : F →+* Ω) (xb : J → Ω) (ht : τ.Finite) :
    ∃ (u : Pol) (τ' : Set Pol), generic ρ (entries T σ xb) u ^ 2 = -1 ∧
      τ'.Finite ∧ τ ⊆ τ' ∧ lineTests (cmListed u) 1 ⊆ τ' := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < 2 by decide)
  let u : Pol := MvPolynomial.C (c i)
  exact ⟨u, τ ∪ lineTests (cmListed u) 1,
    cm_constant ρ T σ xb (c i) (by rw [← map_pow, hi, map_neg, map_one]),
    ht.union (cm_tests_finite u), Set.subset_union_left, Set.subset_union_right⟩

/-- The auxiliary section 1 avoids both signs and all the old holes. -/
theorem cm_clear (u : Pol) (hu : generic ρ (entries T σ xb) u ^ 2 = -1) :
    generic ρ (entries T σ xb) 1 ∉
      generic ρ (entries T σ xb) '' (cmListed u : Set Pol) := by
  let g := generic ρ (entries T σ xb)
  have bad (x : Pol) (hx : g x ^ 2 = -1) (eq : g x = g 1) : False := by
    rw [eq, map_one, one_pow] at hx
    norm_num at hx
  rintro ⟨x, hx, eq⟩
  change x ∈ cmListed u at hx
  simp only [cmListed, Finset.mem_insert] at hx
  rcases hx with hp | hn | hx
  · subst x
    exact bad u hu eq
  · subst x
    exact bad (-u) (by rw [map_neg, neg_sq]; exact hu) eq
  · exact clear T σ xb ρ ⟨x, hx, eq⟩

/-- The enlarged central punctured line uses precisely the same reading. -/
def cmLine (v : Reading ρ (entries T σ xb) base e τ)
    (u : Pol) (hu : generic ρ (entries T σ xb) u ^ 2 = -1)
    (sub : lineTests (cmListed u) 1 ⊆ τ) : PuncturedLineData B :=
  v.line (cmListed u) 1 (cm_clear u hu) sub

/-- The chosen root in the central spread. -/
def cmRoot (v : Reading ρ (entries T σ xb) base e τ) (u : Pol) : B := MvPolynomial.eval₂Hom base v.coord u

omit [CharZero Ω] in
/-- Specialization preserves the square of the chosen root. -/
theorem cmRoot_sq (v : Reading ρ (entries T σ xb) base e τ)
    (u : Pol) (hu : generic ρ (entries T σ xb) u ^ 2 = -1) : cmRoot v u ^ 2 = -1 := by
  apply v.ambient_injective
  rw [map_pow, cmRoot, v.ambient_eval, map_neg, map_one]
  exact hu

/-- The central hole set is enlarged by exactly the two signs. -/
theorem cm_holes_eq (v : Reading ρ (entries T σ xb) base e τ)
    (u : Pol) (hu : generic ρ (entries T σ xb) u ^ 2 = -1)
    (sub : lineTests (cmListed u) 1 ⊆ τ) :
    ((cmLine v u hu sub).holes : Set B) =
      insert (cmRoot v u) (insert (-cmRoot v u) ((line v (cm_sub u sub)).holes : Set B)) := by
  change (↑((cmListed u).image (MvPolynomial.eval₂Hom base v.coord)) : Set B) =
    insert (cmRoot v u) (insert (-cmRoot v u)
      (↑((listed h d r J A).image (MvPolynomial.eval₂Hom base v.coord)) : Set B))
  unfold cmRoot
  rw [cmListed, Finset.image_insert, Finset.image_insert, Finset.coe_insert, Finset.coe_insert,
    map_neg]

/-- The three original constant labels and all moving labels on the
central line differ from either extra section. -/
theorem old_not_cm (v : Reading ρ (entries T σ xb) base e τ)
    (ht : lineTests (listed h d r J A) 1 ⊆ τ)
    (a : B) (ha : a ∈ (line v ht).holes) : a ^ 2 ≠ -1 := by
  have hm : a ∈ Set.range (value (hole v)) := by rw [label_range v ht]; exact ha
  obtain ⟨l, rfl⟩ := hm
  intro eq
  have he := congrArg (Reading.ambient e) eq
  rw [map_pow, map_neg, map_one] at he
  rcases l with _ | ⟨(_ | _) | p⟩
  · norm_num [value, map_ofNat] at he
  · norm_num [value, map_ofNat] at he
  · norm_num [value, map_ofNat] at he
  · change Reading.ambient e (hole v p) ^ 2 = -1 at he
    rw [hole_eq] at he
    exact pole_not_cm S p (σ.injective (by rw [map_pow, map_neg, map_one]; exact he))

/-- Both CM sections and the original Legendre holes are on the same
central line before choosing any of the marked paths. -/
theorem cm_holes [Nontrivial B] (v : Reading ρ (entries T σ xb) base e τ)
    (u : Pol) (hu : generic ρ (entries T σ xb) u ^ 2 = -1)
    (sub : lineTests (cmListed u) 1 ⊆ τ) :
    Holes (cmLine v u hu sub) (coord v) ∧
    cmRoot v u ∈ (cmLine v u hu sub).holes ∧ -cmRoot v u ∈ (cmLine v u hu sub).holes ∧
    cmRoot v u ^ 2 = -1 := by
  have h := cm_holes_eq v u hu sub
  have add (a : B) (ha : a ∈ (line v (cm_sub u sub)).holes) :
      a ∈ (cmLine v u hu sub).holes := by
    change a ∈ ((cmLine v u hu sub).holes : Set B)
    rw [h]
    exact .inr (.inr ha)
  have pos : cmRoot v u ∈ ((cmLine v u hu sub).holes : Set B) := by
    rw [h]
    exact .inl rfl
  have neg : -cmRoot v u ∈ ((cmLine v u hu sub).holes : Set B) := by
    rw [h]
    exact .inr (.inl rfl)
  have aux : (cmLine v u hu sub).aux = 1 := map_one (MvPolynomial.eval₂Hom base v.coord)
  exact ⟨(holes v (cm_sub u sub)).map_into (RingHom.id B) _ aux add, pos, neg,
    cmRoot_sq v u hu⟩

/-- The old sections and the two scalar punctures do not collide on
any complex fibre of the test spread. -/
theorem cm_old_clear [Nontrivial B] (v : Reading ρ (entries T σ xb) base e τ)
    (u : Pol) (hu : generic ρ (entries T σ xb) u ^ 2 = -1)
    (sub : lineTests (cmListed u) 1 ⊆ τ)
    (f : B →+* ℂ) (a : B)
    (ha : a ∈ (line v (cm_sub u sub)).holes) : f a ^ 2 ≠ -1 := by
  obtain ⟨_, pos, neg, sq⟩ := cm_holes v u hu sub
  have hm : a ∈ ((cmLine v u hu sub).holes : Set B) := by
    rw [cm_holes_eq]
    exact .inr (.inr ha)
  exact avoids_cm_pair (P := cmLine v u hu sub) hm pos neg sq
    (old_not_cm v _ _ ha) f

private theorem insert_inj {X Y : Type} {g : X → Y} {L : Set X} {a : X}
    (h : Set.InjOn g L) (ha : g a ∉ g '' L) : Set.InjOn g (insert a L) :=
  (Set.injOn_insert (fun hm => ha ⟨a, hm, rfl⟩)).mpr ⟨h, ha⟩

open Polynomial

/-- Add two constant lifts before inverting the extra differences.
Injectivity on the old sections follows from their own separation. -/
private theorem moving_pair {R : Type} [CommRing R] [IsDomain B]
    (P P' : PuncturedLineData B) (Q : PuncturedLineData R)
    (p : B[X] →+* R) (q : R →+* B) (hq : q.comp p = evalRingHom 0)
    (hQ : q '' (Q.holes : Set R) = P.holes) (aux : P'.aux = 1) (two : (2 : B) ≠ 0)
    (i : B) (hi : i ^ 2 = -1) (old : ∀ a ∈ P.holes, a ^ 2 ≠ -1)
    (hs : (P'.holes : Set B) = insert i (insert (-i) (P.holes : Set B))) :
    ∃ M : MovingSections q P', M.aux = 1 ∧ (∀ a ∈ Q.holes, a ∈ M.holes) ∧
      ∃ j : R, j ∈ M.holes ∧ -j ∈ M.holes ∧ j ^ 2 = -1 := by
  let c : B →+* R := p.comp Polynomial.C
  let j := c i
  have hj : q j = i := by
    change (q.comp p) (Polynomial.C i) = i
    rw [hq]
    simp
  have sq : j ^ 2 = -1 := by unfold j; rw [← map_pow, hi, map_neg, map_one]
  have nz : i ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hi
    exact (neg_ne_zero.mpr one_ne_zero) hi.symm
  have ne : i ≠ -i := fun e => mul_ne_zero two nz
    (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr e)
  have left : q (-j) ∉ q '' (Q.holes : Set R) := by
    rw [map_neg, hj, hQ]
    exact fun hm => old _ hm (by rw [neg_sq, hi])
  have right : q j ∉ q '' insert (-j) (Q.holes : Set R) := by
    rw [Set.image_insert_eq, map_neg, hj, hQ]
    exact fun hm => (Set.mem_insert_iff.mp hm).elim ne (fun h => old _ h hi)
  let M : MovingSections q P' :=
    { holes := insert j (insert (-j) Q.holes)
      aux := 1
      central := by
        rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq,
          map_neg, hj, hQ, hs]
      separate := by
        rw [Finset.coe_insert, Finset.coe_insert]
        exact insert_inj (insert_inj (Q.injOn_holes q) left) right
      aux_eq := (map_one q).trans aux.symm }
  exact ⟨M, rfl, fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h),
    j, Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_insert_self ..), sq⟩

/-- Enlarge both lines on the original zero section. The output maps
still read each moving coordinate as before, and the new hole pair is
present on the same domain as all those coordinates. -/
theorem cm_domain_line (v : Reading ρ (entries T σ xb) base e τ)
    (u : Pol) (hu : generic ρ (entries T σ xb) u ^ 2 = -1)
    (sub : lineTests (cmListed u) 1 ⊆ τ)
    {N k : Type} [CommRing N] [Field k] {g : ℕ} [IsDomain B]
    (a : MvPolynomial (Fin g) k →+* B) (ha : a.Etale)
    (p : B[X] →+* N) (hp : p.Etale) (q : N →+* B) (hq : q.comp p = evalRingHom 0)
    (Y : Fin h → N) (eq : ∀ i, q (Y i) = coord v i) :
    ∃ (R : Type) (_ : CommRing R) (ι : N →+* R) (ev : R →+* B) (Q : PuncturedLineData R),
      IsDomain R ∧ (ι.comp p).Etale ∧ ev.comp ι = q ∧ ev.comp (ι.comp p) = evalRingHom 0 ∧
      ev '' (Q.holes : Set R) = (cmLine v u hu sub).holes ∧ Holes Q (ι ∘ Y) ∧
      ∃ z : R, z ∈ Q.holes ∧ -z ∈ Q.holes ∧ z ^ 2 = -1 := by
  let ht := cm_sub u sub
  obtain ⟨R, _, ι, ev, Q, dom, et, read, zero, central, dQ⟩ :=
    domain_line v ht a ha p hp q hq Y eq
  have d := (cm_holes v u hu sub).1
  obtain ⟨M, aux, inside, z, pos, neg, sq⟩ :=
    moving_pair (line v ht) (cmLine v u hu sub) Q (ι.comp p) ev zero central d.aux d.two
      (cmRoot v u) (cmRoot_sq v u hu) (old_not_cm v ht) (cm_holes_eq v u hu sub)
  letI : IsDomain R := dom
  letI : IsDomain M.R := M.isDomain
  have keep (a : R) (ha : a ∈ M.holes) : M.ι a ∈ M.line.holes := by
    change M.ι a ∈ (M.line.holes : Set M.R)
    rw [M.line_holes]
    exact ⟨a, ha, rfl⟩
  have one : M.line.aux = 1 := (congrArg M.ι aux).trans (map_one M.ι)
  have back : M.ev.comp (M.ι.comp ι) = q :=
    RingHom.ext fun x => (M.ev_ι (ι x)).trans (RingHom.congr_fun read x)
  refine ⟨M.R, inferInstance, M.ι.comp ι, M.ev, M.line, inferInstance,
    M.etale et, back, ?_, M.ev_holes,
    dQ.map_into M.ι M.line one (fun x hx => keep x (inside x hx)),
    M.ι z, keep z pos, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, back, hq]
  · rw [← map_neg]
    exact keep _ neg
  · rw [← map_pow, sq, map_neg, map_one]

end Sections
end SectionConjecture.LogBound.LegendreBlock
end
