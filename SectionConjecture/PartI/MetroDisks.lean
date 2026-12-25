import SectionConjecture.PartI.MetroResidueDisk
import SectionConjecture.PartI.KummerGenus
import SectionConjecture.PartI.ModelDisks
import SectionConjecture.PartI.LogDifferential
import SectionConjecture.PartI.DefinedOverExtension
import SectionConjecture.Foundations.MonogenicValuation
import SectionConjecture.Curves.FrobeniusTwist

/-!
# The residue curves of a Kummer cover (§3, step D3)

Step D3 of the plan for Lemma 4.1 (#868, #869): the computation of draft §3 (`metrodisks.tex`)
in the language of valuations. Its output is what the criterion S1 (#870) turns into good
reduction of the Jacobian. The form is agreed on #870.

Let `F/ℂ_p` be the function field of a curve `X` with a good model `𝒳` over `𝒪_{ℂ_p}`, and `O_Y`
the valuation of the generic point of the special fibre (`GoodModel.IsSpecialFibreValuation`,
`GenericValuation.lean`). Its residue field `F_0` is a function field over `κ = 𝔽̄_p` of the same
genus. D3 takes the model as input (decision on #869, issuecomment-8028466433), because Lemma 4.1
has it and the proof of D3.8 needs it. Let `f ∈ F^×` be a
unit at `O_Y` with `div f ∈ p^N Div(F)` and `f̄` not a `p`-th power, and `F_D = F(f^{1/p^N})`.
Then `exists_residueCurves_kummer` gives finitely many valuation subrings `w` of `F_D` over
`𝒪_{ℂ_p}`:

* their residue fields are function fields over `κ`, and their genera add up to `g(F_D)`;
* one of them, `w_0`, lies over `O_Y`, and `κ(w_0)` has the `p`-rank of `F_0`;
* the others have `p`-rank `0`.

Here the `p`-rank of a function field `K/κ` is `Standard.funFieldPRank`, the `ℤ_p`-rank of
`T_p Pic⁰(K)`, as in S1 (`Standard/GoodReductionValuations.lean`, #921). The `κ`-algebra structure
on residue fields is S1's `Standard.residueAlgebra`, and `IsAlgClosed κ` is S1's instance, so the
output of D3 feeds into S1 (`Standard.exists_goodModel_specialFibre_splitting`) without bridges.

`OverInt p F` (`MetroResidueDisk.lean`) is the type of valuation subrings of `F` over `𝒪_{ℂ_p}`,
so that finite sets of them are `Finset`s.

`exists_residueCurves_kummer` is proved here from these statements:

* D3.8 `exists_residueDisks_kummer` (goal, for `N ≥ 1`): the residue disks at the zeros of
  `df̄/f̄`, from a smooth model, with local frames `a_i = f g_i^{p^N}`, pairwise disjoint, with
  `Σ (b_i − 1) = 2g − 2`;
* `exists_centralResidueCurve` (proved): the valuation `w_0` over `O_Y`. Its proof is D3.6
  (`MonogenicValuation.Data.kummer`, #918, proved): `O_Y` has a unique extension to `F_D`, with
  residue field `F_0(f̄^{1/p^N})`, purely inseparable of degree `p^N`; its genus and `p`-rank are
  those of `F_0` by D3.3 (#896);
* D3.7 `ResidueDisk.exists_artinSchreier` (goal, `MetroResidueDisk.lean`), for each disk: the
  Gauss points of the disks of D3.1 (#894) at the radii of D3.2 (#895) (D3.5) have extensions
  with residue fields `(V^p − V)^{p^{j−1}} = P(S)` (eq:asredmetro), of genus `(p − 1)(d − 1)/2`
  and `p`-rank `0` (S4, #872, and D3.3);
* D3.4 `KummerGenus.genus_add_pow_eq_kummer` (#897, proved in `KummerGenus.lean`):
  `g(F_D) = 1 + p^N (g − 1)`, so that the genera add up: `g + (2g − 2)(p^N − 1)/2 = g(F_D)`.

For `N = 0`, `F_D = F` and `ws = {w_0}`.

Separately, D3.9 `exists_isDefinedOver` (goal) is requirement (d) of S1: finitely many points of
type II, such as the output of D3, are defined over every finite extension of some finite `E'`.
So S1 gives good reduction of the Jacobian of one cover over `𝒪_{E'}`. This `E'` depends on the
curve. One `E'` for all the covers `D_{χ,n}` of Lemma 4.1 (i) needs step D4 (#1012): the pullback
along the finite étale `𝒴_n → 𝒳`.

Since `2g < p`, every zero of `df̄/f̄` has order at most `2g − 2 ≤ p − 3`, as D3.1 requires.
-/

noncomputable section

open IsLocalRing AlgebraicGeometry CategoryTheory

namespace SectionConjecture

variable (p : ℕ) [Fact p.Prime]

/-! ### The inputs of the assembly -/

/-- **The first nonconstant term of an expansion.** Let `P` be a place of a function field
`K/k`, `t ∈ K` of order `1` at `P`, and `a ∈ K` with `a ≠ c_0` and `v_P(a − c_0) = b ≥ 1` for
constants `c_i ∈ k`. If `a − Σ_{i ≤ b} c_i t^i` is `0` or has order at least `b + 1`, then
`c_i = 0` for `1 ≤ i < b` and `c_b ≠ 0`: the least `j ≥ 1` with `c_j ≠ 0` gives
`v_P(a − c_0) = j`. -/
theorem coeff_eq_zero_of_ord_sub {k K : Type*} [Field k] [Field K] [Algebra k K]
    (P : TauCeti.Place k K) {t a : K} (ht : P.ord t = 1) (c : ℕ → k) {b : ℕ} (hb : 1 ≤ b)
    (h0 : a - algebraMap k K (c 0) ≠ 0) (hord : P.ord (a - algebraMap k K (c 0)) = b)
    (hexp : a - ∑ i ∈ Finset.range (b + 1), algebraMap k K (c i) * t ^ i = 0 ∨
      ((b + 1 : ℕ) : ℤ) ≤ P.ord (a - ∑ i ∈ Finset.range (b + 1), algebraMap k K (c i) * t ^ i)) :
    (∀ i, 1 ≤ i → i < b → c i = 0) ∧ c b ≠ 0 := by
  classical
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [TauCeti.Place.ord_zero] at ht
    exact zero_ne_one ht
  set e := a - ∑ i ∈ Finset.range (b + 1), algebraMap k K (c i) * t ^ i with he
  -- the nonconstant part of the expansion
  set s := ∑ i ∈ Finset.range b, algebraMap k K (c (i + 1)) * t ^ (i + 1) with hs
  have hsplit : a - algebraMap k K (c 0) = s + e := by
    rw [he, Finset.sum_range_succ', pow_zero, mul_one]
    ring
  -- a term `c_i t^i` with `c_i ≠ 0` has order `i`
  have hterm : ∀ i, c i ≠ 0 → algebraMap k K (c i) * t ^ i ≠ 0 ∧
      P.ord (algebraMap k K (c i) * t ^ i) = i := by
    intro i hi
    have hc : algebraMap k K (c i) ≠ 0 := (map_ne_zero _).mpr hi
    refine ⟨mul_ne_zero hc (pow_ne_zero _ ht0), ?_⟩
    rw [P.ord_mul hc (pow_ne_zero _ ht0), P.ord_algebraMap, P.ord_pow, ht]
    simp
  -- some `c_j` with `1 ≤ j ≤ b` is nonzero, since otherwise `a − c_0 = e`
  have hex : ∃ j, 1 ≤ j ∧ j ≤ b ∧ c j ≠ 0 := by
    by_contra hne
    push Not at hne
    have hs0 : s = 0 := Finset.sum_eq_zero fun i hi => by
      have hib := Finset.mem_range.mp hi
      rw [hne (i + 1) (by omega) (by omega), map_zero, zero_mul]
    rw [hs0, zero_add] at hsplit
    rcases hexp with h | h
    · exact h0 (hsplit.trans h)
    · rw [← hsplit, hord] at h
      omega
  -- the least such `j` gives `v_P(s) = j`
  let j := Nat.find hex
  obtain ⟨hj1, hjb, hcj⟩ : 1 ≤ j ∧ j ≤ b ∧ c j ≠ 0 := Nat.find_spec hex
  have hmin : ∀ i, 1 ≤ i → i < j → c i = 0 := fun i h1 h2 => by
    have := Nat.find_min hex h2
    push Not at this
    exact this h1 (by omega)
  have hsfilter : s = ∑ i ∈ (Finset.range b).filter (fun i => c (i + 1) ≠ 0),
      algebraMap k K (c (i + 1)) * t ^ (i + 1) := by
    rw [hs, Finset.sum_filter_of_ne]
    intro i _ hi hci
    rw [hci, map_zero, zero_mul] at hi
    exact hi rfl
  have hjmem : j - 1 ∈ (Finset.range b).filter (fun i => c (i + 1) ≠ 0) := by
    rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel hj1]
    exact ⟨by omega, hcj⟩
  have hfj := hterm j hcj
  rw [← Nat.sub_add_cancel hj1] at hfj
  have hlt : ∀ i ∈ (Finset.range b).filter (fun i => c (i + 1) ≠ 0), i ≠ j - 1 →
      P.ord (algebraMap k K (c (j - 1 + 1)) * t ^ (j - 1 + 1)) <
        P.ord (algebraMap k K (c (i + 1)) * t ^ (i + 1)) := by
    intro i hi hij
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [hfj.2, (hterm (i + 1) hi.2).2]
    have : j ≤ i + 1 := by
      by_contra hlt'
      exact hi.2 (hmin (i + 1) (by omega) (by omega))
    push_cast
    omega
  have hsne : s ≠ 0 := by
    rw [hsfilter]
    exact TauCeti.Place.sum_ne_zero_of_forall_ord_lt P hjmem hfj.1 hlt
  have hsord : P.ord s = j := by
    rw [hsfilter, TauCeti.Place.ord_sum_eq_of_forall_lt P hjmem hfj.1 hlt, hfj.2]
    simp [Nat.sub_add_cancel hj1]
  -- and `v_P(a − c_0) = v_P(s + e) = j`, so `j = b`
  have hjeq : j = b := by
    rcases hexp with h | h
    · rw [h, add_zero] at hsplit
      rw [hsplit, hsord] at hord
      exact_mod_cast hord
    · have hene : e ≠ 0 := by
        rintro h'
        rw [h', TauCeti.Place.ord_zero] at h
        omega
      have hadd := TauCeti.Place.ord_add_eq_min_of_ord_ne P hsne hene
        (by rw [hsord]; push_cast at h ⊢; omega)
      rw [← hsplit, hord, hsord] at hadd
      have : (j : ℤ) ≤ P.ord e := by push_cast at h; omega
      rw [min_eq_left this] at hadd
      exact_mod_cast hadd.symm
  exact ⟨fun i h1 h2 => hmin i h1 (by omega), hjeq ▸ hcj⟩

/-- **`κ = 𝔽̄_p` has characteristic `p`**: `p` is not a unit of `𝒪_{ℂ_p}`, since `‖p‖ < 1`. -/
theorem charP_κ : CharP (κ p) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime), ← map_natCast (residue _),
    residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have hy1 : ‖(y : ℂ_[p])‖ ≤ 1 := by
    rw [PadicComplex.norm_eq_norm]
    exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[p]) (Γ₀ := NNReal)).mpr y.2
  have hpn : ‖(p : ℂ_[p])‖ = ‖(p : ℚ_[p])‖ := by
    rw [← PadicComplex.norm_extends']
    congr 1
    exact (map_natCast (algebraMap ℚ_[p] ℂ_[p]) p).symm
  have h2 : ‖(p : ℂ_[p])‖ * ‖(y : ℂ_[p])‖ = 1 := by
    have h : ((p : PadicComplexInt p) : ℂ_[p]) * y = 1 := by
      exact_mod_cast congrArg Subtype.val hy
    have h' := congrArg norm h
    rw [norm_mul, norm_one] at h'
    exact_mod_cast h'
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := hpn ▸ Padic.norm_p_lt_one
  nlinarith [norm_nonneg (y : ℂ_[p]), norm_nonneg (p : ℂ_[p])]

/-- **D3.8: residue disks at the zeros of the special differential** (draft §3, `metrodisks.tex`
l.62–80 and l.95–102).

Setting: `F/ℂ_p` is the function field of a curve `X` of genus `g` with `2g < p` (through the flat
monomorphism `η : Spec F → X`), `𝒳` is a good model of `X` over `𝒪_{ℂ_p}`, and `O_Y` (an
`OverInt p F`) is the valuation of the generic point of its special fibre
(`GoodModel.IsSpecialFibreValuation`). Its residue field `F_0` is a function field over
`κ = 𝔽̄_p` of the same genus `g`. The element `f ∈ F^×` has `|f|_Y = 1`
and `div f ∈ p^N Div(F)` with `N ≥ 1`, and its residue `f̄ ∈ F_0` is not a `p`-th power. So
`df̄/f̄` is a nonzero regular differential on the special fibre `Y_0`, the curve with function
field `F_0`. (For `N = 0` it isn't: `df̄/f̄` has poles at the zeros and poles of `f̄`, and the
claim fails, e.g. for `F = ℂ_p(x)`, `O_Y` its Gauss point and `f = x`.)

Claim: there are finitely many residue disks `D_i` of `O_Y` (`ResidueDisk`, in
`MetroResidueDisk.lean`), one at each zero `x_i` of `df̄/f̄`, with:
* local frames `a_i = f g_i^{p^N}` (`g_i ∈ F^×`) that are units on `D_i`, whose expansion has
  `a_1, …, a_{b_i − 1} ∈ 𝔪` and `a_{b_i}` a unit, `2 ≤ b_i < p`: `dā_i/ā_i = df̄/f̄` has a zero of
  order `b_i − 1` at `x_i`;
* disjointness: a valuation subring over `𝒪_{ℂ_p}` that contains the rings `R` of two of the disks
  is `O_Y`;
* `Σ_i (b_i − 1) = 2g − 2`.

Proof. The claim divides into a statement about the model and one about the special fibre.
* `exists_modelDisks` (`ModelDisks.lean`, the geometry of the model): for every place `P` of
  `F_0`, that is, every closed point `x` of the special fibre, the residue disk `D_P` with
  `R = 𝒪_{𝒳,x}`, a coordinate `t` whose residue is a uniformizer at `P`, an expansion that reduces
  to the `t̄`-adic expansion at `P`, and a local frame `a = f h_P^{p^N} ∈ R` with `ā` a unit at
  `P`. Disks at different points are disjoint. This carries the main difficulty.
* `LogDifferential.exists_zeros_logDifferential` (`LogDifferential.lean`, on `F_0`): since `f̄`
  is not a `p`-th power and `p ∣ v_P(f̄)` everywhere (from the frames, `N ≥ 1`), `df̄/f̄` is
  regular and its zeros have total order `2g − 2`. At each `P`, `v_P(ā − ā(P)) = b_P`, one more
  than the order of `df̄/f̄`.

The disks of D3.8 are the `D_P` at the zeros `P` of `df̄/f̄`. The expansion of `ā` has its first
nonconstant term in degree `b_P` (`coeff_eq_zero_of_ord_sub`), and `b_P − 1 ≤ 2g − 2 < p − 2`. -/
theorem exists_residueDisks_kummer {F : Type} [Field F] [Algebra ℂ_[p] F]
    (hF : TauCeti.IsFunctionField ℂ_[p] F) (OY : OverInt p F)
    (X : SmoothProjCurve ℂ_[p]) (𝒳 : X.GoodModel (PadicComplexInt p))
    (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hY : 𝒳.IsSpecialFibreValuation η OY)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1))
    (hgenus : TauCeti.genus (κ p) (ResidueField OY.1) = TauCeti.genus ℂ_[p] F)
    (hp : 2 * TauCeti.genus ℂ_[p] F < p) {N : ℕ} (hN : N ≠ 0) (f : Fˣ)
    (hfY : OY.1.valuation f = 1)
    (hdiv : ∃ D : TauCeti.Divisor ℂ_[p] F, TauCeti.Divisor.principal hF f = ((p ^ N : ℕ) : ℤ) • D)
    (hnp : ∀ b : ResidueField OY.1,
      b ^ p ≠ residue OY.1 ⟨f, (OY.1.valuation_le_one_iff _).mp hfY.le⟩) :
    ∃ (ι : Type) (_ : Fintype ι) (D : ι → ResidueDisk OY) (a : ∀ i, (D i).R) (b : ι → ℕ)
      (g : ι → Fˣ),
      (∀ i, 2 ≤ b i ∧ b i < p) ∧
      (∀ i, PowerSeries.constantCoeff ((D i).expand (a i)) ∉
        maximalIdeal (PadicComplexInt p)) ∧
      (∀ i m, 1 ≤ m → m < b i →
        PowerSeries.coeff m ((D i).expand (a i)) ∈ maximalIdeal (PadicComplexInt p)) ∧
      (∀ i, PowerSeries.coeff (b i) ((D i).expand (a i)) ∉ maximalIdeal (PadicComplexInt p)) ∧
      (∀ i, ((a i : F)) = f * (g i : F) ^ (p ^ N)) ∧
      (∀ i j, i ≠ j → ∀ W : OverInt p F,
        (D i).R ≤ W.1.toSubring → (D j).R ≤ W.1.toSubring → W = OY) ∧
      ∑ i, (b i - 1) + 2 = 2 * TauCeti.genus ℂ_[p] F := by
  classical
  set F0 := ResidueField OY.1
  have : CharP (κ p) p := charP_κ p
  obtain ⟨Dk, hk, ht, hexp, hhY, hframe, hdisj⟩ :=
    exists_modelDisks p hF OY X 𝒳 η hη hY hF0 f hfY hdiv
  -- units of `O_Y` have nonzero residues
  have hres_ne : ∀ (x : F) (hx : x ∈ OY.1), OY.1.valuation x = 1 → residue OY.1 ⟨x, hx⟩ ≠ 0 := by
    intro x hx h1 h0
    rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff OY.1] at h0
    exact h0.ne h1
  have hfO : (f : F) ∈ OY.1 := (OY.1.valuation_le_one_iff _).mp hfY.le
  set fb : F0 := residue OY.1 ⟨f, hfO⟩ with hfb_def
  have hfb : fb ≠ 0 := hres_ne _ hfO hfY
  have hhO : ∀ P, (hk P : F) ∈ OY.1 := fun P => (OY.1.valuation_le_one_iff _).mp (hhY P).le
  have hhb : ∀ P, residue OY.1 ⟨hk P, hhO P⟩ ≠ 0 := fun P => hres_ne _ (hhO P) (hhY P)
  -- the residue of the frame is `f̄ h̄^{p^N}`
  have hframe_res : ∀ P (ha : (f : F) * (hk P : F) ^ (p ^ N) ∈ (Dk P).R),
      residue OY.1 ⟨_, (Dk P).le_OY ha⟩ = fb * residue OY.1 ⟨hk P, hhO P⟩ ^ (p ^ N) := by
    intro P ha
    have hsub : (⟨_, (Dk P).le_OY ha⟩ : OY.1) = ⟨f, hfO⟩ * ⟨hk P, hhO P⟩ ^ (p ^ N) :=
      Subtype.ext (by simp)
    rw [hsub, map_mul, map_pow]
  -- `p` divides the order of `f̄` everywhere, since the frames are units
  have hdivp : ∀ P : TauCeti.Place (κ p) F0, (p : ℤ) ∣ P.ord ((Units.mk0 fb hfb : F0ˣ) : F0) := by
    intro P
    obtain ⟨ha, hord⟩ := hframe P
    rw [hframe_res P ha, P.ord_mul hfb (pow_ne_zero _ (hhb P)), P.ord_pow] at hord
    have hpN : (p : ℤ) ∣ ((p ^ N : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p hN
    have hfb_ord : P.ord fb = -(((p ^ N : ℕ) : ℤ) * P.ord (residue OY.1 ⟨hk P, hhO P⟩)) := by
      push_cast at hord ⊢
      linarith
    rw [Units.val_mk0, hfb_ord, dvd_neg]
    exact hpN.mul_right _
  have hnp' : ∀ c : F0, c ^ p ≠ ((Units.mk0 fb hfb : F0ˣ) : F0) := fun c => hnp c
  have hp' : 2 * TauCeti.genus (κ p) F0 < p := hgenus ▸ hp
  obtain ⟨S, b, hb2, -, hordb, hsum⟩ :=
    LogDifferential.exists_zeros_logDifferential hF0 hp' (Units.mk0 fb hfb) hnp' hdivp
  refine ⟨S, inferInstance, fun i => Dk i.1, fun i => ⟨_, (hframe i.1).choose⟩, fun i => b i.1,
    fun i => hk i.1, fun i => hb2 i.1 i.2, ?_⟩
  -- the expansion of the frame at a zero `P` of `df̄/f̄`
  have hcoeffs : ∀ i : S,
      residue (PadicComplexInt p)
          (PowerSeries.coeff 0 ((Dk i.1).expand ⟨_, (hframe i.1).choose⟩)) ≠ 0 ∧
        (∀ m, 1 ≤ m → m < b i.1 → residue (PadicComplexInt p)
          (PowerSeries.coeff m ((Dk i.1).expand ⟨_, (hframe i.1).choose⟩)) = 0) ∧
        residue (PadicComplexInt p)
          (PowerSeries.coeff (b i.1) ((Dk i.1).expand ⟨_, (hframe i.1).choose⟩)) ≠ 0 := by
    intro i
    set P := i.1
    set ha := (hframe P).choose
    set abar := residue OY.1 ⟨_, (Dk P).le_OY ha⟩ with habar
    have hord0 : P.ord abar = 0 := (hframe P).choose_spec
    set c : ℕ → κ p := fun m => residue (PadicComplexInt p)
      (PowerSeries.coeff m ((Dk P).expand ⟨_, ha⟩)) with hc
    set tb := residue OY.1 ⟨(Dk P).t, (Dk P).le_OY (Dk P).t.2⟩
    have hexpm : ∀ m : ℕ,
        abar - ∑ i ∈ Finset.range m, algebraMap (κ p) F0 (c i) * tb ^ i = 0 ∨
          (m : ℤ) ≤ P.ord (abar - ∑ i ∈ Finset.range m, algebraMap (κ p) F0 (c i) * tb ^ i) :=
      fun m => hexp P ⟨_, ha⟩ m
    -- `ā` is not a constant, since `f̄` is not a `p`-th power
    have hne : abar - algebraMap (κ p) F0 (c 0) ≠ 0 := by
      intro h0
      obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (c 0) (Fact.out : p.Prime).pos
      have hNp : p ^ N = p * p ^ (N - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN)]
      refine hnp (algebraMap (κ p) F0 β * (residue OY.1 ⟨hk P, hhO P⟩ ^ (p ^ (N - 1)))⁻¹) ?_
      rw [mul_pow, ← map_pow, hβ, inv_pow, ← pow_mul, mul_comm (p ^ (N - 1)), ← hNp,
        ← sub_eq_zero.mp h0, habar, hframe_res P ha, mul_inv_cancel_right₀ (pow_ne_zero _ (hhb P))]
    have hpos : 0 < P.ord (abar - algebraMap (κ p) F0 (c 0)) := by
      rcases hexpm 1 with h | h
      · rw [Finset.sum_range_one, pow_zero, mul_one] at h
        exact absurd h hne
      · rw [Finset.sum_range_one, pow_zero, mul_one] at h
        push_cast at h
        omega
    have hc0 : c 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero, sub_zero, hord0] at hpos
      exact lt_irrefl _ hpos
    -- `v_P(ā − c̄_0) = b_P`
    have hbP : P.ord (abar - algebraMap (κ p) F0 (c 0)) = b P := by
      have key := hordb P (Units.mk0 (residue OY.1 ⟨hk P, hhO P⟩ ^ (p ^ (N - 1)))
        (pow_ne_zero _ (hhb P))) (c 0)
      have hframe' : ((Units.mk0 fb hfb : F0ˣ) : F0) *
          ((Units.mk0 (residue OY.1 ⟨hk P, hhO P⟩ ^ (p ^ (N - 1))) (pow_ne_zero _ (hhb P)) :
            F0ˣ) : F0) ^ p = abar := by
        rw [Units.val_mk0, Units.val_mk0, ← pow_mul, mul_comm (p ^ (N - 1)), ← pow_succ',
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN), habar, hframe_res P ha]
      rw [hframe'] at key
      exact key hord0 hpos
    have hb1 : 1 ≤ b P := by have := hb2 P i.2; omega
    obtain ⟨hlow, hcb⟩ := coeff_eq_zero_of_ord_sub P (ht P) c hb1 hne hbP (hexpm (b P + 1))
    exact ⟨hc0, hlow, hcb⟩
  refine ⟨fun i => ?_, fun i m h1 h2 => ?_, fun i => ?_, fun i => rfl, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← residue_eq_zero_iff]
    exact (hcoeffs i).1
  · rw [← residue_eq_zero_iff]
    exact (hcoeffs i).2.1 m h1 h2
  · rw [← residue_eq_zero_iff]
    exact (hcoeffs i).2.2
  · intro i j hij W hi hj
    exact hdisj i.1 j.1 (fun h => hij (Subtype.ext h)) W hi hj
  · rw [← hgenus, ← hsum, Finset.sum_coe_sort S (fun P => b P - 1)]

/-- **The central residue curve** (D3.6 and D3.3; draft §3, `metrodisks.tex` l.112–121). Let
`F/ℂ_p` be a field and `O_Y` a valuation subring over `𝒪_{ℂ_p}` whose residue field `F_0` is a
function field over `κ = 𝔽̄_p`. Let `f ∈ F^×` have `|f|_Y = 1`, with `f̄ ∈ F_0` not a `p`-th power,
and let `F_D/F` have a power basis whose generator `u` satisfies `u^{p^N} = f`, of dimension
`p^N`. Then `O_Y` has an extension `w_0` to `F_D` whose residue field is a function field over `κ`
with the genus and the `p`-rank (`Standard.funFieldPRank`) of `F_0`. It is purely inseparable
over `F_0`: `y^{p^N}` is the residue of an element of `O_Y` for every `y ∈ κ(w_0)`.

Proof: `MonogenicValuation.Data.kummer` (D3.6, #918) gives the unique extension `w_0`, with
residue field `F_0[X]/(X^{p^N} − f̄)`. Since `f̄` is not a `p`-th power and `[F_0 : F_0^p] = p`,
this is `F_0^{1/p^N}`, a Frobenius twist of `F_0`, which has the same genus and `p`-rank (D3.3,
#896). For `N = 0`, `F_D = F` and `w_0` corresponds to `O_Y`.

The hypothesis `p ≠ 2 ∨ N = 0` is what `MonogenicValuation.Data.kummer` needs: its irreducibility
of `X^{p^N} − f` comes from Mathlib's, for odd `p`. (The claim also holds for `p = 2`.) The D3
assembly uses it for `N = 0` with any `p`, and for `N ≥ 1` with `p ≠ 2`. -/
theorem exists_centralResidueCurve {F : Type} [Field F] [Algebra ℂ_[p] F]
    (OY : OverInt p F) (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) {N : ℕ}
    (hp2 : p ≠ 2 ∨ N = 0) (f : Fˣ)
    (hfY : OY.1.valuation f = 1)
    (hnp : ∀ b : ResidueField OY.1,
      b ^ p ≠ residue OY.1 ⟨f, (OY.1.valuation_le_one_iff _).mp hfY.le⟩)
    {FD : Type} [Field FD] [Algebra F FD] [Algebra ℂ_[p] FD] [IsScalarTower ℂ_[p] F FD]
    (pb : PowerBasis F FD) (hu : pb.gen ^ (p ^ N) = algebraMap F FD f) (hdim : pb.dim = p ^ N) :
    ∃ w₀ : OverInt p FD, w₀.1.comap (algebraMap F FD) = OY.1 ∧
      TauCeti.IsFunctionField (κ p) (ResidueField w₀.1) ∧
      TauCeti.genus (κ p) (ResidueField w₀.1) = TauCeti.genus (κ p) (ResidueField OY.1) ∧
      (∀ h₀ : TauCeti.IsFunctionField (κ p) (ResidueField w₀.1),
        Standard.funFieldPRank p h₀ = Standard.funFieldPRank p hF0) ∧
      ∀ y : ResidueField w₀.1, ∃ a ∈ OY.1, ∃ h : algebraMap F FD a ∈ w₀.1,
        y ^ p ^ N = residue w₀.1 ⟨algebraMap F FD a, h⟩ := by
  classical
  have : CharP (κ p) p := charP_κ p
  have : ExpChar (κ p) p := ExpChar.prime Fact.out
  set F0 := ResidueField OY.1
  have hfO : (f : F) ∈ OY.1 := (OY.1.valuation_le_one_iff _).mp hfY.le
  set fA : OY.1 := ⟨f, hfO⟩
  set fb : F0 := residue OY.1 fA
  -- the extension `w = O_Y[u]` of `O_Y` (D3.6)
  obtain ⟨d, hdpb⟩ : ∃ d : MonogenicValuation.Data OY.1 FD, d.pb = pb := by
    rcases hp2 with hp2 | hN
    · exact ⟨MonogenicValuation.Data.kummer Fact.out hp2 N fA hnp pb hu hdim, rfl⟩
    · subst hN
      refine ⟨{ pb := pb
                P := Polynomial.X - Polynomial.C fA
                monic := Polynomial.monic_X_sub_C fA
                aeval_gen := ?_
                natDegree_eq := ?_
                irreducible := ?_ }, rfl⟩
      · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rw [pow_zero, pow_one] at hu
        exact sub_eq_zero.mpr hu
      · rw [Polynomial.natDegree_X_sub_C, hdim, pow_zero]
      · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_sub_C _)
  set w := d.valuationSubring
  have hw : w.comap (algebraMap F FD) = OY.1 := d.comap_valuationSubring
  have hwO : w.comap (algebraMap ℂ_[p] FD) = PadicComplexInt p := by
    rw [IsScalarTower.algebraMap_eq ℂ_[p] F FD, ← ValuationSubring.comap_comap, hw]
    exact OY.2
  let w₀ : OverInt p FD := ⟨w, hwO⟩
  let _ : Algebra (κ p) (ResidueField w) := Standard.residueAlgebra hwO
  refine ⟨w₀, hw, ?_⟩
  -- `F_0 → κ(w)`, compatible with `κ`
  have := (OAI.NumberTheory.Transcendence.RZ.local_iff (algebraMap F FD) (integralMap hw)
    (fun _ => rfl)).mpr hw
  let _ : Algebra F0 (ResidueField w) := (ResidueField.map (integralMap hw)).toAlgebra
  have halg : ∀ a : OY.1, algebraMap F0 (ResidueField w) (residue OY.1 a) =
      residue w (integralMap hw a) := fun _ => rfl
  have : IsScalarTower (κ p) F0 (ResidueField w) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    obtain ⟨a, rfl⟩ := residue_surjective x
    exact congrArg (residue w) (Subtype.ext (IsScalarTower.algebraMap_apply ℂ_[p] F FD a))
  have : CharP F0 p := charP_of_injective_algebraMap (algebraMap (κ p) F0).injective p
  have : ExpChar F0 p := ExpChar.prime Fact.out
  have : CharP (ResidueField w) p :=
    charP_of_injective_algebraMap (algebraMap (κ p) (ResidueField w)).injective p
  have : ExpChar (ResidueField w) p := ExpChar.prime Fact.out
  -- the residue `ū` of `u`, with `ū^{p^N} = f̄`, generates `κ(w)` over `F_0`
  have hu_mem : pb.gen ∈ w := by
    have h := d.ev_mem Polynomial.X
    rw [d.ev_X, hdpb] at h
    exact d.mem_valuationSubring.mpr h
  set ub : ResidueField w := residue w ⟨pb.gen, hu_mem⟩
  have hub : ub ^ (p ^ N) = algebraMap F0 (ResidueField w) fb := by
    rw [← map_pow, halg]
    exact congrArg (residue w) (Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hu))
  have hgen : ∀ y : ResidueField w, ∃ q : Polynomial F0, Polynomial.aeval ub q = y := by
    have key : (residue w).comp d.evV =
        (Polynomial.aeval ub).toRingHom.comp (Polynomial.mapRingHom (residue OY.1)) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
        exact congrArg (residue w) (Subtype.ext (d.ev_C a))
      · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
        exact congrArg (residue w) (Subtype.ext (d.ev_X.trans (congrArg _ hdpb)))
    intro y
    obtain ⟨z, rfl⟩ := residue_surjective y
    obtain ⟨q, rfl⟩ := d.evV_surjective z
    exact ⟨q.map (residue OY.1), (congrArg (fun φ => φ q) key).symm⟩
  have hfrob : ∀ q : Polynomial F0, Polynomial.aeval ub q ^ (p ^ N) = algebraMap F0 (ResidueField w)
      (Polynomial.aeval fb (q.map (iterateFrobenius F0 p N))) := by
    have key : (iterateFrobenius (ResidueField w) p N).comp (Polynomial.aeval ub).toRingHom =
        (algebraMap F0 (ResidueField w)).comp ((Polynomial.aeval fb).toRingHom.comp
          (Polynomial.mapRingHom (iterateFrobenius F0 p N))) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp [iterateFrobenius_def]
      · simp [iterateFrobenius_def, hub]
    intro q
    exact congrArg (fun φ => φ q) key
  -- `F_0` is generated by its `p^n`-th powers and `f̄`
  have hT1 : ∀ x : F0, x ∈ Subring.closure (Set.range (frobenius F0 p) ∪ {fb}) := by
    set E := (frobenius F0 p).fieldRange
    have hfin : Module.finrank E F0 = p :=
      TauCeti.IsFunctionField.finrank_fieldRange_frobenius hF0 p
    have : FiniteDimensional E F0 :=
      Module.finite_of_finrank_pos (by rw [hfin]; exact (Fact.out : p.Prime).pos)
    have hfE : fb ∉ E := by
      intro h
      obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.mp h
      exact hnp b hb
    have hint : IsIntegral E fb := by
      refine ⟨Polynomial.X ^ p - Polynomial.C ⟨fb ^ p, RingHom.mem_fieldRange.mpr ⟨fb, rfl⟩⟩,
        Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      exact sub_eq_zero.mpr rfl
    have htop : IntermediateField.adjoin E {fb} = ⊤ := by
      have hmul := Module.finrank_mul_finrank E (IntermediateField.adjoin E {fb}) F0
      rw [hfin] at hmul
      rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp (Dvd.intro _ hmul) with h1 | hp
      · exact absurd (IntermediateField.adjoin_simple_eq_bot_iff.mp
          (IntermediateField.finrank_eq_one_iff.mp h1)) fun h => hfE (by
            obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp h
            exact hc ▸ c.2)
      · refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
        rw [hp, IntermediateField.finrank_top', hfin]
    intro x
    have hx : x ∈ (IntermediateField.adjoin E {fb}).toSubalgebra := by rw [htop]; trivial
    rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun y hy => (Set.mem_singleton_iff.mp hy ▸ hint).isAlgebraic)] at hx
    have hx' : x ∈ (Algebra.adjoin E {fb}).toSubring := hx
    rw [Algebra.adjoin_eq_ring_closure] at hx'
    have hrange : Set.range (algebraMap E F0) = Set.range (frobenius F0 p) := by
      ext y
      constructor
      · rintro ⟨c, rfl⟩
        exact RingHom.mem_fieldRange.mp c.2
      · rintro ⟨b, rfl⟩
        exact ⟨⟨_, RingHom.mem_fieldRange.mpr ⟨b, rfl⟩⟩, rfl⟩
    rwa [hrange] at hx'
  have hTn : ∀ n : ℕ, ∀ x : F0,
      x ∈ Subring.closure (Set.range (iterateFrobenius F0 p n) ∪ {fb}) := by
    intro n
    induction n with
    | zero =>
      intro x
      exact Subring.subset_closure (Or.inl ⟨x, by simp⟩)
    | succ n ih =>
      intro x
      refine (Subring.closure_le.mpr ?_) (ih x)
      rintro _ (⟨y, rfl⟩ | h)
      · have hy : iterateFrobenius F0 p n y ∈
            (Subring.closure (Set.range (frobenius F0 p) ∪ {fb})).map (iterateFrobenius F0 p n) :=
          ⟨y, hT1 y, rfl⟩
        rw [RingHom.map_closure] at hy
        refine (Subring.closure_le.mpr ?_) hy
        rintro _ ⟨z, (⟨v, rfl⟩ | hz), rfl⟩
        · refine Subring.subset_closure (Or.inl ⟨v, ?_⟩)
          rw [iterateFrobenius_def, iterateFrobenius_def, frobenius_def, ← pow_mul, pow_succ']
        · rw [Set.mem_singleton_iff.mp hz, iterateFrobenius_def]
          refine pow_mem ?_ _
          exact Subring.subset_closure (Or.inr rfl)
      · rw [Set.mem_singleton_iff.mp h]
        exact Subring.subset_closure (Or.inr rfl)
  -- the Frobenius twist: `y ↦ y^{p^N}` maps `κ(w)` onto `F_0`
  have h₁ : ∀ y : ResidueField w, ∃ x : F0, algebraMap F0 (ResidueField w) x = y ^ p ^ N := by
    intro y
    obtain ⟨q, rfl⟩ := hgen y
    exact ⟨_, (hfrob q).symm⟩
  have h₂ : ∀ x : F0, ∃ y : ResidueField w, y ^ p ^ N = algebraMap F0 (ResidueField w) x := by
    let T : Subring F0 :=
      { carrier := {x | ∃ y : ResidueField w, y ^ p ^ N = algebraMap F0 (ResidueField w) x}
        zero_mem' := ⟨0, by rw [zero_pow (expChar_pow_pos (ResidueField w) p N).ne', map_zero]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by
          rintro a b ⟨y, hy⟩ ⟨z, hz⟩
          exact ⟨y + z, by rw [add_pow_expChar_pow, hy, hz, map_add]⟩
        mul_mem' := by
          rintro a b ⟨y, hy⟩ ⟨z, hz⟩
          exact ⟨y * z, by rw [mul_pow, hy, hz, map_mul]⟩
        neg_mem' := by
          rintro a ⟨y, hy⟩
          exact ⟨-y, by rw [neg_pow, neg_one_pow_expChar_pow, neg_one_mul, hy, map_neg]⟩ }
    have hT : Subring.closure (Set.range (iterateFrobenius F0 p N) ∪ {fb}) ≤ T := by
      rw [Subring.closure_le]
      rintro _ (⟨c, rfl⟩ | h)
      · exact ⟨algebraMap F0 _ c, by rw [← map_pow, iterateFrobenius_def]⟩
      · rw [Set.mem_singleton_iff.mp h]
        exact ⟨ub, hub⟩
    exact fun x => hT (hTn N x)
  -- `κ(w)` is a function field, a Frobenius twist of `F_0`
  have : Module.Finite F0 (ResidueField w) := by
    have hint : IsIntegral F0 ub :=
      ⟨Polynomial.X ^ p ^ N - Polynomial.C fb,
        Polynomial.monic_X_pow_sub_C _ (expChar_pow_pos F0 p N).ne', by simp [hub]⟩
    have htop : Algebra.adjoin F0 {ub} = ⊤ := by
      refine eq_top_iff.mpr fun y _ => ?_
      obtain ⟨q, rfl⟩ := hgen y
      exact Polynomial.aeval_mem_adjoin_singleton _ _
    have hfg := hint.fg_adjoin_singleton
    rw [htop, Algebra.top_toSubmodule] at hfg
    exact ⟨hfg⟩
  have hfun : TauCeti.IsFunctionField (κ p) (ResidueField w) := hF0.finite_extension
  -- `κ(w)` is purely inseparable over `F_0`
  have hpi : ∀ y : ResidueField w, ∃ a ∈ OY.1, ∃ h : algebraMap F FD a ∈ w,
      y ^ p ^ N = residue w ⟨algebraMap F FD a, h⟩ := by
    intro y
    obtain ⟨x, hx⟩ := h₁ y
    obtain ⟨a, rfl⟩ := residue_surjective x
    exact ⟨a, a.2, (integralMap hw a).2, by rw [← hx, halg]; rfl⟩
  refine ⟨hfun, Curves.genus_eq_of_isFrobeniusTwist N h₁ h₂, fun h₀ => ?_, hpi⟩
  obtain ⟨e⟩ := Curves.nonempty_pic0_addEquiv_of_isFrobeniusTwist hF0 h₀ N h₁ h₂
  exact (Standard.tateCongr p e).finrank_eq

/-- **D3.9: the valuations are defined over a finite extension** (requirement (d) of S1 on #870;
draft §3 l.62–66, "over a finite extension"). This is what lets S1
(`Standard.exists_goodModel_specialFibre_splitting`, #1977) give good reduction of one curve over
the ring of integers of a finite `E'`, rather than only potentially. One `E'` for all `n`, as Lemma 4.1 (i)
needs, is step D4 (#1012).

Setting: `k ⊆ ℂ_p` with values in `p^ℤ`, `E ⊆ ℂ_p` finite over `k`, `F_E` the function field of a
curve over `E`, and `F` its function field over `ℂ_p`, generated by `F_E` and `ℂ_p`. Let `s` be a
finite set of valuation subrings of `F` over `𝒪_{ℂ_p}` whose residue fields are function fields
over `κ = 𝔽̄_p` (points of type II).

Claim: there is a finite `E' ⊇ E` in `ℂ_p` such that every `w ∈ s` is defined over every finite
`E'' ⊇ E'` (`Standard.IsDefinedOver`). Here the function field `F_E''` over `E''` is given with its
algebra structures, and its image in `F` is the subfield generated by `F_E` and `E''`. The fields
`E` and `E''` act on `F` through `ℂ_p` (Mathlib's instance for an intermediate field).

Proof: write `L(E'') ⊆ F` for the subfield generated by `F_E` and `E''`; it is the image of
`F_E''`. For one `w ∈ s` (`exists_definedOver_subfield`, `DefinedOverExtension.lean`), Epp's
elimination of ramification gives a finite `E_1` such that `e(w|_{L(E'')} | E'') = 1` for
every finite `E'' ⊇ E_1` (`Standard.exists_weakSolution_valuation`). Density of the algebraic
numbers in `ℂ_p` gives a finite `E_2` such that the residues of `L(E_2)` generate `κ(w)` over `κ`
(`exists_adjoin_residue_eq_top`), and then so do those of every `L(E'')` with `E'' ⊇ E_2`. Take
for `E'` the compositum of `E` and these fields over the finitely many `w ∈ s`.
-/
theorem exists_isDefinedOver {k : Type} [Field k] [Algebra k ℂ_[p]]
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E]
    {FE : Type} [Field FE] [Algebra E FE] (hFE : IsCurveFunctionField E FE)
    {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FE F] [IsScalarTower E FE F]
    (hF : IsCurveFunctionField ℂ_[p] F)
    (hgen : IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FE F)) = ⊤)
    (s : Finset (OverInt p F))
    (hs : ∀ w ∈ s, TauCeti.IsFunctionField (κ p) (ResidueField w.1)) :
    ∃ E' : IntermediateField k ℂ_[p], FiniteDimensional k E' ∧ E ≤ E' ∧
      ∀ E'' : IntermediateField k ℂ_[p], FiniteDimensional k E'' → E' ≤ E'' →
        ∀ (FE'' : Type) [Field FE''] [Algebra E'' FE''] [Algebra FE'' F]
          [IsScalarTower E'' FE'' F],
          Set.range (algebraMap FE'' F) =
            (Subfield.closure (Set.range (algebraMap FE F) ∪ Set.range (algebraMap E'' F)) :
              Set F) →
          ∀ w ∈ s, Standard.IsDefinedOver E'' FE'' w.1 w.2 := by
  classical
  have key : ∃ E' : IntermediateField k ℂ_[p], FiniteDimensional k E' ∧ E ≤ E' ∧
      ∀ E'' : IntermediateField k ℂ_[p], FiniteDimensional k E'' → E' ≤ E'' → ∀ w ∈ s,
        (∀ y ∈ Subfield.closure (Set.range (algebraMap FE F) ∪ algebraMap ℂ_[p] F '' E''),
          y ≠ 0 → ∃ c ∈ E'', w.1.valuation y = w.1.valuation (algebraMap ℂ_[p] F c)) ∧
        IntermediateField.adjoin (κ p) {y : ResidueField w.1 | ∃ x ∈ Subfield.closure
          (Set.range (algebraMap FE F) ∪ algebraMap ℂ_[p] F '' E''), ∃ hx : x ∈ w.1,
            residue w.1 ⟨x, hx⟩ = y} = ⊤ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨E, inferInstance, le_rfl, fun _ _ _ w hw => absurd hw (by simp)⟩
    | insert w s _ ih =>
      obtain ⟨E1, hE1, hEE1, h1⟩ := ih fun v hv => hs v (Finset.mem_insert_of_mem hv)
      obtain ⟨E2, hE2, -, h2⟩ := exists_definedOver_subfield p hk E hFE hF hgen w
        (hs w (Finset.mem_insert_self _ _))
      refine ⟨E1 ⊔ E2, inferInstance, hEE1.trans le_sup_left, fun E'' hE'' hle v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact h2 E'' hE'' (le_sup_right.trans hle)
      · exact h1 E'' hE'' (le_sup_left.trans hle) v hv
  obtain ⟨E', hE', hEE', hkey⟩ := key
  refine ⟨E', hE', hEE', ?_⟩
  intro E'' hE'' hle FE'' _ _ _ _ hrange w hw
  have hE''F : Set.range (algebraMap E'' F) = algebraMap ℂ_[p] F '' E'' := by
    ext y
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, c.2, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
  rw [hE''F] at hrange
  have hmem : ∀ x : FE'', algebraMap FE'' F x ∈ Subfield.closure
      (Set.range (algebraMap FE F) ∪ algebraMap ℂ_[p] F '' E'') := fun x => by
    rw [← SetLike.mem_coe, ← hrange]
    exact ⟨x, rfl⟩
  obtain ⟨hval, hres⟩ := hkey E'' hE'' hle w hw
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨c, hc, hcv⟩ := hval _ (hmem x) ((map_ne_zero _).mpr hx)
    exact ⟨⟨c, hc⟩, hcv⟩
  · refine (congrArg (IntermediateField.adjoin (κ p)) ?_).trans hres
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hmem x, hx, rfl⟩
    · rintro ⟨x, hx, hxw, rfl⟩
      rw [← SetLike.mem_coe, ← hrange] at hx
      obtain ⟨x', rfl⟩ := hx
      exact ⟨x', hxw, rfl⟩

/-- The restriction to `F` of a valuation subring of `F_D` over `𝒪_{ℂ_p}`. -/
def OverInt.restrict {F FD : Type} [Field F] [Algebra ℂ_[p] F] [Field FD] [Algebra F FD]
    [Algebra ℂ_[p] FD] [IsScalarTower ℂ_[p] F FD] (w : OverInt p FD) : OverInt p F :=
  ⟨w.1.comap (algebraMap F FD), by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact w.2⟩

/-! ### The output of D3 -/

/-- **Step D3: the residue curves of a Kummer cover** (draft §3, `metrodisks.tex` l.80–215; plan
#868, item #869; the form agreed with S1 on #870).

Let `F/ℂ_p` be the function field of a curve `X` (through the flat monomorphism `η : Spec F → X`)
with a good model `𝒳` over `𝒪_{ℂ_p}`, and `O_Y` the valuation of the generic point of the special
fibre (`GoodModel.IsSpecialFibreValuation`). Its residue field `F_0` is a function field over
`κ = 𝔽̄_p` of the genus `g` of `F`, with `2g < p`. Let `f ∈ F^×` be
a unit at `O_Y` with `div f ∈ p^N Div(F)` and `f̄` not a `p`-th power, and let `F_D = F(u)` with
`u^{p^N} = f` and `[F_D : F] = p^N`. Then there is a finite set `ws` of valuation subrings of `F_D`
over `𝒪_{ℂ_p}` whose residue fields are function fields over `κ`, with `Σ_{w ∈ ws} g(κ(w)) =
g(F_D)`, containing a `w_0` over `O_Y` such that `κ(w_0)` has the `p`-rank of `F_0`, while the
other residue fields have `p`-rank `0`.

Proof: `ws` consists of
* the central valuation `w_0` over `O_Y` (`exists_centralResidueCurve`, from D3.6 and D3.3), of
  genus `g`;
* for each residue disk `D_i` of `exists_residueDisks_kummer`, the Artin–Schreier valuations of
  `ResidueDisk.exists_artinSchreier` (D3.7) for `a_i = f g_i^{p^N}` and `u_i = u g_i`. Their genera
  add up to `(b_i − 1)(p^N − 1)/2`, and they have `p`-rank `0`.

These sets are disjoint: the valuations of D3.7 lie over valuations other than `O_Y` that contain
the ring of their disk, and the disks are disjoint. So the genera add up to
`g + (2g − 2)(p^N − 1)/2 = 1 + p^N (g − 1)`, which is `g(F_D)` by D3.4
(`KummerGenus.genus_add_pow_eq_kummer`). For `N = 0`, `ws = {w_0}` and `g(F_D) = g`. -/
theorem exists_residueCurves_kummer {F : Type} [Field F] [Algebra ℂ_[p] F]
    (hF : TauCeti.IsFunctionField ℂ_[p] F) (OY : OverInt p F)
    (X : SmoothProjCurve ℂ_[p]) (𝒳 : X.GoodModel (PadicComplexInt p))
    (η : SAV.spec ℂ_[p] F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hY : 𝒳.IsSpecialFibreValuation η OY)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1))
    (hgenus : TauCeti.genus (κ p) (ResidueField OY.1) = TauCeti.genus ℂ_[p] F)
    (hp : 2 * TauCeti.genus ℂ_[p] F < p) {N : ℕ} (f : Fˣ) (hfY : OY.1.valuation f = 1)
    (hdiv : ∃ D : TauCeti.Divisor ℂ_[p] F, TauCeti.Divisor.principal hF f = ((p ^ N : ℕ) : ℤ) • D)
    (hnp : ∀ b : ResidueField OY.1,
      b ^ p ≠ residue OY.1 ⟨f, (OY.1.valuation_le_one_iff _).mp hfY.le⟩)
    {FD : Type} [Field FD] [Algebra F FD] [Algebra ℂ_[p] FD] [IsScalarTower ℂ_[p] F FD]
    (pb : PowerBasis F FD) (hu : pb.gen ^ (p ^ N) = algebraMap F FD f) (hdim : pb.dim = p ^ N) :
    ∃ ws : Finset (OverInt p FD),
      (∀ w ∈ ws, TauCeti.IsFunctionField (κ p) (ResidueField w.1)) ∧
      ∑ w ∈ ws, TauCeti.genus (κ p) (ResidueField w.1) = TauCeti.genus ℂ_[p] FD ∧
      ∃ w₀ ∈ ws, w₀.1.comap (algebraMap F FD) = OY.1 ∧
        (∀ h₀ : TauCeti.IsFunctionField (κ p) (ResidueField w₀.1),
          Standard.funFieldPRank p h₀ = Standard.funFieldPRank p hF0) ∧
        ∀ w ∈ ws, w ≠ w₀ → ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
          Standard.funFieldPRank p hw = 0 := by
  classical
  have hgD := KummerGenus.genus_add_pow_eq_kummer p hF f hdiv pb hu hdim
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- `N = 0`: `F_D = F`, and `ws = {w₀}`
    obtain ⟨w₀, hw₀Y, hw₀F, hw₀g, hw₀p, -⟩ :=
      exists_centralResidueCurve p OY hF0 (Or.inr rfl) f hfY hnp pb hu hdim
    refine ⟨{w₀}, fun w hw ↦ ?_, ?_, w₀, Finset.mem_singleton_self _, hw₀Y, hw₀p, ?_⟩
    · rw [Finset.mem_singleton.mp hw]
      exact hw₀F
    · rw [Finset.sum_singleton, hw₀g, hgenus]
      simp only [pow_zero, one_mul] at hgD
      omega
    · intro w hw hne
      exact absurd (Finset.mem_singleton.mp hw) hne
  obtain ⟨ι, _, D, a, b, g, hb, ha, hlow, hbm, hag, hdisj, hsum⟩ :=
    exists_residueDisks_kummer p hF OY X 𝒳 η hη hY hF0 hgenus hp hN.ne' f hfY hdiv hnp
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  obtain ⟨w₀, hw₀Y, hw₀F, hw₀g, hw₀p, -⟩ :=
    exists_centralResidueCurve p OY hF0 (Or.inl hp2) f hfY hnp pb hu hdim
  have hdeg : Module.finrank F FD = p ^ N := by rw [pb.finrank, hdim]
  have hS : ∀ i, ∃ S : Finset (OverInt p FD),
      (∀ w ∈ S, (D i).R ≤ (w.1.comap (algebraMap F FD)).toSubring ∧
        w.1.comap (algebraMap F FD) ≠ OY.1) ∧
      (∀ w ∈ S, TauCeti.IsFunctionField (κ p) (ResidueField w.1)) ∧
      (∀ w ∈ S, ∀ hw : TauCeti.IsFunctionField (κ p) (ResidueField w.1),
        Standard.funFieldPRank p hw = 0) ∧
      2 * ∑ w ∈ S, TauCeti.genus (κ p) (ResidueField w.1) = (b i - 1) * (p ^ N - 1) :=
    fun i ↦ (D i).exists_artinSchreier hp2 (hb i).1 (hb i).2 (a i) (ha i) (hlow i) (hbm i) hdeg
      (pb.gen * algebraMap F FD (g i)) (by rw [mul_pow, hu, ← map_pow, ← map_mul, hag i])
  choose S hSR hSF hSp hSg using hS
  have hdisjS : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro w hwi hwj
    exact (hSR i w hwi).2 (congrArg Subtype.val
      (hdisj i j hij (OverInt.restrict p w) (hSR i w hwi).1 (hSR j w hwj).1))
  have hw₀S : w₀ ∉ Finset.univ.biUnion S := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact fun i h ↦ (hSR i w₀ h).2 hw₀Y
  refine ⟨insert w₀ (Finset.univ.biUnion S), ?_, ?_, w₀, Finset.mem_insert_self _ _, hw₀Y,
    hw₀p, ?_⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hw₀F
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hw
      exact hSF i w hi
  · rw [Finset.sum_insert hw₀S,
      Finset.sum_biUnion fun i _ j _ hij ↦ hdisjS i j hij, hw₀g, hgenus]
    have h2 : 2 * ∑ i, ∑ w ∈ S i, TauCeti.genus (κ p) (ResidueField w.1) =
        (∑ i, (b i - 1)) * (p ^ N - 1) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ hSg i
    have hpN : 1 ≤ p ^ N := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    generalize ∑ i, ∑ w ∈ S i, TauCeti.genus (κ p) (ResidueField w.1) = X at h2 ⊢
    generalize ∑ i, (b i - 1) = s at h2 hsum
    generalize TauCeti.genus ℂ_[p] F = G at hsum hgD ⊢
    generalize TauCeti.genus ℂ_[p] FD = GD at hgD ⊢
    generalize p ^ N = P at h2 hgD hpN
    zify [hpN] at h2 hsum hgD ⊢
    have h : 2 * ((G : ℤ) + X) = 2 * GD := by
      linear_combination h2 + ((P : ℤ) - 1) * hsum - 2 * hgD
    omega
  · intro w hw hne
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact absurd rfl hne
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hw
      exact hSp i w hi

end SectionConjecture
