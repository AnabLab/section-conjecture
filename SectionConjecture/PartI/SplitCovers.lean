import SectionConjecture.PartI.SplitNormLemmas

/-!
# The cyclic covers `D_χ` of the proof of Lemma 4.1 (step A of #868)

Draft §4, splitlocal.tex l.98–113, the first step of the proof of Lemma 4.1 (`lem:splitgood`):
"Choose one representative `χ` per unit orbit of rows `L/p^bL → ℤ/p^b` nonzero modulo `p` on `W`.
Extend it to `T_b` using any module splitting. Let `D_χ → X` be the cyclic cover for this
extension. […] Let `D_{χ,n} = D_χ ×_X Y_n`, `q_χ : Z_n → D_{χ,n}`. […] `q_χ` realizes the
quotient by `ker χ ⊆ L/p^bL`."

As for `Y_n` and `Z_n` (`SplitLocal.lean`), the covers are quotients of the local covers `C_N` by
groups of translations, `CoverQuotient`s, whose existence is a separate goal. Here
`T_b = J[p^b](Ω) = T/p^bT`, and a row of `T_b` is an additive map `χ : T_b → ℤ/p^b`. The draft's row
on `L/p^bL` extended to `T_b` is such a `χ`, and the choice of the extension is part of the data.

* `IsSelectedRow W χ`: `χ` is nonzero modulo `p` on the image of `W`.
* `DQuotient χ`: `D_χ = C_b / ker χ`, the cyclic cover of `X` of the row.
* `rowSubgroup 𝒢 hV hbn χ ⊆ J[p^n](Ω)`: the image of the kernel of `T → ℤ/p^b ⊕ U/p^nU`, the
  translations defining `D_{χ,n}`; `DnQuotient 𝒢 hV hbn χ`: `D_{χ,n} = D_χ ×_X Y_n`, the quotient
  of `C_n` by them.
* `rowProj qZ qDn : Z_n → D_{χ,n}` (the draft's `q_χ`), `rowFst qDn qD : D_{χ,n} → D_χ` and
  `rowSnd qDn qY : D_{χ,n} → Y_n`, with their compatibility with the quotient maps. `rowProj`
  exists for every `χ`, since `p^b L + p^n T` lies in the kernel of `T → ℤ/p^b ⊕ U/p^nU`
  (`subgroupOf_levelSubmodule_le_rowSubgroup`).

`D_χ` exists over a field `k` only if `ker χ` is stable under `Aut(Ω/k)`. That holds over a finite
extension `E'` of the local field over which `J[p^b]` is constant, so Lemma 4.1 uses these objects
with `k := E'`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pointwise

namespace SectionConjecture.SplitLocal

open LocalCover

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} (𝒢 : GoodModels 𝒥 z O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  (hV : V.comap (algebraMap k Ω) = O) {p : ℕ} [Fact p.Prime]

/-! ### Rows -/

/-- **A selected row** (splitlocal.tex l.99): a row `χ : T_b → ℤ/p^b` which is nonzero modulo `p`
on the image of `W`, i.e. `p^{b-1} χ(w) ≠ 0` for some `w ∈ W`. -/
def IsSelectedRow {b : ℕ} (W : Submodule ℤ_[p] (tate 𝒥 Ω p))
    (χ : Torsion 𝒥 Ω (p ^ b) →+ ZMod (p ^ b)) : Prop :=
  ∃ w ∈ W, p ^ (b - 1) • χ (torsionPoint 𝒥 p b w) ≠ 0

/-! ### The covers -/

variable (Ω z) in
/-- **`D_χ = C_b / ker χ`** (splitlocal.tex l.101–102): the cyclic cover of `X` of the row
`χ : T_b → ℤ/p^b`, the quotient of the local cover at level `p^b` by the translations in the
kernel of `χ`. Its geometric deck group over `X` is `T_b / ker χ ≅ im χ`. -/
abbrev DQuotient {b : ℕ} (χ : Torsion 𝒥 Ω (p ^ b) →+ ZMod (p ^ b)) : Type 1 :=
  CoverQuotient 𝒥 z Ω (p ^ b) χ.ker

/-- **The translations defining `D_{χ,n}`** (splitlocal.tex l.104–113): the elements `t` of
`J[p^n](Ω)` with `χ(p^{n-b} t) = 0` that lie in the image of `L`. This is the image of the kernel
of `T → ℤ/p^b ⊕ U/p^nU`, `x ↦ (χ(x mod p^b), x mod L + p^nT)`. -/
def rowSubgroup {b n : ℕ} (hbn : b ≤ n) (χ : Torsion 𝒥 Ω (p ^ b) →+ ZMod (p ^ b)) :
    AddSubgroup (Torsion 𝒥 Ω (p ^ n)) :=
  (χ.comp (torsionMap 𝒥 (pow_mul_pow_sub p hbn).symm)).ker ⊓
    subgroupOf 𝒥 p (connected 𝒥 z 𝒢 hV p) n

variable (Ω) in
/-- **`D_{χ,n} = D_χ ×_X Y_n`** (splitlocal.tex l.104–108): the quotient of the local cover at
level `p^n` by `rowSubgroup`. Its geometric deck group over `X` is the image of
`T → ℤ/p^b ⊕ U/p^nU`. -/
abbrev DnQuotient {b n : ℕ} (hbn : b ≤ n) (χ : Torsion 𝒥 Ω (p ^ b) →+ ZMod (p ^ b)) : Type 1 :=
  CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup 𝒢 hV hbn χ)

omit [Fact p.Prime] in
theorem torsionMap_mul_one {N : ℕ} (t : Torsion 𝒥 Ω N) :
    torsionMap 𝒥 (mul_one N).symm t = t :=
  Subtype.ext (by rw [coe_torsionMap, one_smul])

omit [Fact p.Prime] in
theorem map_torsionMap_mul_one {N : ℕ} (H : AddSubgroup (Torsion 𝒥 Ω N)) :
    H.map (torsionMap 𝒥 (mul_one N).symm) = H := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    rwa [torsionMap_mul_one]
  · exact fun ht ↦ ⟨t, ht, torsionMap_mul_one t⟩

/-- `p^b L + p^n T` lies in the kernel of `T → ℤ/p^b ⊕ U/p^nU`, for every row `χ`. So `Z_n` maps
to every `D_{χ,n}`. -/
theorem subgroupOf_levelSubmodule_le_rowSubgroup {b n : ℕ} (hbn : b ≤ n)
    (χ : Torsion 𝒥 Ω (p ^ b) →+ ZMod (p ^ b)) :
    subgroupOf 𝒥 p (levelSubmodule 𝒥 z 𝒢 hV p b n) n ≤ rowSubgroup 𝒢 hV hbn χ := by
  intro t ht
  refine ⟨?_, ?_⟩
  · change χ (torsionMap 𝒥 (pow_mul_pow_sub p hbn).symm t) = 0
    rw [torsionMap_eq_zero hbn ht, map_zero]
  · obtain ⟨x, hx, rfl⟩ := ht
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y, hyL, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    refine ⟨(p : ℤ_[p]) ^ b • y, Submodule.smul_mem _ _ hyL, ?_⟩
    change torsionPoint 𝒥 p n _ = torsionPoint 𝒥 p n _
    rw [map_add, proj_pow_smul le_rfl, add_zero]

/-! ### The maps -/

variable {𝒢 hV} {b n : ℕ} {hbn : b ≤ n} {χ : Torsion 𝒥 Ω (p ^ b) →+ ZMod (p ^ b)}

/-- **`q_χ : Z_n → D_{χ,n}`** (splitlocal.tex l.108–113): the map of quotients of `C_n` induced
by `p^b L + p^n T ⊆ ker(T → ℤ/p^b ⊕ U/p^nU)`. It is the quotient by `ker χ ⊆ L/p^bL`. -/
def rowProj (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (qDn : DnQuotient 𝒢 Ω hV hbn χ) :
    qZ.curve.toOver ⟶ qDn.curve.toOver :=
  qZ.map qDn (mul_one _).symm (by
    rw [map_torsionMap_mul_one]
    exact subgroupOf_levelSubmodule_le_rowSubgroup 𝒢 hV hbn χ)

@[reassoc (attr := simp)]
theorem π_rowProj (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (qDn : DnQuotient 𝒢 Ω hV hbn χ) :
    qZ.π ≫ rowProj qZ qDn = qDn.π := by
  rw [rowProj, CoverQuotient.π_map, LocalCover.map_one, Category.id_comp]

/-- **`D_{χ,n} → D_χ`**, the first projection of `D_{χ,n} = D_χ ×_X Y_n`: induced by
`C_n → C_b`, `(x, u) ↦ (x, p^{n-b} u)`. -/
def rowFst (qDn : DnQuotient 𝒢 Ω hV hbn χ) (qD : DQuotient z Ω χ) :
    qDn.curve.toOver ⟶ qD.curve.toOver :=
  qDn.map qD (pow_mul_pow_sub p hbn).symm (by
    rintro _ ⟨t, ht, rfl⟩
    exact ht.1)

@[reassoc (attr := simp)]
theorem π_rowFst (qDn : DnQuotient 𝒢 Ω hV hbn χ) (qD : DQuotient z Ω χ) :
    qDn.π ≫ rowFst qDn qD = LocalCover.map 𝒥 z (pow_mul_pow_sub p hbn).symm ≫ qD.π :=
  qDn.π_map qD _ _

/-- **`D_{χ,n} → Y_n`**, the second projection of `D_{χ,n} = D_χ ×_X Y_n`: the map of quotients
of `C_n` induced by `rowSubgroup ⊆ subgroupOf L`. -/
def rowSnd (qDn : DnQuotient 𝒢 Ω hV hbn χ) (qY : YQuotient 𝒥 z 𝒢 Ω hV p n) :
    qDn.curve.toOver ⟶ qY.curve.toOver :=
  qDn.map qY (mul_one _).symm (by
    rw [map_torsionMap_mul_one]
    exact inf_le_right)

@[reassoc (attr := simp)]
theorem π_rowSnd (qDn : DnQuotient 𝒢 Ω hV hbn χ) (qY : YQuotient 𝒥 z 𝒢 Ω hV p n) :
    qDn.π ≫ rowSnd qDn qY = qY.π := by
  rw [rowSnd, CoverQuotient.π_map, LocalCover.map_one, Category.id_comp]

/-- `D_{χ,n} → D_χ` and `D_{χ,n} → Y_n` lie over `X`. -/
theorem rowFst_toCurve (qDn : DnQuotient 𝒢 Ω hV hbn χ) (qD : DQuotient z Ω χ) :
    rowFst qDn qD ≫ qD.toCurve = qDn.toCurve :=
  CoverQuotient.map_toCurve _ _ _ _

theorem rowSnd_toCurve (qDn : DnQuotient 𝒢 Ω hV hbn χ) (qY : YQuotient 𝒥 z 𝒢 Ω hV p n) :
    rowSnd qDn qY ≫ qY.toCurve = qDn.toCurve :=
  CoverQuotient.map_toCurve _ _ _ _

end SectionConjecture.SplitLocal
