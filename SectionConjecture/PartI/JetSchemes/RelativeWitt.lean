import SectionConjecture.PartI.JetSchemes.WittDifferential

/-!
# Length-two Witt vectors with prescribed field of definition of the reduction

For a map R → S we take R ×[S] W₂(S) **before** reducing modulo p. This
retains information on the second coordinate up to addition of p-th powers
from R even when S is inseparable over R.
-/

namespace SectionConjecture.LocalCover.RelWitt

noncomputable section

variable (p : ℕ) [Fact p.Prime] {R S T U : Type} [CommRing R] [CommRing S]
  [CommRing T] [CommRing U] (i : R →+* S)

local notation "W₂" => TruncatedWittVector p 2

/-- The pullback ring R ×[S] W₂(S). -/
def ring : Subring (R × W₂ S) :=
  RingHom.eqLocus (i.comp (RingHom.fst _ _)) ((wittZero p S).comp (RingHom.snd _ _))

/-- The projection to R. -/
def fst : ring p i →+* R := (RingHom.fst _ _).comp (ring p i).subtype

/-- The projection to W₂(S). -/
def snd : ring p i →+* W₂ S := (RingHom.snd _ _).comp (ring p i).subtype

/-- The two projections agree over S. -/
theorem compat : i.comp (fst p i) = (wittZero p S).comp (snd p i) :=
  RingHom.ext fun x ↦ x.2

/-- The zeroth Witt coordinate comes from the first projection. -/
theorem coeff_zero (x : ring p i) : (snd p i x).coeff 0 = i (fst p i x) :=
  (wittZero_apply p (snd p i x)).symm.trans (DFunLike.congr_fun (compat p i).symm x)

/-- The two projections determine an element of the pullback ring. -/
theorem ext {x y : ring p i} (h : fst p i x = fst p i y) (h' : snd p i x = snd p i y) :
    x = y := Subtype.ext (Prod.ext h h')

/-- The element given by a compatible pair is unique. -/
theorem isPullback (a : R) (b : W₂ S) (h : i a = wittZero p S b) :
    ∃! x, fst p i x = a ∧ snd p i x = b :=
  ⟨⟨(a, b), h⟩, ⟨rfl, rfl⟩, fun _ hx ↦ ext p i hx.1 hx.2⟩

/-- Diagonal map from the Witt vectors of R. -/
def diag : W₂ R →+* ring p i :=
  ((wittZero p R).prod (truncatedWittMap p i)).codRestrict (ring p i) fun x ↦
    DFunLike.congr_fun (wittZero_comp_truncatedWittMap p i).symm x

/-- First projection of the diagonal map. -/
theorem fst_diag (x : W₂ R) : fst p i (diag p i x) = wittZero p R x := rfl
/-- Second projection of the diagonal map. -/
theorem snd_diag (x : W₂ R) : snd p i (diag p i x) = truncatedWittMap p i x := rfl

/-- Map of pullback rings for a commutative square of coefficient maps. -/
def map (j : T →+* U) (f : R →+* T) (g : S →+* U) (h : g.comp i = j.comp f) :
    ring p i →+* ring p j :=
  ((f.comp (fst p i)).prod ((truncatedWittMap p g).comp (snd p i))).codRestrict
    (ring p j) fun x ↦ by
      change j (f (fst p i x)) = wittZero p U (truncatedWittMap p g (snd p i x))
      rw [wittZero_apply, truncatedWittMap_coeff, coeff_zero]
      exact DFunLike.congr_fun h.symm _

/-- The relative Witt ring modulo p. -/
abbrev modP := (ring p i) ⧸ Ideal.span {(p : ring p i)}

/-- Projection to the quotient. -/
def mk : ring p i →+* modP p i := Ideal.Quotient.mk _

/-- Every class has a representative in the pullback ring. -/
theorem mk_surjective : Function.Surjective (mk p i) := Ideal.Quotient.mk_surjective

/-- The projection kills p. -/
theorem mk_p : mk p i p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- The induced homomorphism on the relative Witt rings modulo p. -/
def mapMod (j : T →+* U) (f : R →+* T) (g : S →+* U) (h : g.comp i = j.comp f) :
    modP p i →+* modP p j :=
  Ideal.Quotient.lift _ ((mk p j).comp (map p i j f g h)) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, RingHom.comp_apply, map_natCast, mk_p, zero_mul])

/-- Change of coefficients on a representative. -/
theorem mapMod_mk (j : T →+* U) (f : R →+* T) (g : S →+* U) (h : g.comp i = j.comp f)
    (x : ring p i) : mapMod p i j f g h (mk p i x) = mk p j (map p i j f g h x) := rfl

/-- Map on the quotients induced by the diagonal. -/
def diagMod : wittMod p R →+* modP p i :=
  Ideal.Quotient.lift _ ((mk p i).comp (diag p i)) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, RingHom.comp_apply, map_natCast, mk_p, zero_mul])

/-- The diagonal map is natural in a square of coefficient rings. -/
theorem mapMod_diagMod (j : T →+* U) (f : R →+* T) (g : S →+* U) (h : g.comp i = j.comp f) :
    (mapMod p i j f g h).comp (diagMod p i) = (diagMod p j).comp (wittModMap p f) := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := wittModMk_surjective p R x
  change mk p j (map p i j f g h (diag p i a)) = mk p j (diag p j (truncatedWittMap p f a))
  apply congrArg (mk p j)
  apply ext
  · exact DFunLike.congr_fun (wittZero_comp_truncatedWittMap p f).symm a
  · change truncatedWittMap p g (truncatedWittMap p i a) =
      truncatedWittMap p j (truncatedWittMap p f a)
    apply TruncatedWittVector.ext
    intro l
    simp only [truncatedWittMap_coeff]
    exact DFunLike.congr_fun h _

variable [CharP R p]

/-- First coordinate of the relative quotient. -/
def red : modP p i →+* R :=
  Ideal.Quotient.lift _ (fst p i) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul])

/-- Reduction of a representative is its first projection. -/
theorem red_mk (x : ring p i) : red p i (mk p i x) = fst p i x := rfl

/-- On the diagonal, reduction is the first Witt coordinate. -/
theorem red_diagMod : (red p i).comp (diagMod p i) = wittModRed p R := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := wittModMk_surjective p R x
  rfl

/-- Every element of the base has a relative lift. -/
theorem red_surjective : Function.Surjective (red p i) := by
  intro a
  obtain ⟨x, hx⟩ := wittModRed_surjective p a
  exact ⟨diagMod p i x, (DFunLike.congr_fun (red_diagMod p i) x).trans hx⟩

variable [CharP S p]

/-- The kernel of the first projection modulo p is square-zero. -/
theorem red_mul_eq_zero {x y : modP p i} (hx : red p i x = 0) (hy : red p i y = 0) :
    x * y = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective p i x
  obtain ⟨y, rfl⟩ := mk_surjective p i y
  rw [red_mk] at hx hy
  rw [← map_mul, ← map_zero (mk p i)]
  apply congrArg (mk p i)
  apply ext
  · rw [map_mul, hx, zero_mul, map_zero]
  · rw [map_mul, map_zero]
    apply wittZero_mul_eq_zero p (CharP.cast_eq_zero S p)
    · rw [wittZero_apply, coeff_zero, hx, map_zero]
    · rw [wittZero_apply, coeff_zero, hy, map_zero]

/-- The relative reduction map reflects units. -/
theorem red_local : IsLocalHom (red p i) := by
  constructor
  intro x hx
  obtain ⟨y, hy⟩ := red_surjective p i ↑hx.unit⁻¹
  have he : red p i (x * y - 1) = 0 := by
    rw [map_sub, map_mul, hy, _root_.map_one, sub_eq_zero]
    exact hx.unit.mul_inv
  have hn : IsNilpotent (x * y - 1) := ⟨2, by rw [sq, red_mul_eq_zero p i he he]⟩
  have hu := hn.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- Relative Witt vectors modulo p over a local base form a local ring. -/
theorem modP_local [IsLocalRing R] : IsLocalRing (modP p i) := by
  have : Nontrivial (modP p i) := Function.Surjective.nontrivial (red_surjective p i)
  have := red_local p i
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rw [← isUnit_map_iff (red p i) x, ← isUnit_map_iff (red p i) (1 - x), map_sub, _root_.map_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

end

end SectionConjecture.LocalCover.RelWitt
