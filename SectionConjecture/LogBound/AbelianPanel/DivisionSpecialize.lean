import SectionConjecture.LogBound.AbelianPanel.DivisionAlong
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCharts

/-!
# Specialization of the division cone

For #2720, relativepaths 23–53. Factor the Cartesian projection of the
ambient group through the division cover. This identifies the cell of
the specialized division point with the fibre of the original cell and
commutes with multiplication on the marked pair.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Cell Geo AGp
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {B C : Type} [CommRing B] [CommRing C]

section Specialize

variable (ρ : H.A →+* B) (a : B →+* C) {τ : H.A →+* C} (e : a.comp ρ = τ)

include e in
lemma divisionSpecialize_eq : Sp.map a ≫ Sp.map ρ = Sp.map τ := by
  rw [← Sp.map_comp, e]

variable {G : AGp (Sp H.E)}

/-- Compare the two ambient groups directly over the original Hall. -/
def divisionSpecializeCart (G : AGp (Sp H.E)) :
    SFT.Cart (Sp.map a) (divisionGroup G τ).alg (divisionGroup G ρ).alg :=
  ((overHall G).cart (Sp.map τ)).factor ((overHall G).cart (Sp.map ρ))
    (Sp.map a) (divisionSpecialize_eq ρ a e)

lemma divisionSpecializeCart_hom (G : AGp (Sp H.E)) :
    (divisionSpecializeCart ρ a e G).hom ≫ (divisionCart G ρ).alg.hom =
      (divisionCart G τ).alg.hom :=
  SFT.Cart.factor_hom_assoc ((overHall G).cart (Sp.map τ))
    ((overHall G).cart (Sp.map ρ)) (Sp.map a) (divisionSpecialize_eq ρ a e)
    (G.alg.cart (toE H)).hom

private lemma base_cart_unique {S T : Scheme.{0}} {u : S ⟶ T}
    (c : SFT.Cart u (SFT.base S) (SFT.base T)) : c = SFT.Cart.base u := by
  apply SFT.Cart.ext
  have h : c.hom ≫ 𝟙 T = 𝟙 S ≫ u := c.over
  simpa only [Category.comp_id, Category.id_comp, SFT.Cart.base_hom] using h

private lemma cart_mul {S T : Scheme.{0}} {u : S ⟶ T} {U : AGp S} {V : AGp T}
    (c : AGp.Cart u U V) (N : ℕ) : c.alg.Comm c.alg (N • 𝟙 U).alg (N • 𝟙 V).alg := by
  change c.Comm c (N • 𝟙 U) (N • 𝟙 V)
  apply AGp.Cart.comm_of_pt
  intro R _ s x
  exact map_nsmul (c.pt rfl) N x

lemma divisionSpecializeCart_mul (G : AGp (Sp H.E)) (N : ℕ) :
    (divisionSpecializeCart ρ a e G).Comm (divisionSpecializeCart ρ a e G)
      (N • 𝟙 (divisionGroup G τ)).alg (N • 𝟙 (divisionGroup G ρ)).alg :=
  SFT.Cart.Comm.factor (Sp.map a)
    (cart_mul ((G.baseChange (toE H)).cart (Sp.map τ)) N)
    (cart_mul ((G.baseChange (toE H)).cart (Sp.map ρ)) N) (divisionSpecialize_eq ρ a e)

variable (D : G.pt (Sp.pt (ρ.comp (algebraMap H.E H.A))))

/-- The division point evaluated at the given map of coefficient rings. -/
def divisionSpecializePoint : G.pt (Sp.pt (τ.comp (algebraMap H.E H.A))) :=
  G.map a (by rw [Sp.pt_map, ← RingHom.comp_assoc, e]) D

lemma divisionSpecialize_section :
    (SFT.Cart.base (Sp.map a)).Comm (divisionSpecializeCart ρ a e G)
      (divisionSection τ (divisionSpecializePoint ρ a e D)) (divisionSection ρ D) := by
  unfold SFT.Cart.Comm
  apply (divisionCart G ρ).alg.pb.hom_ext
  · rw [Category.assoc, Category.assoc, divisionSpecializeCart_hom, divisionSection_cart,
      divisionSection_cart, SFT.Cart.base_hom, divisionSpecializePoint, AGp.val_map,
      Scheme.pt.hom_map]
  · rw [Category.assoc, Category.assoc, SFT.Cart.over, ← Category.assoc,
      SFT.Hom.over, SFT.Hom.over, SFT.Cart.base_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

lemma divisionSpecialize_marks (i : Option Unit) :
    (SFT.Cart.base (Sp.map a)).Comm (divisionSpecializeCart ρ a e G)
      (divisionMarks τ (divisionSpecializePoint ρ a e D) i) (divisionMarks ρ D i) := by
  cases i with
  | none =>
    simpa only [divisionSpecializePoint, map_zero, divisionMarks] using
      divisionSpecialize_section ρ a e (0 : G.pt (Sp.pt (ρ.comp (algebraMap H.E H.A))))
  | some _ => exact divisionSpecialize_section ρ a e D

/-- The actual Cartesian map from the specialized division cell. -/
def divisionSpecialize : Along (divisionCell τ (divisionSpecializePoint ρ a e D))
    (divisionCell ρ D) (Sp.map a) :=
  TwoMarks.along _ (divisionSpecialize_marks ρ a e D)

lemma divisionSpecialize_isCart : (divisionSpecialize ρ a e D).IsCart :=
  TwoMarks.along_isCart _ (divisionSpecialize_marks ρ a e D)

variable (Y : G.pt (Sp.pt (algebraMap H.E H.A)))

private lemma divisionSpecialize_fieldMarks (i : Option Unit) :
    (SFT.Cart.base (Sp.map a)).Comm (divisionSpecializeCart ρ a e G)
      (fieldMarks Y τ i) (fieldMarks Y ρ i) := by
  have t := SFT.Cart.Comm.factor (Sp.map a) (fieldMarks_comm Y τ i)
    (fieldMarks_comm Y ρ i) (divisionSpecialize_eq ρ a e)
  rw [base_cart_unique ((SFT.Cart.base (Sp.map τ)).factor (SFT.Cart.base (Sp.map ρ))
    (Sp.map a) (divisionSpecialize_eq ρ a e))] at t
  exact t

private def fieldSpecialize : Along (TwoMarks.cell (fieldMarks Y τ))
    (TwoMarks.cell (fieldMarks Y ρ)) (Sp.map a) :=
  TwoMarks.along _ (divisionSpecialize_fieldMarks ρ a e Y)

private lemma singleCart_comp_of_hom {S T U : Scheme.{0}}
    {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
    {X : SFT S} {Y : SFT T} {Z : SFT U}
    (p : SFT.Cart u X Y) (q : SFT.Cart v Y Z) (r : SFT.Cart w X Z)
    (e : u ≫ v = w) (h : p.hom ≫ q.hom = r.hom) :
    (Along.singleCart p).comp' (Along.singleCart q) w e = Along.singleCart r := by
  have eq : (p.comp q).cast e = r := SFT.Cart.ext h
  exact (Along.single_comp' (X := X) (Y := Y) (Z := Z)
    u p.hom p.over v q.hom q.over w e).trans (congrArg Along.singleCart eq)

private lemma cone_eq_of_legs {S T : Scheme.{0}} {u : S ⟶ T}
    {A A' : Cell (SFT S)} {B B' : Cell (SFT T)} {a : A ⟶ A'} {b : B ⟶ B'}
    {f p : Along A B u} {g q : Along A' B' u}
    {h : f.Comm g a b} {k : p.Comm q a b} (hf : f = p) (hg : g = q) :
    Along.cone a b f g h = Along.cone a b p q k := by
  subst p
  subst q
  rfl

private lemma fieldSpecialize_comp :
    (fieldSpecialize ρ a e Y).comp' (fieldAlong Y ρ) (Sp.map τ) (divisionSpecialize_eq ρ a e) =
      fieldAlong Y τ := by
  have eq := divisionSpecialize_eq ρ a e
  have comp := Along.cone_comp'
    (TwoMarks.comm_diff _ (divisionSpecialize_fieldMarks ρ a e Y))
    (TwoMarks.comm_diff _ (fieldMarks_comm Y ρ)) (Sp.map τ) eq
  exact comp.trans (cone_eq_of_legs (k := TwoMarks.comm_diff _ (fieldMarks_comm Y τ))
    (singleCart_comp_of_hom (SFT.Cart.base (Sp.map a)) (SFT.Cart.base (Sp.map ρ))
      (SFT.Cart.base (Sp.map τ)) eq eq)
    (singleCart_comp_of_hom (divisionSpecializeCart ρ a e G) ((overHall G).cart (Sp.map ρ))
      ((overHall G).cart (Sp.map τ)) eq
      (SFT.Cart.factor_hom ((overHall G).cart (Sp.map τ))
        ((overHall G).cart (Sp.map ρ)) (Sp.map a) eq)))

variable (N : ℕ) (hD : N • D = G.map ρ (Sp.pt_map _ ρ) Y)

include hD in
lemma divisionSpecializePoint_mul :
    N • divisionSpecializePoint ρ a e D = G.map τ (Sp.pt_map _ τ) Y := by
  rw [divisionSpecializePoint, ← map_nsmul, hD]
  apply AGp.pt.ext
  rw [AGp.val_map, AGp.val_map, AGp.val_map, Scheme.pt.map_map, e]

private lemma divisionSpecialize_comm :
    (divisionSpecialize ρ a e D).Comm (fieldSpecialize ρ a e Y)
      (divisionLocalMap τ Y N (divisionSpecializePoint ρ a e D)
        (divisionSpecializePoint_mul ρ a e D Y N hD))
      (divisionLocalMap ρ Y N D hD) := by
  unfold divisionSpecialize fieldSpecialize divisionLocalMap TwoMarks.along TwoMarks.mapSections
  exact Along.comm_coneMap _ _ _ _ (Along.comm_id _)
    (Along.comm_singleCart (divisionSpecializeCart_mul ρ a e G N))

/-- Specialize and multiply, or multiply on the specialized marked pair. -/
theorem divisionSpecialize_comp :
    (divisionSpecialize ρ a e D).comp' (divisionAlong ρ Y N D hD)
      (Sp.map τ) (divisionSpecialize_eq ρ a e) =
    divisionAlong τ Y N (divisionSpecializePoint ρ a e D)
      (divisionSpecializePoint_mul ρ a e D Y N hD) := by
  rw [divisionAlong, divisionAlong, ← Along.rcomp_comp',
    ← (divisionSpecialize_comm ρ a e D Y N hD).eq, Along.lcomp_comp', fieldSpecialize_comp]

theorem divisionSpecialize_base :
    (divisionSpecialize ρ a e D).base ≫ (divisionAlong ρ Y N D hD).base =
    (divisionAlong τ Y N (divisionSpecializePoint ρ a e D)
      (divisionSpecializePoint_mul ρ a e D Y N hD)).base := by
  rw [← Along.comp'_base _ _ _ (divisionSpecialize_eq ρ a e), divisionSpecialize_comp]

/-- The square of the two canonical geometric legs, in the orientation
used for finite transport along an upstairs path. -/
theorem divisionSpecialize_leg_square :
    (Along.vert (divisionLocalMap τ Y N (divisionSpecializePoint ρ a e D)
      (divisionSpecializePoint_mul ρ a e D Y N hD))).base ≫ (fieldAlong Y τ).base =
      (divisionSpecialize ρ a e D).base ≫ (divisionAlong ρ Y N D hD).base := by
  rw [divisionSpecialize_base, divisionAlong, Along.lcomp_base, Along.vert_base]

end Specialize

/-- Evaluate the comparison at a complex solution over the prescribed mark. -/
theorem divisionSpecialize_pullB {G : AGp (Sp H.E)}
    (ρ : H.A →+* B) (a : B →+* ℂ) {v : H.Mark} (e : a.comp ρ = H.eval v)
    (D : G.pt (Sp.pt (ρ.comp (algebraMap H.E H.A))))
    (Y : G.pt (Sp.pt (algebraMap H.E H.A))) (N : ℕ) (hD : N • D = G.map ρ (Sp.pt_map _ ρ) Y)
    (R : Type) [CommRing R] (i : ℤ) (b : (relative Y).HB (H.seat (H.loc v)) R i) :
    (divisionSpecialize ρ a e D).pullB R i (hol_pt_comp (RingHom.id_comp a))
      ((divisionAlong ρ Y N D hD).pullB R i (hol_pt_comp e) b) =
    (divisionAlong (H.eval v) Y N (divisionSpecializePoint ρ a e D)
      (divisionSpecializePoint_mul ρ a e D Y N hD)).pullB R i
        (hol_pt_comp (RingHom.id_comp (H.eval v))) b := by
  let b' : (relative Y).HB (Sp.pt (H.eval v)) R i := b
  refine (Along.pullB_comp' R i (hol_pt_comp (RingHom.id_comp a)) (hol_pt_comp e)
    (Sp.map (H.eval v)) (divisionSpecialize_eq ρ a e)
    (divisionSpecialize ρ a e D) (divisionAlong ρ Y N D hD) b').symm.trans ?_
  exact congrArg (fun f : Along (divisionCell (H.eval v) (divisionSpecializePoint ρ a e D))
      (relative Y) (Sp.map (H.eval v)) =>
    f.pullB R i (hol_pt_comp (RingHom.id_comp (H.eval v))) b')
    (divisionSpecialize_comp ρ a e D Y N hD)

end SectionConjecture.LogBound.AbelianPanel
