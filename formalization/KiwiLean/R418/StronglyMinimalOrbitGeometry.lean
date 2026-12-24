import KiwiLean.R418.FiniteInvariantFormulas
import Mathlib.Order.Filter.Cofinite

/-! True algebraic closure over finite named sets in a permutation action. In an
orbit-strongly-minimal action each finite point stabilizer has a cofinite orbit.
No model decomposition or matroid is assumed in the exchange argument. -/
namespace KiwiLean.R418.StronglyMinimalAction
open Finset Filter
variable {α : Type*} (G : Subgroup (Equiv.Perm α))

def Fixes (D : Finset α) (g:G) := ∀x∈D,g.val x=x

def over (D : Finset α) (x:α) : Set α := {y|∃g:G,Fixes G D g ∧ g.val x=y}

def Alg (D : Finset α) (x:α) : Prop := (over G D x).Finite

/-- The orbit formulation of strong minimality: outside a finite exception, all
singletons have one type over the named finite set. -/
def OneGenericOrbit : Prop := ∀D : Finset α,∃ E : Finset α,∀ x∉E,∀y∉E,y∈over G D x

theorem fixes_one (D : Finset α) : Fixes G D 1 := fun _ _=>rfl
theorem fixes_inv {D : Finset α} {g:G} (fg:Fixes G D g) : Fixes G D g⁻¹ := fun x hx=>g.val.symm_apply_eq.mpr (fg x hx).symm
theorem fixes_mul {D : Finset α} {g h:G} (fg:Fixes G D g) (fh:Fixes G D h) : Fixes G D (g*h) :=
  fun x hx=>(congrArg g.val (fh x hx)).trans (fg x hx)
theorem fixes_of_subset {D E : Finset α} {g : G} (h:Fixes G E g) (le:D⊆E) : Fixes G D g := fun x hx=>h x (le hx)

theorem over_refl (D : Finset α) (x:α) : x∈over G D x := ⟨1,fixes_one G D,rfl⟩
theorem over_symm {D : Finset α} {x y:α} : y∈over G D x→x∈over G D y := by
  rintro ⟨g,fg,ex⟩; exact ⟨g⁻¹,fixes_inv G fg,g.val.symm_apply_eq.mpr ex.symm⟩
theorem over_trans {D : Finset α} {x y z:α} : y∈over G D x→z∈over G D y→z∈over G D x := by
  rintro ⟨g,fg,ex⟩ ⟨h,fh,ey⟩; exact ⟨h*g,fixes_mul G fh fg,(congrArg h.val ex).trans ey⟩
theorem over_eq {D : Finset α} {x y:α} (h:y∈over G D x) : over G D x=over G D y :=
  Set.ext (fun _=>⟨over_trans G (over_symm G h),over_trans G h⟩)

theorem alg_base {D : Finset α} {x:α} (hx:x∈D) : Alg G D x := by
  apply (Set.finite_singleton x).subset
  rintro _ ⟨g,fg,rfl⟩; exact fg x hx

theorem alg_mono {D E : Finset α} (de:D⊆E) {x:α} (alg:Alg G D x) : Alg G E x :=
  alg.subset (fun _ ⟨g,fg,e⟩=>⟨g,fixes_of_subset G fg de,e⟩)

theorem finite_algebraic_closure [Infinite α] (sm:OneGenericOrbit G) (D : Finset α) : {x|Alg G D x}.Finite := by
  obtain ⟨E,he⟩ := sm D
  apply E.finite_toSet.subset
  intro x hx
  by_contra xfree
  exact ((E.finite_toSet.infinite_compl).mono (by intro y hy; exact he x xfree y hy)) hx

theorem nongeneric_complement_finite [Infinite α] (sm:OneGenericOrbit G) {D : Finset α} {x:α} (hx:¬Alg G D x) :
    (over G D x)ᶜ.Finite := by
  obtain ⟨E,he⟩ := sm D
  obtain ⟨t,xt,off⟩ := ((show (over G D x).Infinite from hx).sdiff E.finite_toSet).nonempty
  apply E.finite_toSet.subset
  intro y hy; by_contra free
  exact hy (over_trans G xt (he t off y free))

theorem generic_pair_match [Infinite α] (sm:OneGenericOrbit G) {D : Finset α} {x y : α}
    (hx : ¬Alg G D x) (hy : ¬Alg G D y) : y∈over G D x := by
  obtain ⟨t,ty,tx⟩ := ((show (over G D y).Infinite from hy).sdiff (nongeneric_complement_finite G sm hx)).nonempty
  exact over_trans G (Classical.not_not.mp tx) (over_symm G ty)

/-- Adding an already algebraic parameter cannot create a new real algebraic point:
a finite index over-orbit is a finite union of finite translates of the lower one. -/
theorem alg_trans [DecidableEq α] {D : Finset α} {a b:α} (aa:Alg G D a) (ab:Alg G (insert a D) b) : Alg G D b := by
  classical
  let E := over G D a
  choose f fix reach using (fun y:E=>y.property)
  let W (y:E) := (f y).val '' (over G (insert a D) b)
  let : Finite E := aa.to_subtype
  have fin : (⋃ y:E,W y).Finite := Set.finite_iUnion (fun y=>ab.image (f y).val)
  apply fin.subset
  rintro z ⟨g,fg,rfl⟩
  let y:E := ⟨g.val a,⟨g,fg,rfl⟩⟩
  apply Set.mem_iUnion.mpr; refine ⟨y, (f y).val.symm (g.val b),?_,(f y).val.apply_symm_apply _⟩
  let h:G := (f y)⁻¹*g
  refine ⟨h,?_,rfl⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact (f y).val.symm_apply_eq.mpr (reach y).symm
  · exact fixes_mul G (fixes_inv G (fix y)) fg x hx

/-- The real joint orbit of (a,b) over D, not a separately postulated definable
correspondence. Its home fibre is exactly the stabilizer orbit after naming a. -/
def pairOrbit (D : Finset α) (a b x y:α) := ∃g:G,Fixes G D g ∧ g.val a=x ∧ g.val b=y

theorem pair_row [DecidableEq α] (D : Finset α) (a b x:α) (g:G) (fg:Fixes G D g) (e:g.val a=x) :
    {y|pairOrbit G D a b x y}=g.val '' over G (insert a D) b := by
  ext y
  constructor
  · rintro ⟨h,fh,ha,hb⟩
    refine ⟨g.val.symm y,⟨g⁻¹*h,?_,?_⟩,g.val.apply_symm_apply _⟩
    · intro t ht; rcases mem_insert.mp ht with rfl|ht
      · exact g.val.symm_apply_eq.mpr (ha.trans e.symm)
      · exact fixes_mul G (fixes_inv G fg) fh _ ht
    · exact congrArg g.val.symm hb
  · rintro ⟨t,⟨h,fh,hb⟩,rfl⟩
    refine ⟨g*h,fixes_mul G fg (fixes_of_subset G fh (subset_insert _ _)),?_,congrArg g.val hb⟩
    exact (congrArg g.val (fh _ (mem_insert_self _ _))).trans e

theorem alg_exchange [Infinite α] [DecidableEq α] (sm:OneGenericOrbit G) (D:Finset α) (a b:α)
    (bFree:¬Alg G D b) (bSmall:Alg G (insert a D) b) : Alg G (insert b D) a := by
  classical
  by_contra aFree
  let R (x y:α) := pairOrbit G D a b x y
  let A := over G (insert a D) b
  let k := Set.ncard A+1
  obtain ⟨Y,within,sz⟩ := (show (over G D b).Infinite from bFree).exists_subset_card_eq k
  have col (y:Y) : {x | ¬R x y.val}.Finite := by
    obtain ⟨g,fg,e⟩ := within y.property
    have E:=pair_row G D b a y.val g fg e
    have same : {x|R x y.val}=g.val '' over G (insert b D) a := by
      rw [←E]; ext x; exact ⟨fun ⟨h,fh,ha,hb⟩=>⟨h,fh,hb,ha⟩,fun ⟨h,fh,hb,ha⟩=>⟨h,fh,ha,hb⟩⟩
    apply ((nongeneric_complement_finite G sm aFree).image g.val).subset
    intro x hx
    refine ⟨g.val.symm x,?_,g.val.apply_symm_apply _⟩
    intro u
    have mem : x∈g.val '' over G (insert b D) a := ⟨g.val.symm x,u,g.val.apply_symm_apply x⟩
    exact hx (show x∈{x|R x y.val} from same.symm ▸ mem)
  let ban := univ.biUnion (fun y:Y=>(col y).toFinset)
  obtain ⟨x,ok⟩ := ban.finite_toSet.infinite_compl.nonempty
  have all (y:Y) : R x y.val := by
    by_contra no; exact ok (mem_biUnion.mpr ⟨y,mem_univ _,(col y).mem_toFinset.mpr no⟩)
  have yn : Y.Nonempty := card_pos.mp (by rw [sz]; exact Nat.succ_pos _)
  obtain ⟨y,hy⟩ := yn
  obtain ⟨g,fg,ha,_⟩ := all ⟨y,hy⟩
  have e := pair_row G D a b x g fg ha
  have sub : (Y:Set α)⊆g.val '' A := by intro v hv; rw [←e]; exact all ⟨v,hv⟩
  have cmp := Set.ncard_le_ncard sub (bSmall.image g.val)
  rw [Set.ncard_coe_finset,Set.ncard_image_of_injective _ g.val.injective,sz] at cmp
  dsimp only [k] at cmp; omega

#print axioms finite_algebraic_closure
#print axioms alg_trans
#print axioms alg_exchange
end KiwiLean.R418.StronglyMinimalAction
