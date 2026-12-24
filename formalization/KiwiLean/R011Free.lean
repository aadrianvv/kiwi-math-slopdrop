import KiwiLean.R011Forms
import KiwiLean.R011Peak

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α] {s : Finset α} {A B : Finset (Finset α)}
  {t : ℕ} {x : α}

/-- At intersection zero the two supports are disjoint, and the product is
maximal exactly when both families comprise all subsets of their supports. -/
theorem zero_equality (ha : OnGround s A) (hb : OnGround s B) (h : Cross A B 0) :
    (A.card : ℚ)*B.card ≤ opt s.card 0 ∧
      ((A.card : ℚ)*B.card = opt s.card 0 ↔
        ∃ X ⊆ s, A = X.powerset ∧ B = (s \ X).powerset) := by
  have full (X : Finset α) (xs : X ⊆ s) :
      opt s.card 0 = (X.powerset.card : ℚ) * (s \ X).powerset.card := by
    rw [opt_high (by omega),card_powerset,card_powerset,card_sdiff_of_subset xs]
    have := card_le_card xs
    push_cast
    rw [← pow_add,show X.card + (s.card - X.card) = s.card by omega]
    simp [c]
  let X := A.biUnion id
  have xs : X ⊆ s := by
    intro i hi
    obtain ⟨a,ha',hi⟩ := mem_biUnion.mp hi
    exact ha a ha' hi
  have sub : A ×ˢ B ⊆ X.powerset ×ˢ (s \ X).powerset := by
    rintro ⟨a,b⟩ hp
    obtain ⟨aA,bB⟩ := mem_product.mp hp
    refine mem_product.mpr ⟨mem_powerset.mpr (fun i hi =>
      mem_biUnion.mpr ⟨a,aA,hi⟩),mem_powerset.mpr ?_⟩
    intro i hi
    refine mem_sdiff.mpr ⟨hb b bB hi,fun ix => ?_⟩
    obtain ⟨a',aA',ia⟩ := mem_biUnion.mp ix
    exact (card_pos.mpr (show (a' ∩ b).Nonempty from
      ⟨i,mem_inter.mpr ⟨ia,hi⟩⟩)).ne' (h a' aA' b bB)
  refine ⟨?_,?_,?_⟩
  · rw [full X xs,← Nat.cast_mul,← Nat.cast_mul,← card_product,← card_product]
    exact_mod_cast card_le_card sub
  · intro eq
    rw [full X xs,← Nat.cast_mul,← Nat.cast_mul,← card_product,← card_product] at eq
    have e := eq_of_subset_of_card_le sub (Nat.cast_injective (R := ℚ) eq).ge
    have ax (a) (ha : a ∈ X.powerset) : a ∈ A :=
      (mem_product.mp (e.symm ▸ (mem_product.mpr ⟨ha,mem_powerset.mpr (empty_subset _)⟩ :
        (a,∅) ∈ X.powerset ×ˢ (s \ X).powerset))).1
    have by' (b) (hb : b ∈ (s \ X).powerset) : b ∈ B :=
      (mem_product.mp (e.symm ▸ (mem_product.mpr ⟨mem_powerset.mpr (empty_subset _),hb⟩ :
        (∅,b) ∈ X.powerset ×ˢ (s \ X).powerset))).2
    have a0 := ax ∅ (mem_powerset.mpr (empty_subset _))
    have b0 := by' ∅ (mem_powerset.mpr (empty_subset _))
    exact ⟨X,xs,Subset.antisymm (fun a ha =>
      (mem_product.mp (sub (mem_product.mpr ⟨ha,b0⟩ : (a,∅) ∈ A ×ˢ B))).1) (fun _ => ax _),
      Subset.antisymm (fun b hb =>
      (mem_product.mp (sub (mem_product.mpr ⟨a0,hb⟩ : (∅,b) ∈ A ×ˢ B))).2) (fun _ => by' _)⟩
  · rintro ⟨Y,ys,rfl,rfl⟩
    exact (full Y ys).symm

private theorem extended {X a : Finset α} :
    a ∈ Extend A X ↔ ∃ b ∈ A, ∃ c ⊆ X, b ∪ c = a := by
  simp [Extend,and_assoc,exists_and_left]

private theorem extend_twice (C : Finset (Finset α)) (X Y : Finset α) :
    Extend (Extend C X) Y = Extend C (X ∪ Y) := by
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,d,dy,rfl⟩ := extended.mp ha
    obtain ⟨b',hb',c,cx,rfl⟩ := extended.mp hb
    exact extended.mpr ⟨b',hb',c ∪ d,union_subset_union cx dy,(union_assoc ..).symm⟩
  · intro ha
    obtain ⟨b,hb,c,cs,rfl⟩ := extended.mp ha
    refine extended.mpr ⟨b ∪ (c ∩ X),extended.mpr ⟨b,hb,_,inter_subset_right,rfl⟩,
      c ∩ Y,inter_subset_right,?_⟩
    rw [union_assoc,← inter_union_distrib_left,inter_eq_left.mpr cs]

private theorem lift_first (hx : x ∈ s) (h : Form (s.erase x) A B t) :
    Form s (Extend A {x}) B t := by
  obtain ⟨U,X,Y,C,D,eq,ux,uy,core,rfl,rfl⟩ := h
  have miss : x ∉ U ∪ X ∪ Y := eq.symm ▸ notMem_erase x s
  simp only [mem_union,not_or] at miss
  refine ⟨U,X ∪ {x},Y,C,D,?_,?_,?_,core,extend_twice ..,rfl⟩
  · rw [← union_assoc,union_right_comm,eq,union_singleton,insert_erase hx]
  · exact disjoint_union_right.mpr ⟨ux,disjoint_singleton_right.mpr miss.1.1⟩
  · rw [← union_assoc]
    exact disjoint_union_left.mpr ⟨uy,disjoint_singleton_left.mpr miss.2⟩

private theorem lift_second (hx : x ∈ s) (h : Form (s.erase x) A B t) :
    Form s A (Extend B {x}) t := by
  obtain ⟨U,X,Y,C,D,eq,ux,uy,core,rfl,rfl⟩ := h
  have miss : x ∉ U ∪ X ∪ Y := eq.symm ▸ notMem_erase x s
  refine ⟨U,X,Y ∪ {x},C,D,?_,ux,?_,core,rfl,extend_twice ..⟩
  · rw [← union_assoc,eq,union_singleton,insert_erase hx]
  · exact disjoint_union_right.mpr ⟨uy,disjoint_singleton_right.mpr
      (fun h => miss (mem_union_left _ h))⟩

/-- If one family never uses `x`, then maximality makes the other family
free to toggle it. Deleting `x` therefore preserves equality. -/
theorem add_free (hx : x ∈ s) (ha : OnGround s A) (hb : OnGround s B)
    (h : Cross A B t) (ht : 0 < t) (hn : 2*t ≤ s.card+1)
    (eq : (A.card : ℚ)*B.card = opt s.card t) (inactive : ∀ a ∈ A, x ∉ a)
    (ih : ∀ {u : Finset α} {C D : Finset (Finset α)}, u.card+1 = s.card →
      OnGround u C → OnGround u D → Cross C D t →
        ((C.card : ℚ)*D.card ≤ opt u.card t ∧
          ((C.card : ℚ)*D.card = opt u.card t → 2*t ≤ u.card+1 →
            Form u C D t ∨ Form u D C t))) :
    Form s A B t ∨ Form s B A t := by
  let u := s.erase x
  let D := B.image (fun b => b.erase x)
  have size : u.card+1 = s.card := card_erase_add_one hx
  have au : OnGround u A := by
    intro a ha' y hy
    exact mem_erase.mpr ⟨fun e => inactive a ha' (e ▸ hy),ha a ha' hy⟩
  have du : OnGround u D := by
    intro d hd
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hd
    exact erase_subset_erase x (hb b hb')
  have cross : Cross A D t := by
    intro a ha' d hd
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hd
    have e : a ∩ b.erase x = a ∩ b := by
      ext i
      simp only [mem_inter,mem_erase]
      exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p =>
        ⟨p.1,fun e => inactive a ha' (e ▸ p.1),p.2⟩⟩
    rw [e,h a ha' b hb']
  obtain ⟨le,form⟩ := ih size au du cross
  have sub : B ⊆ Extend D {x} := by
    intro b hb'
    have hm : b.erase x ∈ D := mem_image_of_mem _ hb'
    by_cases bx : x ∈ b
    · exact extended.mpr ⟨_,hm,{x},Subset.rfl,by rw [union_singleton,insert_erase bx]⟩
    · exact extended.mpr ⟨_,hm,∅,empty_subset _,by rw [erase_eq_of_notMem bx,union_empty]⟩
  have bound : ((Extend D {x}).card : ℚ) ≤ D.card * (2 : ℚ) := by
    have hcard : (Extend D {x}).card ≤ D.card * 2 := by
      unfold Extend
      apply card_image_le.trans
      simp
    exact_mod_cast hcard
  have prod : opt s.card t ≤ 2*((A.card : ℚ)*D.card) := by
    rw [← eq,mul_comm 2, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (by exact_mod_cast card_le_card sub) bound
  have dbl := opt_double u.card t
  rw [size] at dbl
  have eql : (A.card : ℚ)*D.card = opt u.card t := le.antisymm (by linarith)
  have high : 2*t ≤ u.card+1 := by
    by_contra hn'
    have bad := opt_double_strict (n := u.card) (t := t) (by omega) (by omega)
    rw [size] at bad
    linarith
  have pa : 0 < (A.card : ℚ) := by
    have p : 0 < (A.card : ℚ)*B.card := eq.symm ▸ opt_pos (by omega)
    exact pos_of_mul_pos_left p (by positivity)
  have be : B = Extend D {x} := by
    apply eq_of_subset_of_card_le sub
    have hb' : (D.card : ℚ)*2 ≤ B.card := by
      apply le_of_mul_le_mul_left _ pa
      linarith
    exact_mod_cast bound.trans hb'
  rw [be]
  exact (form eql high).imp (lift_second hx) (lift_first hx)

end KiwiLean.R011
