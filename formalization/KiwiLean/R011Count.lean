import KiwiLean.R011Forms
import KiwiLean.R011Peak

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α] {s : Finset α} {D : Finset (Finset α)}

private theorem Blocks.card_sum (h : Blocks s D) : s.card = ∑ d ∈ D, d.card := by
  rw [← h.cover]
  exact card_biUnion (fun d hd e he ne => h.dis d hd e he ne)

private theorem Blocks.block_count (h : Blocks s D) : D.card ≤ s.card := by
  rw [h.card_sum]
  simpa using sum_le_sum (s := D) (f := fun _ => 1) (g := fun d => d.card)
    (fun d hd => card_pos.mpr (h.small d hd).1)

/-- The chosen point of each block can be recovered from the transversal. -/
private theorem Blocks.choice_count (h : Blocks s D) :
    (Trans D).card = ∏ d ∈ D, d.card := by
  let T := Fintype.piFinset (fun d : D => (d.val : Finset α))
  have recover (g : D → α) (hg : g ∈ T) (d : D) : univ.image g ∩ d.val = {g d} := by
    have mem := Fintype.mem_piFinset.mp hg
    ext x
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hx,xd⟩
      obtain ⟨e,_,rfl⟩ := mem_image.mp hx
      have eq : e.val = d.val := by
        by_contra ne
        exact disjoint_left.mp (h.dis e.val e.property d.val d.property ne) (mem e) xd
      rw [Subtype.ext eq]
    · rintro rfl
      exact ⟨mem_image_of_mem _ (mem_univ _),mem d⟩
  have count : T.card = ∏ d ∈ D, d.card := by
    unfold T
    rw [Fintype.card_piFinset]
    exact prod_attach D Finset.card
  rw [← count,eq_comm]
  apply card_bij (fun g _ => univ.image g)
  · intro g hg
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
    · intro x hx
      obtain ⟨d,_,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨d.val,d.property,Fintype.mem_piFinset.mp hg d⟩
    · intro d hd
      rw [recover g hg ⟨d,hd⟩,card_singleton]
  · intro g hg f hf eq
    funext d
    have e := recover g hg d
    rw [eq,recover f hf] at e
    exact (singleton_inj.mp e).symm
  · intro a ha
    obtain ⟨hs,hm⟩ := mem_filter.mp ha
    choose g hg using fun d : D => card_eq_one.mp (hm d.val d.property)
    have mem (d : D) : g d ∈ a ∩ d.val := by rw [hg d]; exact mem_singleton_self _
    refine ⟨g,Fintype.mem_piFinset.mpr (fun d => (mem_inter.mp (mem d)).2),?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨d,_,rfl⟩ := mem_image.mp hx
      exact (mem_inter.mp (mem d)).1
    · intro hx
      obtain ⟨d,hd,xd⟩ := mem_biUnion.mp (mem_powerset.mp hs hx)
      have xm : x ∈ a ∩ d := mem_inter.mpr ⟨hx,xd⟩
      rw [hg ⟨d,hd⟩,mem_singleton] at xm
      exact mem_image.mpr ⟨⟨d,hd⟩,mem_univ _,xm.symm⟩

/-- Each block has size one or two, so twice its number of choices equals
the size of its power set. -/
theorem Blocks.trans_card (h : Blocks s D) : (Trans D).card * 2^D.card = 2^s.card := by
  rw [h.choice_count,← prod_const,← prod_mul_distrib,h.card_sum,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro d hd
  obtain ⟨ne,le⟩ := h.small d hd
  have pos := card_pos.mpr ne
  interval_cases d.card <;> decide

/-- The nonempty disjoint blocks are uniquely determined by their union. -/
theorem Blocks.level_card (h : Blocks s D) (t : ℕ) : (Level D t).card = D.card.choose t := by
  have sub (C E : Finset (Finset α)) (hc : C ⊆ D) (he : E ⊆ D)
      (eq : C.biUnion id = E.biUnion id) : C ⊆ E := by
    intro d hd
    obtain ⟨x,hx⟩ := (h.small d (hc hd)).1
    have mem : x ∈ C.biUnion id := mem_biUnion.mpr ⟨d,hd,hx⟩
    rw [eq] at mem
    obtain ⟨e,ee,xe⟩ := mem_biUnion.mp mem
    by_cases ne : d = e
    · exact ne.symm ▸ ee
    exact (disjoint_left.mp (h.dis d (hc hd) e (he ee) ne) hx xe).elim
  rw [Level,← card_powersetCard]
  apply card_image_iff.mpr
  intro C hc E he eq
  have cd := (mem_powersetCard.mp hc).1
  have ed := (mem_powersetCard.mp he).1
  exact Subset.antisymm (sub C E cd ed eq) (sub E C ed cd eq.symm)

theorem Blocks.cross (h : Blocks s D) (t : ℕ) : Cross (Trans D) (Level D t) t := by
  intro a ha b hb
  obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
  obtain ⟨cd,ct⟩ := mem_powersetCard.mp hc
  rw [inter_biUnion,card_biUnion]
  · simp only [id_eq]
    rw [sum_congr rfl (g := fun _ => 1) (fun d hd => (mem_filter.mp ha).2 d (cd hd))]
    simp [ct]
  · intro d hd e he ne
    exact Disjoint.mono inter_subset_right inter_subset_right (h.dis d (cd hd) e (cd he) ne)

variable {A B : Finset (Finset α)} {X Y : Finset α} {t : ℕ}

private theorem extend_ground (ha : OnGround s A) (X : Finset α) :
    OnGround (s ∪ X) (Extend A X) := by
  intro a hm
  obtain ⟨⟨b,x⟩,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨hb,hx⟩ := mem_product.mp hp
  exact union_subset_union (ha b hb) (mem_powerset.mp hx)

private theorem extend_count (ha : OnGround s A) (dis : Disjoint s X) :
    (Extend A X).card = A.card * 2^X.card := by
  have split (p : Finset α × Finset α) (hp : p ∈ A ×ˢ X.powerset) :
      (p.1 ∪ p.2) ∩ s = p.1 ∧ (p.1 ∪ p.2) ∩ X = p.2 := by
    obtain ⟨a,b⟩ := mem_product.mp hp
    have ax := ha _ a
    have bx := mem_powerset.mp b
    rw [union_inter_distrib_right,union_inter_distrib_right,inter_eq_left.mpr ax,
      inter_eq_left.mpr bx,disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left bx dis.symm),
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left ax dis)]
    simp
  have inj : Set.InjOn (fun p : Finset α × Finset α => p.1 ∪ p.2) ↑(A ×ˢ X.powerset) := by
    intro p hp q hq eq
    dsimp only at eq
    apply Prod.ext
    · rw [← (split p hp).1,← (split q hq).1,eq]
    · rw [← (split p hp).2,← (split q hq).2,eq]
  rw [Extend,card_image_iff.mpr inj,card_product,card_powerset]

private theorem extend_cross (ha : OnGround s A) (hb : OnGround s B) (h : Cross A B t)
    (dx : Disjoint s X) (dy : Disjoint (s ∪ X) Y) : Cross (Extend A X) (Extend B Y) t := by
  intro a' ha' b' hb'
  obtain ⟨⟨a,x⟩,hp,rfl⟩ := mem_image.mp ha'
  obtain ⟨⟨b,y⟩,hq,rfl⟩ := mem_image.mp hb'
  obtain ⟨aa,xx⟩ := mem_product.mp hp
  obtain ⟨bb,yy⟩ := mem_product.mp hq
  have d₁ := Disjoint.mono (union_subset_union (ha a aa) (mem_powerset.mp xx))
    (mem_powerset.mp yy) dy
  have d₂ := Disjoint.mono (mem_powerset.mp xx) (hb b bb) dx.symm
  change ((a ∪ x) ∩ (b ∪ y)).card = t
  rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp d₁,union_empty,
    union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp d₂,union_empty,h a aa b bb]

/-- Every block construction realizes the optimum, including arbitrary
independent coordinates on the two sides. -/
theorem form_opt (form : Form s A B t) (ht : 0 < t) :
    OnGround s A ∧ OnGround s B ∧ Cross A B t ∧ (A.card : ℚ) * B.card = opt s.card t := by
  obtain ⟨U,X,Y,C,E,rfl,dx,dy,⟨D,h,dc,rfl,rfl⟩,rfl,rfl⟩ := form
  have da : OnGround U (Trans D) := by
    intro a ha
    rw [← h.cover]
    exact mem_powerset.mp (mem_filter.mp ha).1
  have db : OnGround U (Level D t) := by
    intro b hb
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hb
    rw [← h.cover]
    exact biUnion_subset_biUnion_of_subset_left _ (mem_powersetCard.mp hl).1
  refine ⟨fun a ha => (extend_ground da X a ha).trans subset_union_left,
    fun b hb => (extend_ground db Y b hb).trans (union_subset_union subset_union_left Subset.rfl),
    extend_cross da db (h.cross t) dx dy,?_⟩
  have du := h.block_count
  have dc' : (D.card.choose t : ℚ) = 2^D.card * c t := by
    rw [(choose_eq_opt_iff (by omega : t ≤ D.card)).mpr (by omega),opt_high (by omega)]
  have tc : ((Trans D).card : ℚ) * 2^D.card = 2^U.card := by exact_mod_cast h.trans_card
  have dy' := disjoint_of_subset_left subset_union_left dy
  rw [extend_count da dx,extend_count db dy',h.level_card,
    card_union_of_disjoint dy,card_union_of_disjoint dx,opt_high (by omega)]
  push_cast
  rw [dc',pow_add,pow_add,← tc]
  ring

#print axioms Blocks.trans_card
#print axioms Blocks.level_card
#print axioms Blocks.cross
#print axioms form_opt

end KiwiLean.R011
