import KiwiLean.R011Forms
import KiwiLean.R011Peak

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α]

private theorem iter_double (m w t : ℕ) : 2^w * opt m t ≤ opt (m+w) t := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (opt_double _ _)

private theorem side_bound (k : ℕ) :
    2*(k : ℚ) ≤ 2^k ∧ (2*(k : ℚ) = 2^k → k ≤ 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases h : k ≤ 1
    · interval_cases k <;> norm_num
    rw [pow_succ,Nat.cast_succ]
    have hk : 1 < (k : ℚ) := by exact_mod_cast (show 1 < k by omega)
    have hl : 2*((k : ℚ)+1) < 2^k*2 := by linarith [ih.1]
    exact ⟨hl.le,fun h => (hl.ne h).elim⟩

private theorem wide_arith {v m p n t : ℕ} (hm : m+(p+n) = v)
    (ht : 0 < t) (hn : 2*t ≤ v+1)
    (hle : 2*opt v t ≤ (2*(p : ℚ))*(2*(n : ℚ))*opt m (t-1)) :
    p ≤ 2 ∧ n ≤ 2 ∧ t = 1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [Nat.succ_sub_one] at hle
  have pos := opt_pos (show t+1 ≤ v by omega)
  have pd : 0 < opt m t := pos_of_mul_pos_right
    ((show 0 < 2*opt v (t+1) by positivity).trans_le hle) (by positivity)
  have mid := iter_double m (p+n) t
  rw [hm,pow_add] at mid
  have bound : 2*opt v (t+1) ≤ opt v t :=
    hle.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul (side_bound p).1 (side_bound n).1 (by positivity) (by positivity)) pd.le).trans mid)
  rw [opt_high hn,opt_high (show 2*t ≤ v+1 by omega),mul_left_comm] at bound
  have ratio := le_of_mul_le_mul_left bound (show 0 < (2:ℚ)^v by positivity)
  rw [c_succ,mul_left_comm] at ratio
  have hp := c_pos t
  have z : t = 0 := by
    have le : 2*((2*(t:ℚ)+1)/(2*(t:ℚ)+2)) ≤ 1 :=
      le_of_mul_le_mul_left (by simpa using ratio) hp
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at le
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast (show (t:ℚ) ≤ 0 by linarith))
  subst t
  have eq : opt v 0 = 2*opt v 1 := by
    rw [opt_high (by omega),opt_high hn]
    norm_num [c]
    ring
  have le : (2:ℚ)^p * 2^n ≤ (2*(p:ℚ))*(2*(n:ℚ)) :=
    le_of_mul_le_mul_right (mid.trans (eq.le.trans hle)) pd
  refine ⟨(side_bound p).2 (le_antisymm (side_bound p).1 ?_),
    (side_bound n).2 (le_antisymm (side_bound n).1 ?_),rfl⟩
  · exact le_of_mul_le_mul_right
      (le.trans (mul_le_mul_of_nonneg_left (side_bound n).1 (by positivity))) (by positivity)
  · exact le_of_mul_le_mul_left
      (le.trans (mul_le_mul_of_nonneg_right (side_bound p).1 (by positivity))) (by positivity)

variable {s W I K : Finset α} {A B : Finset (Finset α)}
    {P N : α → Finset α} {t : ℕ}

private theorem side_trace (box : Box s A I K P N) {i : α} (hi : i ∈ I)
    {a : Finset α} (ha : a ∈ A) :
    a ∩ (P i ∪ N i) = P i ∨ a ∩ (P i ∪ N i) = N i := by
  obtain ⟨U,hu,rfl⟩ := (box.members a).mp ha
  have on (x) (hx : x ∈ P i ∪ N i) :
      x ∈ K ∪ U.biUnion P ∪ (I \ U).biUnion N ↔
      (i ∈ U ∧ x ∈ P i) ∨ (i ∉ U ∧ x ∈ N i) := by
    have nk : x ∉ K := fun h => disjoint_left.mp box.fixed h (mem_biUnion.mpr ⟨i,hi,hx⟩)
    have unique (j) (hj : j ∈ I) (hxj : x ∈ P j ∪ N j) : i = j :=
      by_contra fun ne => disjoint_left.mp (box.dis i hi j hj ne) hx hxj
    simp only [mem_union,nk,false_or,mem_biUnion,mem_sdiff]
    constructor
    · rintro (⟨j,hj,hxj⟩|⟨j,⟨hj,nj⟩,hxj⟩)
      · obtain rfl := unique j (hu hj) (mem_union_left _ hxj)
        exact Or.inl ⟨hj,hxj⟩
      · obtain rfl := unique j hj (mem_union_right _ hxj)
        exact Or.inr ⟨nj,hxj⟩
    · rintro (⟨h,hx⟩|⟨h,hx⟩)
      · exact Or.inl ⟨i,h,hx⟩
      exact Or.inr ⟨i,⟨hi,h⟩,hx⟩
  by_cases h : i ∈ U
  · left
    ext x
    exact ⟨fun hx => by
      obtain ⟨hx,hw⟩ := mem_inter.mp hx
      simpa [h] using (on x hw).mp hx,fun hx =>
        mem_inter.mpr ⟨(on x (mem_union_left _ hx)).mpr (Or.inl ⟨h,hx⟩),mem_union_left _ hx⟩⟩
  · right
    ext x
    exact ⟨fun hx => by
      obtain ⟨hx,hw⟩ := mem_inter.mp hx
      simpa [h] using (on x hw).mp hx,fun hx =>
        mem_inter.mpr ⟨(on x (mem_union_right _ hx)).mpr (Or.inr ⟨h,hx⟩),mem_union_right _ hx⟩⟩

private theorem trace_count (A : Finset (Finset α)) (W : Finset α) {T : Finset (Finset α)}
    (tr : ∀ a ∈ A, a ∩ W ∈ T) :
    A.card ≤ T.card * (A.image (· \ W)).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun a => (a ∩ W,a \ W))
  · exact fun a ha => mem_product.mpr ⟨tr a ha,mem_image_of_mem _ ha⟩
  intro a ha b hb hz
  have he := congrArg (fun r : Finset α × Finset α => r.2 ∪ r.1) hz
  simpa only [sdiff_union_inter] using he

private theorem ground_project (ha : OnGround s A) (W : Finset α) :
    OnGround (s \ W) (A.image (· \ W)) := by
  intro a ha'
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha'
  exact sdiff_subset_sdiff (ha r hr) Subset.rfl

private theorem level_one (D : Finset (Finset α)) : Level D 1 = D := by
  ext d
  constructor
  · intro hd
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hd
    obtain ⟨su,cu⟩ := mem_powersetCard.mp hU
    obtain ⟨x,rfl⟩ := card_eq_one.mp cu
    simpa using su (mem_singleton_self x)
  · intro hd
    exact mem_image.mpr ⟨{d},mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hd,by simp⟩,by simp⟩

omit [DecidableEq α] in
private theorem eq_of_optimal {D F : Finset (Finset α)} (ad : A ⊆ D) (bf : B ⊆ F)
    (ht : t ≤ s.card) (eq : (A.card : ℚ)*B.card = opt s.card t)
    (le : (D.card : ℚ)*F.card ≤ opt s.card t) : A = D ∧ B = F := by
  have pos := opt_pos ht
  rw [← eq] at pos le
  have ap : 0 < (A.card : ℚ) := pos_of_mul_pos_left pos (by positivity)
  have bp : 0 < (B.card : ℚ) := pos_of_mul_pos_right pos (by positivity)
  have ad' : (A.card : ℚ) ≤ D.card := by exact_mod_cast card_le_card ad
  have bf' : (B.card : ℚ) ≤ F.card := by exact_mod_cast card_le_card bf
  have da := le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left bf' (show (0:ℚ) ≤ D.card by positivity)).trans le) bp
  have fb := le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right ad' (show (0:ℚ) ≤ F.card by positivity)).trans le) ap
  exact ⟨eq_of_subset_of_card_le ad (by exact_mod_cast da),
    eq_of_subset_of_card_le bf (by exact_mod_cast fb)⟩

/-- Deleting a box coordinate met once on both sides leaves intersection size
`t-1`. Equality in the projection bound forces `t=1` and both sides of the
coordinate have size at most two. Activity then rules out any further points. -/
theorem wide_box (box : Box s A I K P N) (ha : OnGround s A) (hb : OnGround s B)
    (h : Cross A B t) (aa : Active s A) (ab : Active s B)
    (ht : 0 < t) (hn : 2*t ≤ s.card+1) (eq : (A.card : ℚ)*B.card = opt s.card t)
    (upper : ∀ {u : Finset α} {C D : Finset (Finset α)} {r},
      OnGround u C → OnGround u D → Cross C D r → (C.card : ℚ)*D.card ≤ opt u.card r)
    (i : α) (hi : i ∈ I) (_wide : 2 ≤ (P i).card ∨ 2 ≤ (N i).card)
    (one : ∀ b ∈ B, (b ∩ P i).card = 1 ∧ (b ∩ N i).card = 1) : Core s B A t := by
  obtain ⟨pn,nn,dis⟩ := box.sides i hi
  have ne : P i ≠ N i := by
    obtain ⟨x,hx⟩ := pn
    exact fun he => disjoint_left.mp dis hx (he ▸ hx)
  let W := P i ∪ N i
  let D : Finset (Finset α) := {P i,N i}
  let C := A.image (· \ W)
  let F := B.image (· \ W)
  have dc : D.card = 2 := by simp [D,ne]
  have sub : W ⊆ s := by
    rw [← box.cover]
    exact fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hx⟩)
  have total : (s \ W).card + ((P i).card + (N i).card) = s.card := by
    rw [← card_union_of_disjoint dis]
    exact card_sdiff_add_card_eq_card sub
  have ca : A.card ≤ 2 * C.card := by
    rw [← dc]
    apply trace_count
    intro a ha'
    simpa [D,W] using side_trace box hi ha'
  have cb : B.card ≤ ((P i).card * (N i).card) * F.card := by
    let T := ((P i).powersetCard 1 ×ˢ (N i).powersetCard 1).image fun p => p.1 ∪ p.2
    have ts : T.card ≤ (P i).card * (N i).card := by
      unfold T
      apply card_image_le.trans
      simp
    apply le_trans _ (Nat.mul_le_mul_right F.card ts)
    apply trace_count
    intro b hb'
    obtain ⟨p1,n1⟩ := one b hb'
    exact mem_image.mpr ⟨(b ∩ P i,b ∩ N i),mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right,p1⟩,mem_powersetCard.mpr
      ⟨inter_subset_right,n1⟩⟩,by simp [W,inter_union_distrib_left]⟩
  have cr : Cross C F (t-1) := by
    intro r hr l hl
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hr
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hl
    have cut : ((a ∩ b) ∩ W).card = 1 := by
      rw [inter_comm a b,inter_assoc]
      rcases side_trace box hi ha' with he|he
      · exact he.symm ▸ (one b hb').1
      · exact he.symm ▸ (one b hb').2
    rw [show (a \ W) ∩ (b \ W) = (a ∩ b) \ W by ext; simp; tauto]
    have cc := card_sdiff_add_card_inter (a ∩ b) W
    rw [cut,h a ha' b hb'] at cc
    omega
  have le : (C.card : ℚ)*F.card ≤ opt (s \ W).card (t-1) :=
    upper (ground_project ha W) (ground_project hb W) cr
  have bound : 2 * opt s.card t ≤ (2*((P i).card : ℚ))*(2*((N i).card : ℚ)) *
      opt (s \ W).card (t-1) := by
    rw [← eq]
    have ca' : (A.card : ℚ) ≤ 2 * C.card := by exact_mod_cast ca
    have cb' : (B.card : ℚ) ≤ ((P i).card : ℚ) * (N i).card * F.card := by exact_mod_cast cb
    calc
      _ ≤ 2*((2*(C.card : ℚ))*(((P i).card : ℚ)*(N i).card*F.card)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ca' cb' (by positivity) (by positivity)) (by norm_num)
      _ = (2*((P i).card : ℚ))*(2*((N i).card : ℚ))*((C.card : ℚ)*F.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left le (by positivity)
  obtain ⟨pc,nc,rfl⟩ := wide_arith total ht hn bound
  have all : s = W := by
    refine Subset.antisymm (fun x hx => ?_) sub
    by_contra xw
    obtain ⟨a,ha',ax⟩ := aa x hx
    obtain ⟨b,hb',bx⟩ := ab x hx
    have zero := cr _ (mem_image_of_mem _ ha') _ (mem_image_of_mem _ hb')
    have xp := card_pos.mpr (show ((a \ W) ∩ (b \ W)).Nonempty from
      ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨ax,xw⟩,mem_sdiff.mpr ⟨bx,xw⟩⟩⟩)
    omega
  have cover : D.biUnion id = s := by simp [D,all,W]
  have bl : Blocks s D := by
    refine ⟨cover,?_,?_⟩
    · simp only [D,mem_insert,mem_singleton]
      rintro d (rfl|rfl)
      · exact ⟨pn,pc⟩
      exact ⟨nn,nc⟩
    · simp only [D,mem_insert,mem_singleton]
      rintro d (rfl|rfl) e (rfl|rfl) de
      · exact (de rfl).elim
      · exact dis
      · exact dis.symm
      exact (de rfl).elim
  have ad : A ⊆ D := by
    intro a ha'
    have hz : a ∩ W = a := inter_eq_left.mpr (by rw [← all]; exact ha a ha')
    have tr := side_trace box hi ha'
    change a ∩ W = _ ∨ a ∩ W = _ at tr
    simpa [D,hz] using tr
  have bt : B ⊆ Trans D := by
    intro b hb'
    refine mem_filter.mpr ⟨mem_powerset.mpr (by rw [cover]; exact hb b hb'),?_⟩
    simp only [D,mem_insert,mem_singleton]
    rintro d (rfl|rfl)
    · exact (one b hb').1
    exact (one b hb').2
  have dg : OnGround s D := fun d hd => by
    rw [← cover]
    exact fun x hx => mem_biUnion.mpr ⟨d,hd,hx⟩
  have tg : OnGround s (Trans D) := fun b hb' => by
    rw [← cover]
    exact mem_powerset.mp (mem_filter.mp hb').1
  have cross : Cross D (Trans D) 1 := fun d hd b hb' => by
    rw [inter_comm]
    exact (mem_filter.mp hb').2 d hd
  obtain ⟨ae,be⟩ := eq_of_optimal ad bt (by omega) eq (upper dg tg cross)
  exact ⟨D,bl,Or.inr dc,be,ae.trans (level_one D).symm⟩

#print axioms wide_box
end KiwiLean.R011
