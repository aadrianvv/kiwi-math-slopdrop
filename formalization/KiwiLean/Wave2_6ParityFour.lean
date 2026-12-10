module

public import KiwiLean.Wave2_6Parity

/-! The four-signature case of the five-nonvertex bound. -/

@[expose] public section
namespace KiwiLean.Wave2_6

open Finset

private theorem midpoint_of_pair_ne_left {d : ℕ} {a b : LatticePoint d}
    (hn : a ≠ b) (hp : paritySignature a = paritySignature b) : latticeMidpoint a b ≠ a := by
  intro he
  have hs := twice_latticeMidpoint hp
  rw [he] at hs
  exact hn (add_left_cancel hs)

private theorem midpoint_of_pair_ne_right {d : ℕ} {a b : LatticePoint d}
    (hn : a ≠ b) (hp : paritySignature a = paritySignature b) : latticeMidpoint a b ≠ b := by
  rw [latticeMidpoint_comm]
  exact midpoint_of_pair_ne_left hn.symm hp.symm

private theorem no_midpoint_triple_progression {d : ℕ} {V X : Finset (LatticePoint d)}
    (hmid : MidpointClosed V X) (hdis : Disjoint V X)
    {u v w : LatticePoint d} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w)
    (hvP : paritySignature u = paritySignature v) (hwP : paritySignature u = paritySignature w) :
    latticeMidpoint u v + latticeMidpoint u w ≠ latticeMidpoint v w + latticeMidpoint v w := by
  intro he
  have hp := hvP.symm.trans hwP
  have heq : latticeMidpoint v w = u := by
    funext i
    have h1 := congrFun (twice_latticeMidpoint hvP) i
    have h2 := congrFun (twice_latticeMidpoint hwP) i
    have h3 := congrFun (twice_latticeMidpoint hp) i
    have h4 := congrFun he i
    simp only [Pi.add_apply] at h1 h2 h3 h4
    omega
  have hm := hmid (Or.inl hv) (Or.inl hw) hvw hp
  exact disjoint_left.mp hdis hu (heq ▸ hm)

private theorem class_has_selected_triple {d : ℕ} {V X : Finset (LatticePoint d)}
    (hmid : MidpointClosed V X) (hdis : Disjoint V X)
    {a b c : LatticePoint d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcenter : c+c=a+b) {r : ParitySignature d} (hr : 2 < (parityClass V r).card) :
    ∃ Y ∈ X.powersetCard 3, Y ≠ {a,b,c} ∧ ∑ x ∈ Y, paritySignature x = r := by
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := two_lt_card_iff.mp hr
  obtain ⟨huV,huP⟩ := mem_filter.mp hu
  obtain ⟨hvV,hvP⟩ := mem_filter.mp hv
  obtain ⟨hwV,hwP⟩ := mem_filter.mp hw
  let p := latticeMidpoint u v
  let q := latticeMidpoint u w
  let s := latticeMidpoint v w
  have hp : p ∈ X := hmid (Or.inl huV) (Or.inl hvV) huv (huP.trans hvP.symm)
  have hq : q ∈ X := hmid (Or.inl huV) (Or.inl hwV) huw (huP.trans hwP.symm)
  have hs : s ∈ X := hmid (Or.inl hvV) (Or.inl hwV) hvw (hvP.trans hwP.symm)
  have hpq : p ≠ q := fun h => hvw (half_sum_injective (huP.trans hvP.symm) (huP.trans hwP.symm) h)
  have hps : p ≠ s := fun h => huw (half_sum_injective (hvP.trans huP.symm) (hvP.trans hwP.symm)
    (by rw [latticeMidpoint_comm v u]; exact h))
  have hqs : q ≠ s := fun h => huv (half_sum_injective (hwP.trans huP.symm) (hwP.trans hvP.symm)
    (by rw [latticeMidpoint_comm w u, latticeMidpoint_comm w v]; exact h))
  have h1 : p+q ≠ s+s := no_midpoint_triple_progression hmid hdis huV hvV hwV hvw
    (huP.trans hvP.symm) (huP.trans hwP.symm)
  have h2 : p+s ≠ q+q := by
    simpa only [p,q,s,latticeMidpoint_comm v u] using
      no_midpoint_triple_progression hmid hdis hvV huV hwV huw (hvP.trans huP.symm) (hvP.trans hwP.symm)
  have h3 : q+s ≠ p+p := by
    simpa only [p,q,s,latticeMidpoint_comm w u,latticeMidpoint_comm w v] using
      no_midpoint_triple_progression hmid hdis hwV huV hvV huv (hwP.trans huP.symm) (hwP.trans hvP.symm)
  refine ⟨{p,q,s}, mem_powersetCard.mpr ⟨?_, card_eq_three.mpr ⟨p,q,s,hpq,hps,hqs,rfl⟩⟩, ?_, ?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact hp
    · exact hq
    · exact hs
  · intro he
    have ha' : a ∈ ({p,q,s} : Finset _) := he.symm ▸ mem_insert_self _ _
    have hb' : b ∈ ({p,q,s} : Finset _) := he.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hc' : c ∈ ({p,q,s} : Finset _) := he.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    simp only [mem_insert,mem_singleton] at ha' hb' hc'
    rcases ha' with ha'|ha'|ha' <;> rcases hb' with hb'|hb'|hb' <;> rcases hc' with hc'|hc'|hc' <;>
      rw [ha',hb',hc'] at hcenter <;>
      first
      | exact hab (ha'.trans hb'.symm)
      | exact hac (ha'.trans hc'.symm)
      | exact hbc (hb'.trans hc'.symm)
      | exact h1 hcenter.symm
      | exact h2 hcenter.symm
      | exact h3 hcenter.symm
      | exact h1 (by rw [add_comm p q]; exact hcenter.symm)
      | exact h2 (by rw [add_comm p s]; exact hcenter.symm)
      | exact h3 (by rw [add_comm q s]; exact hcenter.symm)
  · rw [sum_insert (by simp [hpq,hps]), sum_insert (by simpa using hqs), sum_singleton]
    simpa only [p,q,s,add_assoc] using triangle_parity huP hvP hwP

private theorem class_excess_signature {d : ℕ} {V X : Finset (LatticePoint d)}
    (hmid : MidpointClosed V X) (hdis : Disjoint V X)
    {a b c : LatticePoint d} (hb : b ∈ X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpar : paritySignature a = paritySignature b) (hcenter : c+c=a+b)
    {r : ParitySignature d} (hr : 2 < (parityClass V r).card) :
    r ∈ tripleSignatures (X.erase a) ∪ (((X.erase a).erase b).erase c).image paritySignature := by
  obtain ⟨Y,hY,hbad,hsum⟩ := class_has_selected_triple hmid hdis hab hac hbc hcenter hr
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hY
  by_cases haY : a ∈ Y
  · by_cases hbY : b ∈ Y
    · apply mem_union_right
      have hb' : b ∈ Y.erase a := mem_erase.mpr ⟨hab.symm,hbY⟩
      have hcardOne : ((Y.erase a).erase b).card = 1 := by
        rw [card_erase_of_mem hb', card_erase_of_mem haY, hcard]
      obtain ⟨z,hz⟩ := card_eq_one.mp hcardOne
      have hz' : z ∈ (Y.erase a).erase b := by rw [hz]; exact mem_singleton_self _
      have hza := ne_of_mem_erase (mem_of_mem_erase hz')
      have hzb := ne_of_mem_erase hz'
      have hYeq : {a,b,z} = Y := by
        rw [← hz, insert_erase hb', insert_erase haY]
      have hzc : z ≠ c := by
        intro he
        exact hbad (hYeq.symm.trans (by rw [he]))
      have hsumEq : (∑ x ∈ Y, paritySignature x) = paritySignature z := by
        rw [← hYeq, sum_insert (by simp [hab, hza.symm]), sum_insert (by simpa using hzb.symm),
          sum_singleton, ← add_assoc, hpar, paritySignature_add_self, zero_add]
      rw [← hsum, hsumEq]
      exact mem_image_of_mem _ (mem_erase.mpr ⟨hzc, mem_erase.mpr ⟨hzb, mem_erase.mpr
        ⟨hza, hsub (mem_of_mem_erase (mem_of_mem_erase hz'))⟩⟩⟩)
    · apply mem_union_left
      let Y' := insert b (Y.erase a)
      have hbn : b ∉ Y.erase a := fun h => hbY (mem_of_mem_erase h)
      refine mem_image.mpr ⟨Y', mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | he
        · exact mem_erase.mpr ⟨hab.symm, hb⟩
        · exact mem_erase.mpr ⟨ne_of_mem_erase he, hsub (mem_of_mem_erase he)⟩
      · dsimp only [Y']
        rw [card_insert_of_notMem hbn, card_erase_of_mem haY, hcard]
      · dsimp only [Y']
        rw [sum_insert hbn, ← hpar, add_comm, sum_erase_add _ _ haY, hsum]
  · apply mem_union_left
    exact mem_image.mpr ⟨Y, mem_powersetCard.mpr ⟨fun y hy =>
      mem_erase.mpr ⟨fun he => haY (he ▸ hy), hsub hy⟩, hcard⟩, hsum⟩

private theorem parity_signature_sub {d : ℕ} (a b : LatticePoint d) :
    paritySignature (a-b) = paritySignature a - paritySignature b := by
  funext i
  exact Int.cast_sub (a i) (b i)

private theorem midpoint_past_pair {d : ℕ} {u a b c : LatticePoint d}
    (hua : paritySignature u = paritySignature a) (hab : paritySignature a = paritySignature b)
    (hc : c+c=a+b) (huab : latticeMidpoint u a = b) :
    paritySignature (latticeMidpoint u b) = paritySignature c := by
  have he : latticeMidpoint u b = c+(b-a) := by
    funext i
    have h1 := congrFun (twice_latticeMidpoint hua) i
    have h2 := congrFun (twice_latticeMidpoint (hua.trans hab)) i
    have h3 := congrFun hc i
    have h4 := congrFun huab i
    simp only [Pi.add_apply,Pi.sub_apply] at h1 h2 h3 ⊢
    omega
  rw [he, paritySignature_add, parity_signature_sub, hab, sub_self, add_zero]

private theorem midpoint_in_pair_remainder {d : ℕ} {V X : Finset (LatticePoint d)}
    (hmid : MidpointClosed V X) (hdis : Disjoint V X)
    {u a b c : LatticePoint d} (hu : u ∈ V) (ha : a ∈ X) (hb : b ∈ X)
    (hua : paritySignature u = paritySignature a) (hab : paritySignature a = paritySignature b)
    (hc : c+c=a+b) (hunique : ∀ x ∈ X, paritySignature x = paritySignature c → x = c) :
    latticeMidpoint u a ∈ ((X.erase a).erase b).erase c := by
  have hnu : u ≠ a := fun h => disjoint_left.mp hdis hu (h.symm ▸ ha)
  have hnv : u ≠ b := fun h => disjoint_left.mp hdis hu (h.symm ▸ hb)
  have hm := hmid (Or.inl hu) (Or.inr ha) hnu hua
  have hna : latticeMidpoint u a ≠ a := midpoint_of_pair_ne_right hnu hua
  have hnc : latticeMidpoint u a ≠ c := by
    intro h
    have he := twice_latticeMidpoint hua
    rw [h,hc,add_comm a b] at he
    exact hnv (add_right_cancel he.symm)
  have hnb : latticeMidpoint u a ≠ b := by
    intro h
    have hu_b := hua.trans hab
    have hm' := hmid (Or.inl hu) (Or.inr hb) hnv hu_b
    have hmc := hunique _ hm' (midpoint_past_pair hua hab hc h)
    have he := twice_latticeMidpoint hu_b
    rw [hmc,hc] at he
    exact hnu (add_right_cancel he.symm)
  exact mem_erase.mpr ⟨hnc,mem_erase.mpr ⟨hnb,mem_erase.mpr ⟨hna,hm⟩⟩⟩

private theorem repeated_class_has_deficit {d : ℕ} {V X : Finset (LatticePoint d)}
    (hmid : MidpointClosed V X) (hdis : Disjoint V X)
    {a b c : LatticePoint d} (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b)
    (hab : paritySignature a = paritySignature b) (hc : c+c=a+b)
    (hunique : ∀ x ∈ X, paritySignature x = paritySignature c → x = c)
    (hcard : ((X.erase a).erase b |>.erase c).card = 2) :
    (parityClass V (paritySignature a)).card ≤ 1 := by
  by_contra! hn
  obtain ⟨u,v,hu,hv,huv⟩ := one_lt_card_iff.mp hn
  obtain ⟨huV,huP⟩ := mem_filter.mp hu
  obtain ⟨hvV,hvP⟩ := mem_filter.mp hv
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp hcard
  have hpair {t : LatticePoint d} (ht : t ∈ V) (htP : paritySignature t = paritySignature a) :
      (latticeMidpoint t a = x ∧ latticeMidpoint t b = y) ∨
      (latticeMidpoint t a = y ∧ latticeMidpoint t b = x) := by
    have hta := midpoint_in_pair_remainder hmid hdis ht ha hb htP hab hc hunique
    have htb := midpoint_in_pair_remainder hmid hdis ht hb ha (htP.trans hab) hab.symm
      (hc.trans (add_comm a b)) hunique
    rw [erase_right_comm (s := X) (a := b) (b := a), he] at htb
    rw [he] at hta
    have hnab : latticeMidpoint t a ≠ latticeMidpoint t b :=
      fun h => hne (half_sum_injective htP (htP.trans hab) h)
    simp only [mem_insert,mem_singleton] at hta htb
    grind only
  have hoff (h1 : latticeMidpoint u a = latticeMidpoint v b)
      (h2 : latticeMidpoint u b = latticeMidpoint v a) : False := by
    have h := equal_midpoints_sum huP (hvP.trans hab) h1
    have hh := equal_midpoints_sum (huP.trans hab) hvP h2
    apply hne
    funext i
    have h1i := congrFun h i
    have h2i := congrFun hh i
    simp only [Pi.add_apply] at h1i h2i
    omega
  have hon (h : latticeMidpoint u a = latticeMidpoint v a) : False :=
    huv (add_right_cancel (equal_midpoints_sum huP hvP h))
  rcases hpair huV huP with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases hpair hvV hvP with ⟨h3,h4⟩|⟨h3,h4⟩
  · exact hon (h1.trans h3.symm)
  · exact hoff (h1.trans h4.symm) (h2.trans h3.symm)
  · exact hoff (h1.trans h4.symm) (h2.trans h3.symm)
  · exact hon (h1.trans h3.symm)

/-- With four signatures, the repeated pair and its center leave two further
points. The only repeated signature belongs to that pair, whose vertex class
has a deficit. -/
theorem four_signature_witness {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) (hdis : Disjoint V X)
    (hfour : (X.image paritySignature).card = 4) :
    ∃ a b c : LatticePoint d, a ∈ X ∧ b ∈ X ∧ c ∈ X ∧
      a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ paritySignature a = paritySignature b ∧
      c+c = a+b ∧ (((X.erase a).erase b).erase c).card = 2 ∧
      Set.InjOn paritySignature (X.erase a : Set (LatticePoint d)) ∧
      (parityClass V (paritySignature a)).card ≤ 1 := by
  have hdup : ∃ a ∈ X, ∃ b ∈ X, paritySignature a = paritySignature b ∧ a ≠ b := by
    by_contra! hn
    have hinj : Set.InjOn paritySignature (X : Set (LatticePoint d)) :=
      fun a ha b hb hp => hn a ha b hb hp
    have he := card_image_of_injOn hinj
    omega
  obtain ⟨a,ha,b,hb,hpar,hab⟩ := hdup
  let c := latticeMidpoint a b
  have hc : c ∈ X := hmid (Or.inr ha) (Or.inr hb) hab hpar
  have hca : c ≠ a := midpoint_of_pair_ne_left hab hpar
  have hcb : c ≠ b := midpoint_of_pair_ne_right hab hpar
  have hcenter : c+c=a+b := twice_latticeMidpoint hpar
  let A := X.erase a
  have hA : A.card = 4 := by dsimp [A]; rw [card_erase_of_mem ha, hX]
  have hbA : b ∈ A := mem_erase.mpr ⟨hab.symm,hb⟩
  have hcA : c ∈ A := mem_erase.mpr ⟨hca,hc⟩
  have himage : A.image paritySignature = X.image paritySignature := by
    ext p
    constructor
    · intro hp
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      exact mem_image_of_mem _ (mem_of_mem_erase hu)
    · intro hp
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      by_cases hua : u = a
      · rw [hua,hpar]
        exact mem_image_of_mem _ hbA
      · exact mem_image_of_mem _ (mem_erase.mpr ⟨hua,hu⟩)
  have hinj : Set.InjOn paritySignature (A : Set (LatticePoint d)) :=
    card_image_iff.mp (himage.symm ▸ hfour.trans hA.symm)
  have hnot : paritySignature c ≠ paritySignature a :=
    fun h => hcb (hinj hcA hbA (h.trans hpar))
  have huniq (z : LatticePoint d) (hz : z ∈ X) (hzP : paritySignature z = paritySignature c) :
      z = c := by
    have hza : z ≠ a := fun e => hnot (e ▸ hzP.symm)
    exact hinj (mem_erase.mpr ⟨hza,hz⟩) hcA hzP
  let D := (A.erase b).erase c
  have hcB : c ∈ A.erase b := mem_erase.mpr ⟨hcb,hcA⟩
  have hD : D.card = 2 := by dsimp [D]; rw [card_erase_of_mem hcB, card_erase_of_mem hbA, hA]
  have hdef := repeated_class_has_deficit hmid hdis ha hb hab hpar hcenter huniq hD
  exact ⟨a,b,c,ha,hb,hc,hab,hca,hcb,hpar,hcenter,hD,hinj,hdef⟩

/-- Four parity signatures give at most six excess classes and force a
deficit in the class of the repeated signature. -/
theorem vertex_card_le_sharp_of_four_parities {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) (hdis : Disjoint V X)
    (hfour : (X.image paritySignature).card = 4) : V.card ≤ 2^(d+1)+5 := by
  obtain ⟨a,b,c,ha,hb,_,hab,hca,hcb,hpar,hcenter,hD,_,hdef⟩ :=
    four_signature_witness hX hmid hdis hfour
  let A := X.erase a
  have hA : A.card = 4 := by dsimp [A]; rw [card_erase_of_mem ha, hX]
  let D := (A.erase b).erase c
  let E := tripleSignatures A ∪ D.image paritySignature
  have hT : (tripleSignatures A).card ≤ 4 := by
    apply card_image_le.trans
    rw [card_powersetCard,hA]
    decide
  have hE : E.card ≤ 6 :=
    (card_union_le _ _).trans (Nat.add_le_add hT (card_image_le.trans_eq hD))
  have hbound := vertex_card_le_by_charges V E {paritySignature a} (fun r => by
    by_cases hr : r = paritySignature a
    · rw [hr, ite_eq_left (mem_singleton_self _)]
      omega
    · rw [ite_eq_right (mt mem_singleton.mp hr), add_zero]
      have hsmall := class_card_le_three_of_four_le_parities hX hmid hfour.ge r
      by_cases hlarge : 2 < (parityClass V r).card
      · have hm : r ∈ E :=
          class_excess_signature hmid hdis hb hab hca.symm hcb.symm hpar hcenter hlarge
        rw [ite_eq_left hm]
        omega
      · omega)
  rw [card_singleton] at hbound
  omega

#print axioms vertex_card_le_sharp_of_four_parities

end KiwiLean.Wave2_6
