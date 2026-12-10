import KiwiLean.Wave32_6SteinerSupport.PointBlocks

namespace KiwiLean.Wave32_6

open Finset
variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P]

def AllSeparated (D : TripleSystem P B) (S : Finset (P ⊕ B)) : Prop :=
  ∀ u ∈ survivors S, ∀ v ∈ survivors S, u ≠ v → ¬ Away D.graph S (.inl u) (.inl v)

theorem TripleSystem.pairBlock_deleted_of_separated (D : TripleSystem P B)
    {S : Finset (P ⊕ B)} (hs : AllSeparated D S) {u v : P}
    (hu : u ∈ survivors S) (hv : v ∈ survivors S) (h : u ≠ v) :
    D.pairBlock u v h ∈ S.toRight := by
  apply Finset.mem_toRight.mpr
  by_contra hb
  exact hs u hu v hv h (D.join_pair S h (mem_survivors.mp hu) (mem_survivors.mp hv) hb)

theorem TripleSystem.separated_pair_count (D : TripleSystem P B) (S : Finset (P ⊕ B))
    (hs : AllSeparated D S) :
    (survivors S).offDiag.card ≤ ∑ b ∈ S.toRight, ((survivors S) ∩ D.pts b).offDiag.card := by
  classical
  let W := (survivors S).offDiag
  let f (w : P×P) : Option B := if h : w.1 ≠ w.2 then some (D.pairBlock w.1 w.2 h) else none
  let T := S.toRight.image some
  have Hmaps : (W : Set (P × P)).MapsTo f T := by
    intro w hw
    obtain ⟨hl,hr,hn⟩ := Finset.mem_offDiag.mp hw
    have H := D.pairBlock_deleted_of_separated hs hl hr hn
    simpa [f,hn,T] using Finset.mem_toRight.mp H
  have hcard : W.card = ∑ b ∈ T, (W.filter (fun w => f w = b)).card :=
    Finset.card_eq_sum_card_fiberwise Hmaps
  rw [hcard,Finset.sum_image]
  · apply Finset.sum_le_sum
    intro b hb
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨hl,hr,hn⟩ := Finset.mem_offDiag.mp hw
    have heB : D.pairBlock w.1 w.2 hn = b := by simpa [f,hn] using he
    have H := D.pairBlock_owns w.1 w.2 hn
    rw [heB] at H
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_inter.mpr ⟨hl,H.1⟩,Finset.mem_inter.mpr ⟨hr,H.2⟩,hn⟩
  · intro x _ y _ he
    exact Option.some_injective B he

theorem TripleSystem.separated_small (D : TripleSystem P B) (S : Finset (P ⊕ B))
    (hs : AllSeparated D S) (hS : S.card ≤ Fintype.card P-2) (hv : 3 ≤ Fintype.card P) :
    (survivors S).card ≤ 4 := by
  have HC := D.separated_pair_count S hs
  have H : (∑ b ∈ S.toRight, ((survivors S) ∩ D.pts b).offDiag.card) ≤
      ∑ _ ∈ S.toRight, (6 : ℕ) := by
    apply Finset.sum_le_sum
    intro b _
    have hl := Finset.card_le_card
      (show ((survivors S) ∩ D.pts b).offDiag ⊆ (D.pts b).offDiag from
        fun p hp => by
          obtain ⟨h1,h2,h3⟩ := Finset.mem_offDiag.mp hp
          exact Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp h1).2,(Finset.mem_inter.mp h2).2,h3⟩)
    simp only [Finset.offDiag_card,D.three] at hl
    simpa only [Finset.offDiag_card] using hl
  have bound := HC.trans H
  rw [Finset.offDiag_card,Finset.sum_const,nsmul_eq_mul] at bound
  let t := (survivors S).card
  change t*t-t ≤ S.toRight.card*6 at bound
  have hbud := survivors_budget S
  by_contra! h
  change 4 < t at h
  have hdiff : t ≤ t*t := by nlinarith
  have bb : (t : ℤ)*(t : ℤ) ≤ t + (S.toRight.card : ℤ)*6 := by exact_mod_cast (by omega : t*t≤t+S.toRight.card*6)
  have b : (t : ℤ)*(t : ℤ)-t ≤ (S.toRight.card : ℤ)*6 := by linarith
  have hp := mul_pos (show (0 : ℤ) < (t : ℤ)-3 by omega) (show (0 : ℤ) < (t : ℤ)-4 by omega)
  change t + S.card = _ at hbud
  linarith only [b, show (S.toRight.card : ℤ) ≤ (t : ℤ)-2 by omega, show 0 < (t : ℤ)*(t : ℤ)-7*t+12 by nlinarith]

theorem TripleSystem.separated_not_four (D : TripleSystem P B) (S : Finset (P ⊕ B))
    (hs : AllSeparated D S) (ht : (survivors S).card = 4) (hS : S.toRight.card ≤ 2) : False := by
  classical
  have HC := D.separated_pair_count S hs
  rw [Finset.offDiag_card,ht] at HC
  have Hupper (b : B) : ((survivors S) ∩ D.pts b).offDiag.card ≤ 6 := by
    rw [Finset.offDiag_card]
    have h := Finset.card_le_card (Finset.inter_subset_right :
      (survivors S) ∩ D.pts b ⊆ D.pts b)
    rw [D.three] at h
    interval_cases he : ((survivors S) ∩ D.pts b).card <;> decide
  have Htop : (12 : ℕ) ≤ ∑ b ∈ S.toRight, (6 : ℕ) := HC.trans (Finset.sum_le_sum (fun b _ => Hupper b))
  simp at Htop
  have h2 : S.toRight.card = 2 := by omega
  obtain ⟨a,b,hab,hAB⟩ := Finset.card_eq_two.mp h2
  rw [hAB,Finset.sum_pair hab] at HC
  have H1 := Hupper a
  have H2 := Hupper b
  have ha6 : 6 ≤ ((survivors S) ∩ D.pts a).offDiag.card := by omega
  have hb6 : 6 ≤ ((survivors S) ∩ D.pts b).offDiag.card := by omega
  have hCa : ((survivors S) ∩ D.pts a).card = 3 := by
    rw [Finset.offDiag_card] at ha6
    have h := Finset.card_le_card (Finset.inter_subset_right :
      (survivors S) ∩ D.pts a ⊆ D.pts a)
    rw [D.three] at h
    interval_cases he : ((survivors S) ∩ D.pts a).card <;> omega
  have hCb : ((survivors S) ∩ D.pts b).card = 3 := by
    rw [Finset.offDiag_card] at hb6
    have h := Finset.card_le_card (Finset.inter_subset_right :
      (survivors S) ∩ D.pts b ⊆ D.pts b)
    rw [D.three] at h
    interval_cases he : ((survivors S) ∩ D.pts b).card <;> omega
  let A := (survivors S) ∩ D.pts a
  let C := (survivors S) ∩ D.pts b
  have hU := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left :
    A ∪ C ⊆ survivors S)
  have hI := Finset.card_union_add_card_inter A C
  have hi : 1 < (A ∩ C).card := by
    change A.card = 3 at hCa
    change C.card = 3 at hCb
    omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hi
  have Hmem {w : P} (h : w ∈ A ∩ C) : w ∈ D.pts a ∧ w ∈ D.pts b := by
    exact ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h).1).2,
      (Finset.mem_inter.mp (Finset.mem_inter.mp h).2).2⟩
  exact hab ((D.pairBlock_eq u v huv (Hmem hu).1 (Hmem hv).1).trans
    (D.pairBlock_eq u v huv (Hmem hu).2 (Hmem hv).2).symm)

open Finset
variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P]

theorem TripleSystem.exceptional_triple (D : TripleSystem P B) (S : Finset (P ⊕ B))
    (hs : AllSeparated D S) (hS : S.card ≤ Fintype.card P-2) (hv : 3 ≤ Fintype.card P) :
    ∃ b, S.toRight = {b} ∧ survivors S = D.pts b := by
  classical
  have Hbud := survivors_budget S
  have hmin : 2 ≤ (survivors S).card := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (survivors S).card)
  let b := D.pairBlock x y hxy
  have hb : b ∈ S.toRight := D.pairBlock_deleted_of_separated hs hx hy hxy
  have hbpos := Finset.card_pos.mpr ⟨b,hb⟩
  have hmax := D.separated_small S hs hS hv
  have h3 : (survivors S).card = 3 := by
    by_contra! h
    exact D.separated_not_four S hs (by omega) (by omega)
  have h1 : S.toRight.card = 1 := by omega
  have hsingle : S.toRight = {b} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hb)
    simp [h1]
  refine ⟨b,hsingle,?_⟩
  have hsub : survivors S ⊆ D.pts b := by
    intro z hz
    by_cases h : x = z
    · subst z
      exact (D.pairBlock_owns x y hxy).1
    · have hp := D.pairBlock_deleted_of_separated hs hx hz h
      rw [hsingle,Finset.mem_singleton] at hp
      have hh := (D.pairBlock_owns x z h).2
      rwa [hp] at hh
  exact Finset.eq_of_subset_of_card_le hsub (by rw [h3,D.three])

theorem TripleSystem.exceptional_restoration (D : TripleSystem P B) {S T : Finset (P ⊕ B)}
    (hs : AllSeparated D T) (hT : T.card ≤ Fintype.card P-2) (hv : 3 ≤ Fintype.card P)
    (hST : S ⊆ T) (hne : S ≠ T) {x y : P}
    (hx : x ∈ survivors T) (hy : y ∈ survivors T) (hxy : x ≠ y) :
    Away D.graph S (.inl x) (.inl y) := by
  classical
  obtain ⟨b,hB,hsurv⟩ := D.exceptional_triple T hs hT hv
  obtain ⟨z,hzT,hzS⟩ : ∃ z, z ∈ T ∧ z ∉ S := by
    by_contra! hn
    exact hne (Finset.Subset.antisymm hST (fun z hz => hn z hz))
  have hxS : Sum.inl x ∉ S := fun h => mem_survivors.mp hx (hST h)
  have hyS : Sum.inl y ∉ S := fun h => mem_survivors.mp hy (hST h)
  cases z with
  | inr b' =>
    have he : b' = b := by
      have H := Finset.mem_toRight.mpr hzT
      rwa [hB,Finset.mem_singleton] at H
    subst b'
    have hpb := D.pairBlock_deleted_of_separated hs hx hy hxy
    rw [hB,Finset.mem_singleton] at hpb
    exact D.join_pair S hxy hxS hyS (hpb.symm ▸ hzS)
  | inl z =>
    have hzw : z ∉ survivors T := fun h => mem_survivors.mp h hzT
    have h1 : x ≠ z := fun h => hzw (h ▸ hx)
    have h2 : z ≠ y := fun h => hzw (h.symm ▸ hy)
    have no_b (b' : B) (hb' : z ∈ D.pts b') : Sum.inr b' ∉ S := by
      intro hh
      have H := Finset.mem_toRight.mpr (hST hh)
      rw [hB,Finset.mem_singleton] at H
      exact hzw (by rw [hsurv,← H]; exact hb')
    have p1 := D.join_pair S h1 hxS hzS (no_b _ (D.pairBlock_owns x z h1).2)
    have p2 := D.join_pair S h2 hzS hyS (no_b _ (D.pairBlock_owns z y h2).1)
    exact p1.trans p2

omit [DecidableEq B] in
theorem TripleSystem.separated_if_no_pair (D : TripleSystem P B) (S : Finset (P ⊕ B))
    (h : ¬∃ p, 2 ≤ (D.pointComp S p).card) : AllSeparated D S := by
  intro u hu v hv huv hconn
  have hSub : ({u,v} : Finset P) ⊆ D.pointComp S u := by
    intro a ha
    rcases (Finset.mem_insert.mp ha) with rfl | he
    · exact D.mem_pointComp.mpr (Away.refl (mem_survivors.mp hu))
    · have he' := Finset.mem_singleton.mp he
      subst a
      exact D.mem_pointComp.mpr hconn
  have H := Finset.card_le_card hSub
  rw [Finset.card_pair huv] at H
  exact h ⟨u,H⟩

noncomputable def TripleSystem.rootOpt (D : TripleSystem P B) (S : Finset (P ⊕ B)) : Option P := by
  classical
  exact if h : ∃ p, 2 ≤ (D.pointComp S p).card then some (Classical.choose h)
    else if h' : (survivors S).Nonempty then some (Classical.choose h') else none

noncomputable def TripleSystem.canonicalRegion (D : TripleSystem P B) (S : Finset (P ⊕ B)) :
    Set (P ⊕ B) := {v | ∃ p, D.rootOpt S = some p ∧ Away D.graph S (.inl p) v}

omit [DecidableEq B] in
theorem TripleSystem.rootOpt_if_survives (D : TripleSystem P B) (S : Finset (P ⊕ B))
    (hs : (survivors S).Nonempty) :
    ∃ p ∈ survivors S, D.rootOpt S = some p ∧
      (2 ≤ (D.pointComp S p).card ∨ AllSeparated D S) := by
  classical
  unfold TripleSystem.rootOpt
  split_ifs with h
  · have hh := Classical.choose_spec h
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0 < (D.pointComp S (Classical.choose h)).card)
    refine ⟨Classical.choose h, mem_survivors.mpr (D.mem_pointComp.mp hq).start,rfl,Or.inl hh⟩
  · exact ⟨Classical.choose hs,Classical.choose_spec hs,rfl,Or.inr (D.separated_if_no_pair S h)⟩

omit [DecidableEq B] in
theorem TripleSystem.canonicalRegion_eq (D : TripleSystem P B) (S : Finset (P ⊕ B)) (p : P)
    (hp : D.rootOpt S = some p) :
    D.canonicalRegion S = {v | Away D.graph S (.inl p) v} := by
  ext v
  constructor
  · rintro ⟨q,hq,hw⟩
    rwa [Option.some.inj (hq.symm.trans hp)] at hw
  · intro h
    exact ⟨p,hp,h⟩

noncomputable def TripleSystem.haven (D : TripleSystem P B) (hv : 3 ≤ Fintype.card P) :
    Haven D.graph (Fintype.card P-2) where
  region := D.canonicalRegion
  component S hS := by
    have H := survivors_budget S
    have hn : (survivors S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p,hp,he,_⟩ := D.rootOpt_if_survives S hn
    exact ⟨.inl p,mem_survivors.mp hp,D.canonicalRegion_eq S p he⟩
  mono_component {S T} hs ht := by
    classical
    by_cases he : S = T
    · subst T; exact Set.Subset.rfl
    have hs' : S.card ≤ Fintype.card P-3 := by
      have H := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩)
      omega
    have hbs := survivors_budget S
    have hbt := survivors_budget T
    obtain ⟨p,hp,heS,hpair | hsep⟩ := D.rootOpt_if_survives S (Finset.card_pos.mp (by omega))
    · obtain ⟨q,hq,heT,hpairT | hsepT⟩ := D.rootOpt_if_survives T (Finset.card_pos.mp (by omega))
      · rw [D.canonicalRegion_eq S p heS,D.canonicalRegion_eq T q heT]
        have hab := D.meets_dominant hs p q (D.dominant_of_pair S hs' hv p hpair) hpairT
        exact fun _ h => hab.trans (Away.antitone h hs)
      · obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (survivors T).card)
        have hExist : ∃ v ∈ survivors T, v ≠ q := by
          by_cases h : x = q
          · exact ⟨y,hy,fun hh => hxy (h.trans hh.symm)⟩
          · exact ⟨x,hx,h⟩
        obtain ⟨v,hv',hne⟩ := hExist
        have hqv := D.exceptional_restoration hsepT ht hv hs he hq hv' hne.symm
        have hsub : ({q,v} : Finset P) ⊆ D.pointComp S q := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact D.mem_pointComp.mpr (Away.refl (fun hh => mem_survivors.mp hq (hs hh)))
          · have hh := Finset.mem_singleton.mp ha
            subst a
            exact D.mem_pointComp.mpr hqv
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hne.symm] at hcard
        have hab := D.meets_dominant (Finset.Subset.refl S) p q
          (D.dominant_of_pair S hs' hv p hpair) hcard
        rw [D.canonicalRegion_eq S p heS,D.canonicalRegion_eq T q heT]
        exact fun _ h => hab.trans (Away.antitone h hs)
    · obtain ⟨x,hx⟩ := D.exists_pair_on_small_cut S hs' hv
      obtain ⟨u,hu,v,hv',hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (D.pointComp S x).card)
      have h1 := D.mem_pointComp.mp hu
      have h2 := D.mem_pointComp.mp hv'
      exact (hsep u (mem_survivors.mpr h1.finish) v (mem_survivors.mpr h2.finish) hne (h1.symm.trans h2)).elim

end KiwiLean.Wave32_6
