import KiwiLean.WestDiagonal.WestTallyExec
import KiwiLean.Wave56_7West

namespace KiwiLean.Wave56_7

set_option maxRecDepth 4096

def tallyAlphabet : List Nat := List.range' 1 8

def tallyPrefixBlock (a b : Nat) : List (List Nat) :=
  ((tallyAlphabet.product tallyAlphabet).map (fun c => [a,b,c.1,c.2])).filter (fun l => l.Nodup)

def tallyPrefixes : List (List Nat) :=
  (tallyAlphabet.product tallyAlphabet).flatMap (fun ab => tallyPrefixBlock ab.1 ab.2)

theorem tallyPrefixBlock_mem {p : List Nat} {a b : Nat} :
    p∈tallyPrefixBlock a b ↔
      p.Nodup ∧ ∃ c ∈ tallyAlphabet, ∃ d ∈ tallyAlphabet, p=[a,b,c,d] := by
  constructor
  · intro h
    obtain ⟨hl,hn⟩ := List.mem_filter.mp h
    obtain ⟨⟨c,d⟩,hM,rfl⟩ := List.mem_map.mp hl
    have H := List.mem_product.mp hM
    exact ⟨of_decide_eq_true hn,c,H.1,d,H.2,rfl⟩
  · rintro ⟨hn,c,hc,d,hd,rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(c,d),List.mem_product.mpr ⟨hc,hd⟩,rfl⟩,
      decide_eq_true hn⟩

theorem tallyPrefixes_mem {p : List Nat} :
    p∈tallyPrefixes ↔ p.length=4 ∧ p.Nodup ∧ p⊆tallyAlphabet := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,hB⟩ := List.mem_flatMap.mp h
    have H := List.mem_product.mp hab
    obtain ⟨hn,c,hc,d,hd,rfl⟩ := tallyPrefixBlock_mem.mp hB
    refine ⟨rfl,hn,?_⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact H.1
    · exact H.2
    · exact hc
    · exact hd
  · rintro ⟨hL,hN,hS⟩
    cases p with
    | nil => simp at hL
    | cons a p =>
      cases p with
      | nil => simp at hL
      | cons b p =>
        cases p with
        | nil => simp at hL
        | cons c p =>
          cases p with
          | nil => simp at hL
          | cons d p =>
            have hp : p=[] := by simpa using hL
            subst p
            exact List.mem_flatMap.mpr ⟨(a,b),List.mem_product.mpr ⟨hS (by simp),hS (by simp)⟩,
              tallyPrefixBlock_mem.mpr ⟨hN,c,hS (by simp),d,hS (by simp),rfl⟩⟩

theorem tallyPrefixBlock_nodup (a b : Nat) : (tallyPrefixBlock a b).Nodup := by
  have H : tallyAlphabet.Nodup := List.nodup_range'
  apply List.Nodup.filter
  apply (H.product H).map
  intro u v h
  obtain ⟨u₁,u₂⟩ := u
  obtain ⟨v₁,v₂⟩ := v
  simp at h
  rcases h with ⟨rfl,rfl⟩
  rfl

theorem tallyPrefixes_nodup : tallyPrefixes.Nodup := by
  have H : tallyAlphabet.Nodup := List.nodup_range'
  rw [tallyPrefixes,List.nodup_flatMap]
  refine ⟨fun ab _ => tallyPrefixBlock_nodup ab.1 ab.2,?_⟩
  exact (H.product H).imp (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h p hp hq
    obtain ⟨_,u,_,v,_,rfl⟩ := tallyPrefixBlock_mem.mp hp
    obtain ⟨_,e,_,f,_,H⟩ := tallyPrefixBlock_mem.mp hq
    simp only [List.cons.injEq,and_true] at H
    rcases H with ⟨rfl,rfl,_,_⟩
    exact h rfl)

theorem tallyPrefixWords_iff {p w : List Nat} (hp : p∈tallyPrefixes) :
    w∈tallyPrefixWords p ↔ w∈markerWords ∧ w.take 4 = p := by
  obtain ⟨h4,hN,hS⟩ := tallyPrefixes_mem.mp hp
  let r := tallyAlphabet.filter (· ∉ p)
  have hR : r.Nodup := (show tallyAlphabet.Nodup from List.nodup_range').filter _
  have P : (p++r).Perm tallyAlphabet := by
    have H : (p++r).Nodup := List.nodup_append'.mpr ⟨hN,hR,(by
      intro a ha hr
      have E := (List.mem_filter.mp hr).2
      simp [ha] at E)⟩
    refine (List.perm_ext_iff_of_nodup H List.nodup_range').mpr ?_
    intro a
    simp only [List.mem_append,r,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun h => hS h) And.left,fun h => by
      by_cases hh : a∈p
      · exact Or.inl hh
      · exact Or.inr ⟨h,hh⟩⟩
  change w ∈ r.permutations'.map (p ++ ·) ↔ _
  constructor
  · rintro h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have Q := ((List.mem_permutations'.mp hv).append_left p).trans P
    exact ⟨List.mem_permutations'.mpr Q,by rw [← h4]; simp⟩
  · rintro ⟨hw,hpw⟩
    refine List.mem_map.mpr ⟨w.drop 4,?_,?_⟩
    · have hW : (p++w.drop 4).Perm (p++r) := by
        rw [← hpw,List.take_append_drop,hpw]
        exact (List.mem_permutations'.mp hw).trans P.symm
      exact List.mem_permutations'.mpr ((List.perm_append_left_iff p).mp hW)
    · rw [← hpw,List.take_append_drop]

theorem tallyPrefixWords_nodup (p : List Nat) : (tallyPrefixWords p).Nodup := by
  unfold tallyPrefixWords
  apply List.Nodup.map (fun _ _ h => List.append_cancel_left h)
  exact (List.permutations_perm_permutations' _).nodup_iff.mp
    (List.nodup_permutations _ ((show (List.range' 1 8).Nodup from List.nodup_range').filter _))

theorem tallyPrefixWords_partition :
    (tallyPrefixes.flatMap tallyPrefixWords).Perm markerWords := by
  have hn : (tallyPrefixes.flatMap tallyPrefixWords).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p _ => tallyPrefixWords_nodup p,?_⟩
    refine List.pairwise_iff_forall_sublist.mpr ?_
    intro a b h
    have ha := h.subset (by simp : a∈[a,b])
    have hb := h.subset (by simp : b∈[a,b])
    have hne := (tallyPrefixes_nodup.sublist h)
    intro w hwa hwb
    have E := (tallyPrefixWords_iff ha).mp hwa
    have F := (tallyPrefixWords_iff hb).mp hwb
    have he := E.2.symm.trans F.2
    simp [he] at hne
  refine (List.perm_ext_iff_of_nodup hn (nodup_westPermutations 8)).mpr ?_
  intro w
  constructor
  · intro h
    obtain ⟨p,hp,hw⟩ := List.mem_flatMap.mp h
    exact ((tallyPrefixWords_iff hp).mp hw).1
  · intro h
    have hP := List.mem_permutations'.mp h
    have hL : w.length=8 := hP.length_eq.trans (by simp)
    have hT : w.take 4∈tallyPrefixes := tallyPrefixes_mem.mpr ⟨by simp [hL],
      (hP.nodup_iff.mpr List.nodup_range').take,fun a ha => hP.mem_iff.mp (List.mem_of_mem_take ha)⟩
    exact List.mem_flatMap.mpr ⟨_,hT,(tallyPrefixWords_iff hT).mpr ⟨h,rfl⟩⟩

#print axioms tallyPrefixWords_partition
end KiwiLean.Wave56_7
