import KiwiLean.WestDiagonal.WestDoubleRanked
import KiwiLean.WestDiagonal.WestThreeCapsReverse

namespace KiwiLean.Wave56_7

theorem TopPrefix.truncate {w L R : List Nat} (h : TopPrefix w (L++R)) :
    TopPrefix w L := by
  obtain ⟨hs,S,hp,hc⟩ := h
  obtain ⟨hL,hR,hLR⟩ := List.pairwise_append.mp hs
  refine ⟨hL,R++S,by simpa only [List.append_assoc] using hp,?_⟩
  intro x hx t ht
  rcases List.mem_append.mp hx with hx | hx
  · exact hLR _ ht _ hx
  · exact hc _ hx _ (List.mem_append_left _ ht)

theorem top_five_order {w : List Nat} {M a b c e : Nat}
    (h : TopPrefix w [M,a,b,c,e]) : e<c ∧ c<b ∧ b<a ∧ a<M := by
  have K := List.pairwise_cons.mp h.1
  have L := List.pairwise_cons.mp K.2
  have N := List.pairwise_cons.mp L.2
  exact ⟨(List.pairwise_cons.mp N.2).1 e (by simp),N.1 c (by simp),
    L.1 b (by simp),K.1 a (by simp)⟩

theorem top_five_fourth_bound {w : List Nat} {M a b c e x : Nat}
    (h : TopPrefix w [M,a,b,c,e]) (hx : x∈w) (hm : x≠M) (ha : x≠a) (hb : x≠b) :
    x ≤ c := by
  have H := top_five_order h
  by_cases hc : x=c
  · omega
  by_cases he : x=e
  · omega
  exact (h.lt_of_not_mem hx (by simp [hm,ha,hb,hc,he]) (by simp)).le

theorem doubleCapsShape_of_ranked {w : List Nat} {M a b c e : Nat}
    (hN : w.Nodup) (hT : TopPrefix w [M,a,b,c,e]) (h : DoubleCapsRanked w M a b c e) :
    DoubleTwoCapShape w := by
  obtain ⟨A,B,d,u,hW,hu,huA,hc,he⟩ := h
  obtain ⟨ec,cb,ba,aM⟩ := top_five_order hT
  have P₄ : TopPrefix w [M,a,b,c] := hT.truncate (L:=[M,a,b,c]) (R:=[e])
  have hd : c<d := by rcases hu with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega
  have huc : c<u := by rcases hu with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  have hud : u≠d := by rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have J := List.nodup_append'.mp (hW ▸ hN)
  have JM := List.nodup_cons.mp J.2.1
  have JD := List.nodup_append'.mp JM.2
  have hA (x : Nat) (hx : x∈A) : x∈w ∧ x≠M ∧ x≠d ∧ x≠c :=
    ⟨by simp [hW,hx],fun r => J.2.2 hx (by simp [r]),
      fun r => J.2.2 hx (by simp [r]),fun r => J.2.2 hx (by simp [r,hc])⟩
  have hB (x : Nat) (hx : x∈B) : x∈w ∧ x≠M ∧ x≠d ∧ x≠u :=
    ⟨by simp [hW,hx],fun r => JM.1 (by simpa [r] using List.mem_append_left [d] hx),
      fun r => JD.2.2 hx (by simp [r]),fun r => J.2.2 huA (by simp [← r,hx])⟩
  have Hb (x : Nat) (hx : x∈B) : x ≤ c := by
    obtain ⟨hM,hn,hd',hu'⟩ := hB x hx
    rcases hu with ⟨eu,ed⟩ | ⟨eu,ed⟩
    · exact top_five_fourth_bound hT hM hn (eu ▸ hu') (ed ▸ hd')
    · exact top_five_fourth_bound hT hM hn (ed ▸ hd') (eu ▸ hu')
  have Ha (x : Nat) (hx : x∈A) : x ≤ u := by
    obtain ⟨hM,hn,hd',_⟩ := hA x hx
    rcases hu with ⟨eu,_⟩ | ⟨eu,ed⟩
    · rw [eu]
      exact top_four_second_bound P₄ hM hn
    · rw [eu]
      by_cases hb : x=b
      · omega
      exact le_trans (top_five_fourth_bound hT hM hn (ed ▸ hd') hb) cb.le
  refine ⟨A,B,M,d,u,c,hW,hT.caps,fun x hx => le_trans (Hb x hx) hd.le,
    huA,hc,Ha,Hb,huc,Or.inr ⟨e,omitKey_mem.mpr ⟨he,by omega⟩,?_⟩⟩
  intro x hx
  have Hd : x ∈ w ∧ x≠M ∧ x≠d ∧ x≠u ∧ x≠c := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h,hU⟩ := omitKey_mem.mp hx
      obtain ⟨hM,hn,hd',hc'⟩ := hA x h
      exact ⟨hM,hn,hd',hU,hc'⟩
    · obtain ⟨h,hC⟩ := omitKey_mem.mp hx
      obtain ⟨hM,hn,hd',hu'⟩ := hB x h
      exact ⟨hM,hn,hd',hu',hC⟩
  obtain ⟨hxW,hM,hd',hu',hc'⟩ := Hd
  by_cases hE : x=e
  · omega
  apply (hT.lt_of_not_mem hxW _ (by simp)).le
  rcases hu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hM,hd',hu',hc',hE]

#print axioms doubleCapsShape_of_ranked
end KiwiLean.Wave56_7
