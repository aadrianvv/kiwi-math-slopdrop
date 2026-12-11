import KiwiLean.WestDiagonal.WestBefore

namespace KiwiLean.Wave56_7

theorem beforeKey_append_left {u v : List Nat} {a b : Nat}
    (hN : (u++v).Nodup) (ha : a∈u) (hb : b∈u) :
    BeforeKey (u++v) a b ↔ BeforeKey u a b := by
  rw [beforeKey_iff_idxOf_lt hN (List.mem_append_left _ ha) (List.mem_append_left _ hb),
    beforeKey_iff_idxOf_lt (List.nodup_append'.mp hN).1 ha hb,
    List.idxOf_append_of_mem ha,List.idxOf_append_of_mem hb]

theorem beforeKey_append_right {u v : List Nat} {a b : Nat}
    (hN : (u++v).Nodup) (ha : a∈v) (hb : b∈v) :
    BeforeKey (u++v) a b ↔ BeforeKey v a b := by
  obtain ⟨_,hV,hd⟩ := List.nodup_append'.mp hN
  rw [beforeKey_iff_idxOf_lt hN (List.mem_append_right _ ha) (List.mem_append_right _ hb),
    beforeKey_iff_idxOf_lt hV ha hb,List.idxOf_append_of_notMem (fun h => hd h ha),
    List.idxOf_append_of_notMem (fun h => hd h hb)]
  omega

theorem beforeKey_after_split {w u v : List Nat} {a b : Nat}
    (hN : w.Nodup) (hW : w=u++a::v) :
    BeforeKey w a b ↔ b∈v := by
  constructor
  · rintro ⟨U,V,hW',hb⟩
    have HN := List.nodup_append'.mp (hW ▸ hN)
    have hU : a∉u := fun h => HN.2.2 h (by simp)
    have hV : a∉v := (List.nodup_cons.mp HN.2.1).1
    obtain ⟨_,_,rfl⟩ := (List.append_cons_inj_of_notMem hU hV).mp (hW.symm.trans hW')
    exact hb
  · exact fun hb => ⟨u,v,hW,hb⟩

theorem beforeKey_triple {w : List Nat} {a b c : Nat}
    (hN : w.Nodup) (h₁ : BeforeKey w a b) (h₂ : BeforeKey w b c) :
    ∃ U V W, w=U++a::(V++b::W) ∧ c∈W := by
  obtain ⟨U,V,hW,hb⟩ := h₁
  have hCw : c∈w := by
    obtain ⟨L,R,e,h⟩ := h₂
    rw [e]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hBw : b∈w := by
    rw [hW]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  have E := beforeKey_iff_idxOf_lt hN hBw hCw
  have hC : c∈a::V := by
    have hN' := List.nodup_append'.mp (hW ▸ hN)
    have hB : b∉U := fun h => hN'.2.2 h (List.mem_cons_of_mem _ hb)
    by_contra hn
    have hCU : c∈U := ((List.mem_append.mp (hW ▸ hCw))).resolve_right hn
    have H := E.mp h₂
    rw [hW,List.idxOf_append_of_notMem hB,List.idxOf_append_of_mem hCU] at H
    have := List.idxOf_lt_length_of_mem hCU
    omega
  have hV : BeforeKey (a::V) b c := (beforeKey_append_right (hW ▸ hN)
    (List.mem_cons_of_mem _ hb) hC).mp (hW ▸ h₂)
  have hba : a≠b := fun e => (List.nodup_cons.mp (List.nodup_append'.mp (hW ▸ hN)).2.1).1 (e.symm ▸ hb)
  obtain ⟨V',W,hv,hc⟩ := (before_cons_ne_left hba).mp hV
  exact ⟨U,V',W,hW.trans (congrArg (fun z => U++a::z) hv),hc⟩

#print axioms beforeKey_triple
end KiwiLean.Wave56_7
