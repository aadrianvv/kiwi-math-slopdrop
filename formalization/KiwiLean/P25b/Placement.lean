import KiwiLean.P25b.SeparateRows
import KiwiLean.P25b.FiveRows

/-! R408 §5. A partial placement extends to another singleton on at
least one side. The two possible violations are tested using one
finite collection of hole entries and one later reference row. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

variable {α : Type*} {G H : GroupOn α} {S : Set α} {d : α → α} {L P W : Finset α}
    {x : α}

theorem normal_guard [DecidableEq α] (norm : NormalIn H (guard G L)) :
    NormalIn (guard H {x}) (guard G (insert x L)) := by
  intro g hg f hf
  have fix : g x = x := hg.2 x (mem_insert_self ..)
  refine ⟨norm g ⟨hg.1,fun z hz => hg.2 z (mem_insert_of_mem hz)⟩ f hf.1,?_⟩
  intro y hy
  rw [mem_singleton.mp hy]
  change g (f (g.symm x)) = x
  rw [show g.symm x = x from g.symm_apply_eq.mpr fix.symm,hf.2 _ (mem_singleton_self _),fix]

namespace Pulse
variable [Infinite α] (p : Pulse G H S L P d)
include p

omit p in
private theorem indices (ol : Oligo H Set.univ) (laws : TupleLaws G)
    (o : ∀ n, Finite (TupleOrbits G α n)) (W : Finset α) :
    ∃ (a i j k l : ℕ) (g : Equiv.Perm α), a < i ∧ i < j ∧ j < k ∧ k < l ∧
      g ∈ guard H P ∧ (∀ z ∈ W, g (d^[k-i] z) = d^[k-j] z) ∧
      (∀ z ∈ W, g (d^[l-i] z) = d^[l-j] z) ∧
      ∀ y, let R (n : ℕ) (z : W) := d^[n] z.val
           Holds G y (R a) (R i) (R j) (R l) ∨ Holds G y (R j) (R k) (R i) (R l) := by
  classical
  let R (n : ℕ) (z : W) := d^[n] z.val
  let s := orbit (guard H P) Set.univ (Bool × W)
  let : Finite (Quotient s) := (ol.guard P (by simp)).finite _
  let : Fintype (Quotient s) := Fintype.ofFinite _
  let m := Fintype.card (Quotient s)
  obtain ⟨e,good⟩ := five_rows laws o R (m+4)
  let a : Fin (m+4) := ⟨0,by omega⟩
  let k : Fin (m+4) := ⟨m+2,by omega⟩
  let l : Fin (m+4) := ⟨m+3,by omega⟩
  let I (u : Fin (m+1)) : Fin (m+4) := ⟨u.val+1,by omega⟩
  let C (u : Fin (m+1)) := Quotient.mk s (fun z =>
    ⟨R ((if z.1 then e k else e l) - e (I u)) z.2,Set.mem_univ _⟩)
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt C
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have pick : ∃ u v : Fin (m+1), u < v ∧ C u = C v :=
    (lt_or_gt_of_ne ne).elim (fun h => ⟨_,_,h,eq⟩) (fun h => ⟨_,_,h,eq.symm⟩)
  obtain ⟨i,j,ij,same⟩ := pick
  have ai : a < I i := by change 0 < i.val + 1; omega
  have lt : I i < I j := by simpa [I] using ij
  have jk : I j < k := by simp [I,k]; omega
  have kl : k < l := by simp [k,l]
  obtain ⟨g,hg,b⟩ := Quotient.exact same
  exact ⟨_,_,_,_,_,g,e.strictMono ai,e.strictMono lt,e.strictMono jk,e.strictMono kl,hg,
    fun z hz => b (true,⟨z,hz⟩),fun z hz => b (false,⟨z,hz⟩),good ai lt jk kl⟩

theorem extend [DecidableEq α] (ol : Oligo H Set.univ) (laws : TupleLaws G)
    (o : ∀ n, Finite (TupleOrbits G α n)) (norm : NormalIn H (guard G L))
    (xs : x ∈ S) (flow : Flow G (guard H {x}) S d) :
    (∃ h ∈ H, (∀ z ∈ P, h z = d z) ∧ h x = d x) ∨
    (∃ h ∈ H, (∀ z ∈ P, h z = d z) ∧ h x = x) := by
  let W := insert x (L ∪ P)
  have xw : x ∈ W := mem_insert_self ..
  have lw : L ⊆ W := fun _ hz => mem_insert_of_mem (mem_union_left _ hz)
  have pw : P ⊆ W := fun _ hz => mem_insert_of_mem (mem_union_right _ hz)
  have ws : (W : Set α) ⊆ S := by
    rw [show W = insert x (L ∪ P) from rfl,coe_insert,coe_union]
    exact Set.insert_subset xs (Set.union_subset p.ls p.ps)
  obtain ⟨a,i,j,k,l,g,ai,ij,jk,kl,hg,hk,hl,test⟩ := indices (P := P) (d := d) ol laws o W
  obtain ⟨f,hf,fa,fi,fp,fk,fl⟩ := p.separate ws ai ij jk kl hg hk hl
  have fh (h : Equiv.Perm α) (hh : h ∈ G) : f⁻¹*h*f ∈ G :=
    G.mul_mem (G.mul_mem (G.inv_mem hf) hh) hf
  rcases test (f (d^[i] x)) with ⟨h,hh,b,c,u,v⟩|⟨h,hh,b,c,u,v⟩
  · have flow' : Flow G H S d :=
      ⟨flow.moves,flow.stable,flow.step.weaken (fun _ z => z.1)⟩
    have acts : ∃ q ∈ H, ∀ z ∈ insert x P, q z = d z := by
      apply flow'.shifted (i := i) norm ai (ij.trans (jk.trans kl))
        (ij.trans (jk.trans kl)) p.ls (by rw [coe_insert]; exact Set.insert_subset xs p.ps)
        (fh h hh)
      · intro z hz
        change f.symm (h (f _)) = _
        rw [f.symm_apply_eq,fa z hz,fi z hz]
        exact c ⟨z,lw hz⟩
      · intro z hz
        change f.symm (h (f _)) = _
        rw [f.symm_apply_eq]
        rcases mem_insert.mp hz with rfl|a
        · exact b
        rw [fp _ a]
        exact u ⟨z,pw a⟩
      · intro z hz
        have zw : z ∈ W := (mem_insert.mp hz).elim (fun e => e.symm ▸ xw) (fun h => pw h)
        change f.symm (h (f _)) = _
        rw [f.symm_apply_eq,fl _ zw]
        exact v ⟨z,zw⟩
    obtain ⟨q,hq,dq⟩ := acts
    exact .inl ⟨q,hq,fun z hz => dq z (mem_insert_of_mem hz),dq x (mem_insert_self ..)⟩
  have acts : ∃ q ∈ guard H {x}, ∀ z ∈ P, q z = d z := by
    apply flow.shifted (i := i) (normal_guard norm) (ij.trans jk) kl
      (ij.trans (jk.trans kl)) (by rw [coe_insert]; exact Set.insert_subset xs p.ls)
      p.ps (fh h⁻¹ (G.inv_mem hh))
    · intro z hz
      change f.symm (h.symm (f _)) = _
      rw [f.symm_apply_eq,h.symm_apply_eq,eq_comm]
      rcases mem_insert.mp hz with rfl|a
      · exact b
      rw [fi _ a]
      exact u ⟨z,lw a⟩
    · intro z hz
      change f.symm (h.symm (f _)) = _
      rw [f.symm_apply_eq,h.symm_apply_eq,fk _ (pw hz),fp z hz]
      exact (c ⟨z,pw hz⟩).symm
    · intro z hz
      change f.symm (h.symm (f _)) = _
      rw [f.symm_apply_eq,h.symm_apply_eq,fl _ (pw hz)]
      exact (v ⟨z,pw hz⟩).symm
  obtain ⟨q,hq,dq⟩ := acts
  exact .inr ⟨q,hq.1,dq,hq.2 x (mem_singleton_self _)⟩

end Pulse
#print axioms Pulse.extend
end KiwiLean.P25b
