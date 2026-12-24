import KiwiLean.R007.MarkedPartCount
/-! Partitions with at most K distinct parts admit a length-K
encoding by size/multiplicity pairs. Both coordinates are at most
the partitioned integer, and (0,0) is an unambiguous filler. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open Finset
theorem card_le_mass (s:Multiset ℕ) (H:∀ a∈s, 0<a):s.card≤s.sum:=by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have J:=ih (fun b hb=>H b (Multiset.mem_cons_of_mem hb))
    have K:=H a (Multiset.mem_cons_self _ _)
    simp only [Multiset.card_cons,Multiset.sum_cons]
    omega

theorem count_bound {n:ℕ} (p:Nat.Partition n) (a:ℕ):p.parts.count a≤n:=
  (Multiset.count_le_card a p.parts).trans ((card_le_mass _ (fun _ h=>p.parts_pos h)).trans_eq p.parts_sum)

abbrev Letter (n:ℕ):=Fin (n+1)×Fin (n+1)
def token {n K:ℕ} (p:Poor n K) (j:Fin K):Letter n:=by
  classical
  let e:=(Fintype.equivFin (↑(support p.val))).symm
  if h:j.val < Fintype.card (↑(support p.val)) then
    let a:=e ⟨j.val,h⟩
    have H:a.val∈p.val.parts:=Multiset.mem_toFinset.mp a.property
    exact (⟨a.val,Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts H)⟩,
      ⟨p.val.parts.count a.val,Nat.lt_succ_of_le (count_bound _ _)⟩)
  else exact (0,0)

theorem token_count {n K:ℕ} (p:Poor n K) (j:Fin K):
    (token p j).2.val=p.val.parts.count (token p j).1.val:=by
  classical
  by_cases h:j.val < Fintype.card (↑(support p.val))
  · simp only [token,dite_eq_left h]
  · simp only [token,dite_eq_right h]
    change 0=p.val.parts.count 0
    exact (Multiset.count_eq_zero.mpr fun H=>(lt_irrefl (0:ℕ)) (p.val.parts_pos H)).symm

theorem token_reads {n K:ℕ} (p:Poor n K) {a:ℕ} (h:a∈p.val.parts):
    ∃j:Fin K,(token p j).1.val=a:=by
  classical
  let b:↥(support p.val):=⟨a,Multiset.mem_toFinset.mpr h⟩
  let e:=Fintype.equivFin (↑(support p.val))
  let t:=e b
  have ht:t.val<K:=t.isLt.trans_le (by simpa only [Fintype.card_coe] using p.property)
  let j:Fin K:=⟨t.val,ht⟩
  refine ⟨j,?_⟩
  simp only [token,dite_eq_left (show j.val<Fintype.card (↑(support p.val)) from t.isLt)]
  exact congrArg Subtype.val (e.symm_apply_apply b)

theorem token_injective (n K:ℕ):Function.Injective (@token n K):=by
  intro p q eq
  apply Subtype.ext;apply Nat.Partition.ext;apply Multiset.ext.mpr;intro a
  by_cases hp:a∈p.val.parts
  · obtain ⟨j,hj⟩:=token_reads p hp
    have E:=congrFun eq j
    rw [←hj,←token_count, E, token_count]
  · by_cases hq:a∈q.val.parts
    · obtain ⟨j,hj⟩:=token_reads q hq
      have E:=congrFun eq j
      rw [←hj,←token_count,←E,token_count]
    · simp [Multiset.count_eq_zero.mpr hp,Multiset.count_eq_zero.mpr hq]

theorem sparse_count (n K:ℕ):Nat.card (Poor n K)≤(n+1)^(2*K) :=by
  classical
  have H:=Nat.card_le_card_of_injective _ (token_injective n K)
  simpa only [Letter,Nat.card_fun,Nat.card_fin,Nat.card_prod,←sq,←pow_mul] using H
#print axioms sparse_count
end KiwiLean.R007.PartitionSmooth
