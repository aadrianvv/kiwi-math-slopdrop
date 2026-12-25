import KiwiLean.S0047.EnlargedTenPairTable
import KiwiLean.S0047.EnlargedTenDepthThreeActual

/-! Exact clipped capacities for the leading active slots.
Any intermediate height can be lowered to the pivot when the cut
sees its entire remainder, and raised to seven otherwise. -/
namespace KiwiLean.S0047.TenWide.PairCuts
open ShortTail Greedy Adaptive TwelveResidual

private theorem estimates {h : ℕ} (hp : 4 ≤ h) (t : ℕ) :
    ∀ (ps ys : List ℕ), ps.length = ys.length →
      (∀ i ∈ ps, h ≤ i ∧ i ≤ 7) → (∀ i ∈ ys, 3 ≤ i ∧ i ≤ 4) →
      ∀ (l : List ℕ) (M : ℕ), (∀ i ∈ l, i ≤ h) → M ≤ ps.sum+l.sum →
      clipped h t ys M ≤ (((remain ps ys)++l).map (min t)).sum
  | [],[],_,_,_,l,M,cap,mass => by
    exact Third.clip_le l (by omega : 0 < h) cap (by simpa using mass)
  | [],_::_,len,_,_,_,_,_,_ => by simp at len
  | _::_,[],len,_,_,_,_,_,_ => by simp at len
  | x::ps,y::ys,len,U,V,l,M,cap,mass => by
    obtain ⟨xl,xu⟩ := U x (by simp)
    obtain ⟨yl,yu⟩ := V y (by simp)
    have E := estimates hp t ps ys (by simpa using len)
      (fun i hi => U _ (by simp [hi])) (fun i hi => V _ (by simp [hi]))
    rw [List.sum_cons] at mass
    rw [clipped,remain,List.cons_append,List.map_cons,List.sum_cons]
    by_cases small : x-y ≤ t
    · apply (min_le_left _ _).trans
      have C := E ((x-h)::l) (M-h)
        (by intro i hi;rcases List.mem_cons.mp hi with rfl|e;omega;exact cap _ e)
        (by rw [List.sum_cons];omega)
      simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at C ⊢
      omega
    · apply (min_le_right _ _).trans
      exact Nat.add_le_add (by omega) (E l (M-7) cap (by omega))

private theorem padded (l : List ℕ) (t : ℕ) : ∀ (ps ys : List ℕ), ps.length = ys.length →
    (∀ i ∈ ps, 4 ≤ i ∧ i ≤ 7) → (∀ i ∈ ys, 3 ≤ i ∧ i ≤ 4) →
    let Y := ys++List.replicate l.length 0
    Fits Y ((ps++l).map (min 4)) ∧ remain (ps++l) Y = remain ps ys++l ∧
      waste (ps++l) Y t ≤ (4-t)*ys.length
  | [],[],_,_,_ => by
    obtain ⟨F,R⟩ := Third.zero_tail l
    refine ⟨F,R,?_⟩
    change waste l (List.replicate l.length 0) t ≤ (4-t)*0
    clear F R
    induction l with
    | nil => simp [waste]
    | cons x l ih => simpa [List.replicate_succ,waste,cell] using ih
  | [],_::_,len,_,_ => by simp at len
  | _::_,[],len,_,_ => by simp at len
  | x::ps,y::ys,len,U,V => by
    obtain ⟨xl,xu⟩ := U x (by simp)
    obtain ⟨yl,yu⟩ := V y (by simp)
    obtain ⟨F,R,W⟩ := padded l t ps ys (by simpa using len)
      (fun i hi => U _ (by simp [hi])) (fun i hi => V _ (by simp [hi]))
    simp only [List.cons_append,List.map_cons,remain,R,waste,List.length_cons,Nat.mul_succ]
    exact ⟨.cons (by omega) F,trivial,by unfold cell;split <;> omega⟩

theorem tall {r h : ℕ} (rp : 11 ≤ r) (ru : r ≤ 17) (hp : 4 ≤ h) (hu : h ≤ 7)
    (ps l : List ℕ) (len : ps.length = (loads r).length)
    (head : ∀ i ∈ ps, h ≤ i ∧ i ≤ 7) (cap : ∀ i ∈ l, i ≤ h)
    (mass : 42-r%2*7 ≤ ps.sum+l.sum) : Data (ps++l) r := by
  obtain ⟨M,L,U,P,_⟩ := load_bounds rp ru
  have B : ∀ i ∈ ps, 4 ≤ i ∧ i ≤ 7 := fun i hi => ⟨hp.trans (head i hi).1,(head i hi).2⟩
  obtain ⟨F,R,_⟩ := padded l 0 ps (loads r) len B U
  refine ⟨_,F,by simp [M],F.bounded (by intro i hi;obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi;exact min_le_left _ _),?_,?_⟩
  · refine P.imp_right fun p j jp ju => ?_
    simpa only [List.count_append,List.count_replicate,beq_iff_eq,
      show 0 ≠ j by omega,ite_false,Nat.add_zero] using p j jp ju
  intro t ht
  have T := tables ⟨r-11,by omega⟩ ⟨t,by omega⟩
  simp only [Nat.sub_add_cancel rp] at T
  refine ⟨?_,?_⟩
  · exact (Nat.add_le_add
      ((padded l t ps (loads r) len B U).2.2.trans (Nat.mul_le_mul_left _ L)) (le_refl _)).trans T.1
  · have K := T.2.1 ⟨h-4,by omega⟩
    simp only [Nat.sub_add_cancel hp] at K
    rw [R]
    exact K.trans (Nat.add_le_add (le_refl _) (estimates hp t ps (loads r) len head U l _ cap mass))

#print axioms tall
end KiwiLean.S0047.TenWide.PairCuts
