import KiwiLean.S0047.EnlargedTenSixTable

/-! Lifting the clipped table to true short loads. The table counts
the first two active heights separately so that the second bounds
all three remaining ones. -/
namespace KiwiLean.S0047.TenWide.Six
open Adaptive ShortTail Greedy TwelveResidual

def Ready (r q : ℕ) (top : List ℕ) (M : ℕ) :=
  ∀ t, t ≤ 8 →
    need r t ≤ (top.map (min t)).sum + Third.clip 5 t (M-r) ∧
    ∀ h m, 4 ≤ h → h ≤ 8 → h ≤ m → m ≤ q →
      need r t ≤ (top.map (min t)).sum + step r q h m t M

theorem ready {r q M a b c d A B C D x y z w : ℕ}
    (T : Test r q [a,b,c,d] [A,B,C,D])
    (hx : a ≤ x ∧ x ≤ A) (hy : b ≤ y ∧ y ≤ B)
    (hz : c ≤ z ∧ z ≤ C) (hw : d ≤ w ∧ w ≤ D)
    (mass : [x,y,z,w].sum+M = 50+r) :
    Ready r q [x,y,z,w] M := by
  let lo := [a,b,c,d]
  let hi := [A,B,C,D]
  let top := [x,y,z,w]
  have low : lo.sum ≤ top.sum := by simp only [lo,top,List.sum_cons,List.sum_nil];omega
  have high : top.sum ≤ hi.sum := by simp only [hi,top,List.sum_cons,List.sum_nil];omega
  have eq : 50+r-top.sum = M := by unfold top;omega
  intro t ht
  have L : topBound lo hi top.sum t ≤ (top.map (min t)).sum := by
    simp only [lo,hi,top,topBound,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have X : min t a ≤ min t x ∧ x ≤ min t x+(A-t) := by omega
    have Y : min t b ≤ min t y ∧ y ≤ min t y+(B-t) := by omega
    have Z : min t c ≤ min t z ∧ z ≤ min t z+(C-t) := by omega
    have W : min t d ≤ min t w ∧ w ≤ min t w+(D-t) := by omega
    apply max_le
    · omega -splitMinMax -splitNatSub
    · rw [Nat.sub_le_iff_le_add];omega -splitMinMax -splitNatSub
  change Test r q lo hi at T
  have R' := T ⟨top.sum-lo.sum,by omega⟩ ⟨t,by omega⟩
  simp only [Nat.sub_add_cancel low,eq] at R'
  refine ⟨R'.1.trans (Nat.add_le_add_right L _),?_⟩
  intro h m hp hu hm mq
  have I := R'.2 ⟨h-4,by omega⟩ ⟨m-4,by omega⟩ (by simp only;omega)
  simp only [Nat.sub_add_cancel hp,Nat.sub_add_cancel (hp.trans hm)] at I
  exact I.trans (Nat.add_le_add_right L _)

private theorem estimates {h q : ℕ} (hp : 4 ≤ h) (qu : q ≤ 9) (t : ℕ) :
    ∀ (ps ys : List ℕ), ps.length = ys.length →
      (∀ i ∈ ps, h ≤ i ∧ i ≤ q) → (∀ i ∈ ys, i ≤ 4) →
      ∀ (l : List ℕ) (M : ℕ), (∀ i ∈ l, i ≤ h) → M ≤ ps.sum+l.sum →
      clipped q h t ys M ≤ (((remain ps ys)++l).map (min t)).sum
  | [],[],_,_,_,l,M,cap,mass => by
    exact Third.clip_le l (by omega : 0 < h) cap (by simpa using mass)
  | [],_::_,len,_,_,_,_,_,_ => by simp at len
  | _::_,[],len,_,_,_,_,_,_ => by simp at len
  | x::ps,y::ys,len,U,V,l,M,cap,mass => by
    obtain ⟨xl,xu⟩ := U x (by simp)
    have yu := V y (by simp)
    have E := estimates hp qu t ps ys (by simpa using len)
      (fun i hi => U _ (by simp [hi])) (fun i hi => V _ (by simp [hi]))
    rw [List.sum_cons] at mass
    rw [clipped,remain,List.cons_append,List.map_cons,List.sum_cons]
    by_cases small : x-y ≤ t ∧ x < q
    · apply (min_le_left _ _).trans
      have C := E ((x-h)::l) (M-h)
        (by intro i hi;rcases List.mem_cons.mp hi with rfl|e;omega;exact cap _ e)
        (by rw [List.sum_cons];omega)
      simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at C ⊢
      omega
    · apply (min_le_right _ _).trans
      exact Nat.add_le_add (by omega) (E l (M-q) cap (by omega))

theorem step_bound {r q h m x : ℕ}
    (hp : 4 ≤ h) (hm : h ≤ m) (mx : m ≤ x) (xq : x ≤ q) (qu : q ≤ 9)
    (ps l : List ℕ) (len : ps.length = 3)
    (head : ∀ i ∈ ps, h ≤ i ∧ i ≤ m) (cap : ∀ i ∈ l, i ≤ h)
    (t M : ℕ) (mass : M ≤ x+m+ps.sum+l.sum) :
    step r q h m t M ≤ (((remain (x::m::ps) (loads r))++l).map (min t)).sum := by
  let Y := (loads r).drop 2
  have cons : loads r = 4::4::Y := by unfold Y loads;split <;> rfl
  have n : ps.length = Y.length := by rw [len];unfold Y loads;split <;> rfl
  have b : ∀ i ∈ Y, i ≤ 4 := by unfold Y loads;split <;> decide
  have E := estimates hp (by omega : m ≤ 9) t ps Y n head b
  conv_rhs => rw [cons]
  simp only [remain,List.cons_append,List.map_cons,List.sum_cons]
  unfold step
  by_cases small : x-4 ≤ t ∧ x < q
  · apply (min_le_left _ _).trans
    have C := E ((x-m)::l) (M-m-m)
      (by intro i hi;rcases List.mem_cons.mp hi with rfl|e;omega;exact cap _ e)
      (by rw [List.sum_cons];omega)
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at C ⊢
    unfold Y at C ⊢
    omega
  · apply (min_le_right _ _).trans
    rw [Nat.add_assoc]
    exact Nat.add_le_add (by omega) (Nat.add_le_add (le_refl _) (E l (M-q-m) cap (by omega)))

#print axioms ready
#print axioms step_bound
end KiwiLean.S0047.TenWide.Six
