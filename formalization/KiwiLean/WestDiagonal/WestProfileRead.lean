import KiwiLean.WestDiagonal.WestProfileClassifier

namespace KiwiLean.Wave56_7

theorem profileTail_full (g : Array (Option Nat)) (sizes : Nat → Nat)
    (lim t : Nat) (hl : lim≤2) (js : List Nat)
    (h : ∀ j ∈ js, g[j]?.join=some (min (sizes j) 3)) :
    ∃ r, profileTail g lim t js=.ok r ∧
      (if t+(js.map sizes).sum ≤ lim then r=t+(js.map sizes).sum else lim<r) := by
  induction js generalizing t with
  | nil => exact ⟨t,rfl,by simp⟩
  | cons j js ih =>
    have H := h j (by simp)
    have hJ : ∀ i ∈ js, g[i]?.join=some (min (sizes i) 3) := fun i hi => h i (by simp [hi])
    have hg : profileGap g j=.ok (min (sizes j) 3) := by simp [profileGap,H]
    by_cases Ht : lim<t
    · refine ⟨t,by simp [profileTail,Ht],?_⟩
      simp only [List.map_cons,List.sum_cons]
      rw [ite_eq_right (by omega)]
      exact Ht
    · obtain ⟨r,hr,hR⟩ := ih (t+min (sizes j) 3) hJ
      refine ⟨r,?_ ,?_⟩
      · simp only [profileTail,Ht,ite_false,hg]
        exact hr
      · simp only [List.map_cons,List.sum_cons]
        by_cases HJ : sizes j≤3
        · simpa [min_eq_left HJ,Nat.add_assoc] using hR
        · have H' : min (sizes j) 3 = 3 := by omega
          rw [H',ite_eq_right (by omega)] at hR
          rw [ite_eq_right (by omega)]
          exact hR

/-- The order read by the profile algorithm, starting at the right
end of the eligible prefix. Zero denotes any unmarked key. -/
def profileBackwardWord (o : List Nat) (sizes : Nat → Nat) (b : Nat) :
    List Nat → List Nat
  | [] => []
  | j::js =>
    (List.replicate (sizes j) 0) ++
      if j=0 then [] else
        let v := o[j-1]?.getD 0
        if v≤b then profileBackwardWord o sizes b js
        else v :: profileBackwardWord o sizes b js

theorem profileLast_full (o : List Nat) (g : Array (Option Nat)) (b k : Nat)
    (sizes : Nat → Nat) (js : List Nat) (hk : 1≤k) (hk' : k≤3)
    (h : ∀ j ∈ js, g[j]?.join=some (min (sizes j) 3)) :
    profileLast o g b k js = .ok ((profileBackwardWord o sizes b js)[k-1]?.getD 0) := by
  induction js generalizing k with
  | nil => rfl
  | cons j js ih =>
    have H := h j (by simp)
    have hg : profileGap g j=.ok (min (sizes j) 3) := by simp [profileGap,H]
    have hJ : ∀ i ∈ js, g[i]?.join=some (min (sizes i) 3) := fun i hi => h i (by simp [hi])
    rw [profileLast,hg]
    change (if k≤min (sizes j) 3 then .ok 0 else
        if j=0 then .ok 0 else if o[j-1]?.getD 0≤b then
          profileLast o g b (k-min (sizes j) 3) js else
          if k-min (sizes j) 3=1 then .ok (o[j-1]?.getD 0) else
            profileLast o g b (k-min (sizes j) 3-1) js) = _
    by_cases Hk : k≤sizes j
    · rw [ite_eq_left (by omega)]
      unfold profileBackwardWord
      rw [List.getElem?_append_left (by simp; omega)]
      have ht : k-1 < sizes j := by omega
      simp [List.getElem?_eq_getElem (by simpa using ht : k-1 < (List.replicate (sizes j) (0:Nat)).length)]
    · have hJ' : min (sizes j) 3 = sizes j := by omega
      rw [hJ',ite_eq_right Hk]
      unfold profileBackwardWord
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate]
      by_cases hj : j=0
      · simp [hj]
      · simp only [ite_eq_right hj]
        by_cases hv : o[j-1]?.getD 0≤b
        · rw [ite_eq_left hv,ite_eq_left hv,ih _ (by omega) (by omega) hJ]
          rw [show k-1-sizes j=k-sizes j-1 by omega]
        · rw [ite_eq_right hv,ite_eq_right hv]
          by_cases hR : k-sizes j=1
          · rw [ite_eq_left hR,show k-1-sizes j=0 by omega]
            rfl
          · rw [ite_eq_right hR,ih _ (by omega) (by omega) hJ,
                show k-1-sizes j=(k-sizes j-1-1)+1 by omega]
            rfl

#print axioms profileTail_full
#print axioms profileLast_full
end KiwiLean.Wave56_7
