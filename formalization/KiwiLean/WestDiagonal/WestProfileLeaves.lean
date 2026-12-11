import KiwiLean.WestDiagonal.WestProfileLift
import Mathlib.Data.Finset.Card

namespace KiwiLean.Wave56_7

def profileLeafStates (o : List Nat) (p : Array (Option Nat)) : Nat → List (Array (Option Nat))
  | 0 => []
  | k+1 =>
    match profileBad o p with
    | .ok true => [p]
    | .ok false => []
    | .error i => (List.range 4).flatMap (fun j => profileLeafStates o (p.set! i (some j)) k)

theorem profileLeafStates_weights (o : List Nat) (p : Array (Option Nat)) (k : Nat) :
    (profileLeafStates o p k).map (profileWeight o) = profileLeaves o p k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    cases h : profileBad o p with
    | ok b => cases b <;> simp [profileLeafStates,profileLeaves,h]
    | error i => simp [profileLeafStates,profileLeaves,h,List.map_flatMap,ih]

theorem profileLeafStates_extends {o : List Nat} {p q : Array (Option Nat)} {k : Nat}
    (h : q∈profileLeafStates o p k) : ProfileRefines p q ∧ profileBad o q = .ok true := by
  induction k generalizing p with
  | zero => simp [profileLeafStates] at h
  | succ k ih =>
    cases hp : profileBad o p with
    | ok b =>
      cases b
      · simp [profileLeafStates,hp] at h
      · simp [profileLeafStates,hp] at h
        subst q
        exact ⟨ProfileRefines.refl p,hp⟩
    | error i =>
      simp only [profileLeafStates,hp,List.mem_flatMap] at h
      obtain ⟨j,_,hj⟩ := h
      obtain ⟨href,hq⟩ := ih hj
      exact ⟨(profileSet_refines (profileBad_error_none hp)).trans href,hq⟩

def profileRemaining (p : Array (Option Nat)) : Finset Nat :=
  (Finset.range 9).filter (fun j => p[j]?.join=none)

theorem profileRemaining_set {p : Array (Option Nat)} {i j : Nat}
    (hi : i < p.size) :
    profileRemaining (p.set! i (some j)) = (profileRemaining p).erase i := by
  ext x
  rw [profileRemaining,profileRemaining,Finset.mem_erase,Finset.mem_filter,Finset.mem_filter]
  by_cases H : i=x
  · subst x
    simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hi]
  · simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne H,Ne.symm H]

theorem profileLeafStates_unique {o : List Nat} {p G : Array (Option Nat)} {k : Nat}
    (hpSize : p.size=9) (hGSize : G.size=9)
    (hGVals : ∀ (i x : Nat), G[i]?.join=some x → x<4)
    (hp : ProfileRefines p G) (hG : profileBad o G=.ok true)
    (hFuel : (profileRemaining p).card < k) :
    ∃! q : Array (Option Nat), q∈profileLeafStates o p k ∧ ProfileRefines q G := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    cases h : profileBad o p with
    | ok b =>
      have E := profileBad_refines hp h
      rw [hG] at E
      have hb : b=true := (Except.ok.inj E).symm
      subst b
      refine ⟨p,⟨by simp [profileLeafStates,h],hp⟩,?_⟩
      intro q hq
      simpa [profileLeafStates,h] using hq.1
    | error i =>
      obtain ⟨x,hx⟩ := profileBad_error_has_of_refines hp h hG
      have hN : p[i]?.join=none := profileBad_error_none h
      have hi : i<9 := by
        by_contra! hi
        have hno : G[i]? = none := by simp [hGSize,hi]
        simp [hno] at hx
      have hpi : i<p.size := by simp [hpSize,hi]
      have hXi : x<4 := hGVals _ _ hx
      have hI : i∈profileRemaining p := by simp [profileRemaining,hi,hN]
      have hk : (profileRemaining (p.set! i (some x))).card < k := by
        rw [profileRemaining_set hpi,Finset.card_erase_of_mem hI]
        have := Finset.card_pos.mpr ⟨i,hI⟩
        omega
      obtain ⟨q,hq,hu⟩ := ih (p:=p.set! i (some x)) (by simp [hpSize])
        (profileSet_refines_of_value hp hx) hk
      refine ⟨q,⟨?_,hq.2⟩,?_⟩
      · simp only [profileLeafStates,h,List.mem_flatMap,List.mem_range]
        exact ⟨x,hXi,hq.1⟩
      · intro w hw
        obtain ⟨hm,href⟩ := hw
        simp only [profileLeafStates,h,List.mem_flatMap,List.mem_range] at hm
        obtain ⟨j,_,hw⟩ := hm
        have R := (profileLeafStates_extends hw).1.trans href
        have E : (p.set! i (some j))[i]?.join=some j := by
          simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hpi]
        have H := R _ _ E
        have hJ : j=x := Option.some.inj (H.symm.trans hx)
        subst j
        exact hu w ⟨hw,href⟩

theorem profileLeafStates_size {o : List Nat} {p q : Array (Option Nat)} {k : Nat}
    (h : q∈profileLeafStates o p k) : q.size = p.size := by
  induction k generalizing p with
  | zero => simp [profileLeafStates] at h
  | succ k ih =>
    cases hp : profileBad o p with
    | ok b =>
      cases b
      · simp [profileLeafStates,hp] at h
      · simp [profileLeafStates,hp] at h
        rw [h]
    | error i =>
      simp only [profileLeafStates,hp,List.mem_flatMap] at h
      obtain ⟨j,_,hj⟩ := h
      simpa using ih hj

theorem profileLeafStates_nodup (o : List Nat) (p : Array (Option Nat)) (k : Nat) :
    (profileLeafStates o p k).Nodup := by
  induction k generalizing p with
  | zero => simp [profileLeafStates]
  | succ k ih =>
    cases hp : profileBad o p with
    | ok b => cases b <;> simp [profileLeafStates,hp]
    | error i =>
      simp only [profileLeafStates,hp,List.nodup_flatMap]
      refine ⟨fun j _ => ih _,?_⟩
      refine List.Pairwise.imp (R:=fun j k : Nat => j≠k) ?_ (List.nodup_range (n:=4))
      intro a b hn q ha hb
      obtain ⟨hqa,hA⟩ := profileLeafStates_extends ha
      obtain ⟨hqb,_⟩ := profileLeafStates_extends hb
      have hR := (profileSet_refines (profileBad_error_none hp)).trans hqa
      obtain ⟨j,hj⟩ := profileBad_error_has_of_refines hR hp hA
      have hi : i<p.size := by
        have E : q.size=p.size := by simpa using profileLeafStates_size ha
        by_contra! h
        have no : q[i]? = none := by simp [E,h]
        simp [no] at hj
      have E (j : Nat) : (p.set! i (some j))[i]?.join=some j := by
        simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hi]
      exact hn (Option.some.inj ((hqa i a (E a)).symm.trans (hqb i b (E b))))

#print axioms profileLeafStates_nodup
#print axioms profileLeafStates_unique
end KiwiLean.Wave56_7
