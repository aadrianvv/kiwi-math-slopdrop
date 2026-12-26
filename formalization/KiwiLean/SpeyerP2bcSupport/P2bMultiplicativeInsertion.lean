module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {K : Type*} [Field K]

def ratioPathDenom : List K → K
  | [] => 1
  | [_] => 1
  | a::b::L => (1-b/a)*ratioPathDenom (b::L)

noncomputable def insertionPotential (w x : K) : K := w/(x-w)

theorem ratio_insert_first (w b : K) (hw : w≠0) :
    1/(1-b/w) = -insertionPotential w b := by
  by_cases hb : b=w
  · subst b; simp [insertionPotential,hw]
  · have hbw : b-w ≠ 0 := sub_ne_zero.mpr hb
    have hwb : w-b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
    have E : 1-b/w = (w-b)/w := by field_simp
    rw [E,one_div_div,insertionPotential]
    field_simp
    ring

theorem ratio_insert_last (a w : K) (ha : a≠0) (hne : a≠w) :
    1/(1-w/a) = 1+insertionPotential w a := by
  have H : a-w≠0 := sub_ne_zero.mpr hne
  have E : 1-w/a=(a-w)/a := by field_simp
  rw [E,one_div_div,insertionPotential]
  field_simp
  ring

theorem ratio_insert_middle (a b w : K) (ha : a≠0) (hw : w≠0)
    (h₁ : a≠w) (h₂ : b≠w) :
    (1-b/a)/((1-w/a)*(1-b/w)) =
      insertionPotential w a-insertionPotential w b := by
  have h₃ : a-w≠0 := sub_ne_zero.mpr h₁
  have h₄ : b-w≠0 := sub_ne_zero.mpr h₂
  have h₅ : w-b≠0 := sub_ne_zero.mpr h₂.symm
  have E : 1-w/a=(a-w)/a := by field_simp
  have F : 1-b/w=(w-b)/w := by field_simp
  rw [E,F,insertionPotential,insertionPotential]
  field_simp
  ring

theorem ratio_nonzero_of_distinct (a b : K) (ha : a≠0) (hne : a≠b) :
    1-b/a ≠ 0 := by
  intro h
  have E : 1-b/a = (a-b)/a := by field_simp
  rw [E,div_eq_zero_iff] at h
  exact h.elim (fun h => hne (sub_eq_zero.mp h)) ha

theorem ratioPathDenom_nonzero : ∀ L : List K, L.Nodup → (∀ v∈L, v≠0) →
    ratioPathDenom L ≠ 0
  | [],_,_ => by simp [ratioPathDenom]
  | [a],_,_ => by simp [ratioPathDenom]
  | a::b::L,h,hn => by
    have H := List.nodup_cons.mp h
    exact mul_ne_zero (ratio_nonzero_of_distinct a b (hn _ (by simp))
      (fun he=>H.1 (by simp [he]))) (ratioPathDenom_nonzero _ H.2 (fun v hv=>hn _ (by simp [hv])))

theorem insertion_ratio_tail (L : List K) (a w : K) (h : (a::L).Nodup)
    (hz : ∀ v ∈ a::L, v≠0) (hw : w∉a::L) (hw0 : w≠0) :
    (∑ k ∈ Finset.range (L.length+1), ratioPathDenom (a::L) /
      ratioPathDenom ((a::L).insertIdx (k+1) w)) = 1+insertionPotential w a := by
  induction L generalizing a with
  | nil =>
    simp only [List.length_nil,zero_add,Finset.sum_range_one, List.insertIdx_succ_cons,
      List.insertIdx_zero,ratioPathDenom,mul_one]
    exact ratio_insert_last a w (hz _ (by simp)) (fun e=> hw (by simp [e]))
  | cons b L ih =>
    have H := List.nodup_cons.mp h
    have ha : a≠0 := hz _ (by simp)
    have hab : a≠b := fun e => H.1 (by simp [e])
    have haw : a≠w := fun e=>hw (by simp [e])
    have hbw : b≠w := fun e=>hw (by simp [e])
    have tailz : ∀ v∈b::L,v≠0 := fun v hv=>hz _ (by simp [hv])
    have tailw : w∉b::L := fun hv=>hw (by simp [hv])
    have dt := ratioPathDenom_nonzero (b::L) H.2 tailz
    rw [List.length_cons,Finset.sum_range_succ']
    have E₀ : ratioPathDenom (a::b::L) /
        ratioPathDenom ((a::b::L).insertIdx (0+1) w) =
        insertionPotential w a-insertionPotential w b := by
      simp only [zero_add,List.insertIdx_succ_cons,List.insertIdx_zero]
      change (1-b/a)*ratioPathDenom (b::L) /
        ((1-w/a)*((1-b/w)*ratioPathDenom (b::L))) = _
      rw [← mul_assoc,mul_div_mul_right _ _ dt]
      exact ratio_insert_middle a b w ha hw0 haw hbw
    have E (k : ℕ) : ratioPathDenom (a::b::L) /
        ratioPathDenom ((a::b::L).insertIdx (k+1+1) w) =
        ratioPathDenom (b::L) / ratioPathDenom ((b::L).insertIdx (k+1) w) := by
      simp only [List.insertIdx_succ_cons]
      change (1-b/a)*ratioPathDenom (b::L) /
        ((1-b/a)*ratioPathDenom (b::L.insertIdx k w)) =
        ratioPathDenom (b::L)/ratioPathDenom (b::L.insertIdx k w)
      exact mul_div_mul_left _ _ (ratio_nonzero_of_distinct a b ha hab)
    simp only [E,E₀]
    rw [ih b H.2 tailz tailw]
    · ring

theorem insertion_ratio_sum (L : List K) (w : K) (h : L.Nodup)
    (hz : ∀ v∈L, v≠0) (hw : w∉L) (hw0 : w≠0) :
    (∑ k ∈ Finset.range (L.length+1), ratioPathDenom L /
      ratioPathDenom (L.insertIdx k w)) = 1 := by
  cases L with
  | nil => simp [ratioPathDenom]
  | cons a L =>
    rw [List.length_cons,Finset.sum_range_succ',insertion_ratio_tail L a w h hz hw hw0]
    rw [List.insertIdx_zero]
    change 1 + insertionPotential w a + ratioPathDenom (a::L) /
      ((1-a/w)*ratioPathDenom (a::L)) = _
    rw [show ratioPathDenom (a::L)/((1-a/w)*ratioPathDenom (a::L)) = 1/(1-a/w) by
      calc
        _ = (1*ratioPathDenom (a::L))/((1-a/w)*ratioPathDenom (a::L)) := by rw [one_mul]
        _ = _ := mul_div_mul_right _ _ (ratioPathDenom_nonzero _ h hz)]
    rw [ratio_insert_first w a hw0]
    ring

#print axioms insertion_ratio_sum
end KiwiLean.Speyer.Structure.Cells
