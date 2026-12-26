import KiwiLean.S0009.Walk
import KiwiLean.S0009.Word

/-! Exact passage between a finite trajectory on the two-letter
alphabet and the walk convention counting the visit at time zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

def Matches (w : Word) (p : Path) := ∀ i (h : i < w.length), p i = step w[i]

lemma Matches.left {u v : Word} {p : Path} (h : Matches (u++v) p) : Matches u p := by
  intro i hi
  have E := h i (by rw [List.length_append];omega)
  rw [List.getElem_append_left hi] at E
  exact E

lemma Matches.unique {u v : Word} {p : Path} (h : Matches u p) (e : Matches v p)
    (l : u.length = v.length) : u=v := by
  apply List.ext_getElem l
  intro i hu hv
  have E := (h i hu).symm.trans (e i hv)
  cases q : u[i] <;> cases r : v[i] <;> simp [q,r,step] at E ⊢

lemma Matches.tip_eq {w : Word} {p : Path} (h : Matches w p) :
    position p w.length = tip w := by
  induction w using List.reverseRecOn with
  | nil => exact position_zero _
  | append_singleton w b ih =>
    have H := h w.length (by simp)
    rw [List.getElem_append_right le_rfl] at H
    simp only [Nat.sub_self,List.getElem_cons_zero] at H
    rw [List.length_append,List.length_singleton]
    unfold position
    rw [Finset.sum_range_succ,H]
    simpa only [tip_append,tip_cons,tip_nil,add_zero,position]
      using congrArg (fun z : ℤ => z+step b) (ih h.left)

lemma Matches.count_eq {w : Word} {p : Path} (h : Matches w p) (z : ℤ) :
    visits p w.length z = localCount w z + if z = 0 then 1 else 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [visits,List.length_nil,Finset.sum_range_succ,position_zero,Finset.sum_range_zero,localCount,
      arrivals_nil]
    simp [eq_comm]
  | append_singleton w b ih =>
    have E := h.tip_eq
    rw [List.length_append,List.length_singleton] at E ⊢
    have H : visits p (w.length+1) z = visits p w.length z +
        if position p (w.length+1) = z then 1 else 0 :=
      Finset.sum_range_succ _ _
    rw [H,E,ih h.left]
    unfold localCount
    rw [arrivals_snoc]
    simp only [mem_singleton_iff]
    omega

lemma word_cut {w : Word} {i : ℕ} (h : i ≤ w.length) :
    ∃ u v : Word, u++v=w ∧ u.length=i :=
  ⟨w.take i,w.drop i,List.take_append_drop _ _,by simp [min_eq_left h]⟩

lemma visits_mono (p : Path) {m n : ℕ} (h : m ≤ n) (z : ℤ) :
    visits p m z ≤ visits p n z := by
  unfold visits
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h)) (fun _ _ _ => Nat.zero_le _)

lemma favourite_used {p : Path} {n : ℕ} {z : ℤ} (h : Favourite p n z) :
    0 < visits p n z := by
  apply lt_of_lt_of_le _ ((visits_mono p (Nat.zero_le n) 0).trans (h 0))
  rw [visits,Finset.sum_range_succ,position_zero,Finset.sum_range_zero]
  norm_num

end KiwiLean.S0009
