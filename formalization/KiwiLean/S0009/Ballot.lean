import KiwiLean.S0009.PassPrice

/-! A ballot identity proved by induction on the joint endpoint
recurrence. It is valid without normalization and without restricting
the up- and down-probabilities to be nonzero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

namespace Coin
variable (P : Coin)

def endpoint (n : ℕ) (z : ℤ) := P.law.real (duration n ∩ {w | tip w = z})
def passage (n h : ℕ) := P.law.real (pass h ∩ duration n)

lemma endpoint_zero (z : ℤ) : P.endpoint 0 z = if z=0 then 1 else 0 := by
  by_cases q : z=0
  · subst z
    rw [endpoint,duration_zero,inter_eq_self_of_subset_left (singleton_subset_iff.mpr (show [] ∈ {w | tip w = 0} from rfl))]
    simp [measureReal_def]
  have E : duration 0 ∩ {w | tip w = z} = ∅ := by
    ext w
    simp
    exact fun h => by rw [h,tip_nil];exact Ne.symm q
  rw [endpoint,E,measureReal_empty,ite_eq_right q]

lemma endpoint_step (n : ℕ) (z : ℤ) :
    P.endpoint (n+1) z = P.up * P.endpoint n (z-1) + P.down * P.endpoint n (z+1) := by
  have E (b : Bool) : branch (duration (n+1) ∩ {w | tip w = z}) b =
      duration n ∩ {w | tip w = z-step b} := by
    ext w
    simp only [branch,duration,mem_ofPred_eq,mem_inter_iff,List.length_cons,tip_cons]
    omega
  unfold endpoint
  rw [P.split_real ((duration_stop _).subset inter_subset_left) (by simp [duration]),E,E,
    show step true=1 by decide,show step false = -1 by decide,sub_neg_eq_add]

lemma balance (n : ℕ) (z : ℤ) :
    (n+1+(z:ℝ))*P.endpoint (n+1) z = 2*(n+1)*P.up*P.endpoint n (z-1) := by
  induction n generalizing z with
  | zero =>
    rw [endpoint_step,endpoint_zero,endpoint_zero]
    split_ifs with a b b <;> push_cast
    · omega
    · rw [show z = 1 by omega];push_cast;ring
    · rw [show z = -1 by omega];push_cast;ring
    ring
  | succ n ih =>
    have H := ih (z-1)
    have K := ih (z+1)
    rw [show z+1-1 = z by omega] at K
    rw [P.endpoint_step (n+1)]
    have G := P.endpoint_step n (z-1)
    rw [show z-1+1 = z by omega] at G
    push_cast at H K ⊢
    linarith [congrArg (fun x => P.up*x) H,congrArg (fun x => P.down*x) K,
      congrArg (fun x => 2*(n+1:ℝ)*P.up*x) G]

lemma passage_zero (n : ℕ) : P.passage (n+1) 0 = 0 := by
  have E : pass ↑(0:ℕ) ∩ duration (n+1) = ∅ := by ext w; simp [duration]
  rw [passage,E,measureReal_empty]

lemma passage_step (n h : ℕ) :
    P.passage (n+1) (h+1) = P.up * P.passage n h + P.down * P.passage n (h+2) := by
  have E (a : ℤ) (b : Bool) :
      branch (pass a ∩ duration (n+1)) b = branch (pass a) b ∩ duration n := by
    ext w
    simp [duration,branch]
  have p : (↑(h+1:ℕ):ℤ) ≠ 0 := by omega
  unfold passage
  rw [P.split_real ((duration_stop _).subset inter_subset_right) (by simp [duration]),E,E,
    pass_cons p,pass_cons p,show (↑(h+1:ℕ):ℤ)-step true=h by rw [show step true = 1 by decide];omega,
    show (↑(h+1:ℕ):ℤ)-step false=↑(h+2:ℕ) by rw [show step false = -1 by decide];omega]

theorem ballot (n h : ℕ) :
    (n:ℝ)*P.passage n h = h*P.endpoint n h := by
  induction n generalizing h with
  | zero =>
    rw [endpoint_zero]
    split <;> simp_all
  | succ n ih =>
    cases h with
    | zero => rw [passage_zero,mul_zero,Nat.cast_zero,zero_mul]
    | succ h =>
      have A := P.balance n (h+1)
      have B := P.endpoint_step n (h+1)
      rw [show (h:ℤ)+1-1=h by omega] at A B
      rw [show (h:ℤ)+1+1=↑(h+2:ℕ) by omega] at B
      have L := ih h
      have U := ih (h+2)
      rw [P.passage_step]
      have T : (↑(h+1:ℕ):ℤ) = h+1 := by omega
      rw [T]
      push_cast at A B L U ⊢
      rcases Nat.eq_zero_or_pos n with rfl|p
      · have K (a : ℕ) : P.passage 0 a = P.endpoint 0 a := by
          unfold passage endpoint
          rw [duration_zero]
          congr 1
          ext w
          simp only [mem_inter_iff,mem_singleton_iff,mem_ofPred_eq]
          by_cases q : w = []
          · subst w
            exact ⟨fun h => ⟨rfl,h.1.1⟩,fun h => ⟨⟨h.2,fun _ _ e _ =>
              (List.append_eq_nil_iff.mp e).2⟩,rfl⟩⟩
          simp [q]
        rw [K,K,B]
        simp only [endpoint_zero,Nat.cast_zero,Nat.cast_add,Nat.cast_ofNat]
        split_ifs
        all_goals first | omega | (rw [show h=0 by omega];norm_num) | ring
      apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
      linarith [congrArg (fun x => (n+1:ℝ)*P.up*x) L,congrArg (fun x => (n+1:ℝ)*P.down*x) U,
        congrArg (fun x => (n+1:ℝ)*(h+2:ℝ)*x) B]

end Coin
end KiwiLean.S0009
