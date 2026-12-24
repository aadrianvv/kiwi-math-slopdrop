import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A scale-wise positive exact atom and one bounded discrete derivative
give a WHOLE interval of good atoms. Boundedly many members of a single
such interval add up to any target integer, with all rounding explicit.
This avoids assuming a polynomial lower bound for each exact mass. -/
noncomputable section
open Real Filter
open scoped BigOperators Topology
namespace KiwiLean.R404.IntervalSmoothing

theorem variation {q : ℕ → ℝ} {a : ℕ} (a0 : 0<a) {ρ C : ℝ} (ρ0:0≤ρ) (C0:0≤C)
    (diff : ∀j≥a,|q (j+1)-q j| ≤ C*(j:ℝ)^(-(ρ+1))) (d:ℕ) :
    |q (a+d)-q a| ≤ (d:ℝ)*C*(a:ℝ)^(-(ρ+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ap : 0<(a:ℝ) := by exact_mod_cast a0
    have le : (a:ℝ) ≤ ((a+d:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right a d
    have pw : ((a+d:ℕ):ℝ)^(-(ρ+1)) ≤ (a:ℝ)^(-(ρ+1)) :=
      Real.rpow_le_rpow_of_nonpos ap le (by linarith)
    have one := (diff (a+d) (Nat.le_add_right _ _)).trans (mul_le_mul_of_nonneg_left pw C0)
    calc |q (a+(d+1))-q a| ≤ |q (a+(d+1))-q (a+d)|+|q (a+d)-q a| := abs_sub_le _ _ _
         _ ≤ C*(a:ℝ)^(-(ρ+1))+(d:ℝ)*C*(a:ℝ)^(-(ρ+1)) := add_le_add one ih
         _ = _ := by push_cast; ring

theorem interval_lower {q : ℕ → ℝ} {a D : ℕ} (ap : 0<a) (Dp : 0<D)
    {ρ C δ : ℝ} (ρ0:0≤ρ) (C0:0≤C) (δp:0<δ) (cost:2*C≤δ*(D:ℝ))
    (mass : δ*(a:ℝ)^(-ρ)≤q a) (diff : ∀j≥a,|q (j+1)-q j|≤C*(j:ℝ)^(-(ρ+1)))
    {d : ℕ} (dd : d≤a/D) : (δ/2)*(a:ℝ)^(-ρ)≤q (a+d) := by
  have aP : 0<(a:ℝ) := by exact_mod_cast ap
  have dd' : d*D≤a := (Nat.le_div_iff_mul_le Dp).mp dd
  have ddR : (d:ℝ)*(D:ℝ)≤a := by exact_mod_cast dd'
  have δd : (d:ℝ)*C ≤ (δ/2)*(a:ℝ) := by
    have g := mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg d (α:=ℝ))
    have h := mul_le_mul_of_nonneg_left ddR δp.le
    nlinarith only [g,h]
  have pw : (a:ℝ)*(a:ℝ)^(-(ρ+1)) = (a:ℝ)^(-ρ) := by
    calc (a:ℝ)*(a:ℝ)^(-(ρ+1)) = (a:ℝ)^(1:ℝ)*(a:ℝ)^(-(ρ+1)) := by rw [Real.rpow_one]
         _ = _ := by rw [← Real.rpow_add aP]; congr 1; ring
  have v := le_abs_self (q a-q (a+d))
  rw [abs_sub_comm] at v
  have bd := (v.trans (variation ap ρ0 C0 diff d)).trans (mul_le_mul_of_nonneg_right δd
    (Real.rpow_nonneg aP.le _))
  rw [mul_assoc, pw] at bd
  linarith

/-- Allocate the entire integer remainder across k parts, each of width w. -/
theorem distribute (k w r a : ℕ) (bound : r ≤ k*w) :
    ∃ ℓ : List ℕ, ℓ.length=k ∧ ℓ.sum=k*a+r ∧ ∀ x∈ℓ, a≤x ∧ x≤a+w := by
  induction k generalizing r with
  | zero =>
    have : r=0 := by simpa using bound
    exact ⟨[],rfl,by simp [this],by simp⟩
  | succ k ih =>
    let h:=min w r
    have left : r-h≤k*w := by
      dsimp only [h]
      rw [Nat.succ_mul] at bound
      rcases le_total w r with wr|rw
      · rw [min_eq_left wr]; omega
      · rw [min_eq_right rw]; omega
    obtain ⟨xs,ln,sm,all⟩ := ih (r-h) left
    refine ⟨(a+h)::xs,by simp [ln],?_,?_⟩
    · simp only [List.sum_cons,sm,Nat.succ_mul]
      have := min_le_right w r
      dsimp only [h]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (min_le_left _ _) _⟩
      · exact all x hx

/-- Take one good interval at scale n/T with T=4DM. The selected
summands remain at scale n and their number never exceeds 2T. -/
theorem bounded_allocation {M D : ℕ} (Mp:0<M) (Dp:0<D) {n a : ℕ}
    (scale : 2*(4*D*M)*D≤n) (lo:n/(4*D*M)≤a) (hi:a≤M*(n/(4*D*M))) :
    ∃ l : List ℕ, l≠[] ∧ l.length≤2*(4*D*M) ∧ l.sum=n ∧
      ∀x∈l,a≤x ∧ x≤a+a/D := by
  let T:=4*D*M
  let N:=n/T
  have Tp:0<T := by dsimp [T]; positivity
  have Hp : 2*D≤N := (Nat.le_div_iff_mul_le Tp).2 (by dsimp only [T] at *; nlinarith only [scale])
  have Np:0<N := by omega
  have ap : 0<a := by change N≤a at lo; omega
  have one : 0<a/D := (Nat.div_pos (by change N≤a at lo; omega) Dp)
  have Na : N≤a := lo
  have aM : a≤M*N := hi
  have base : T*N≤n := by simpa only [N,Nat.mul_comm] using Nat.div_mul_le_self n T
  have scale4 : (2*D)*a≤n := by
    have mul := Nat.mul_le_mul_left (2*D) aM
    dsimp only [T] at base
    nlinarith only [mul,base,Nat.zero_le (D*M*N)]
  have ks : 2*D ≤ n/a := (Nat.le_div_iff_mul_le ap).2 scale4
  have apart : a<D*(a/D+1) := by
    have A := Nat.div_add_mod a D
    have m := Nat.mod_lt a Dp
    nlinarith only [A,m]
  have cap : a≤(n/a)*(a/D) := by
    have more := Nat.mul_le_mul_right (a/D) ks
    have extra := Nat.mul_le_mul_left D one
    nlinarith only [more,apart,extra]
  have ns : n<T*(N+1) := by
    have A := Nat.div_add_mod n T
    have m := Nat.mod_lt n Tp
    dsimp only [N]
    nlinarith only [A,m]
  have hiK : n/a ≤ 2*T := by
    have edge : n < a*(2*T) := by
      have u := Nat.mul_le_mul_left T Na
      have v := Nat.mul_le_mul_left T (show 1≤N from Np)
      nlinarith only [ns,u,v]
    have divlt := (Nat.div_lt_iff_lt_mul ap).2 (by simpa only [Nat.mul_comm] using edge)
    omega
  have rcap : n%a≤(n/a)*(a/D) := (Nat.mod_lt n ap).le.trans cap
  obtain ⟨l,len,sum,parts⟩:=distribute (n/a) (a/D) (n%a) a rcap
  have nonempty : l≠[] := by
    intro eq
    rw [eq,List.length_nil] at len
    omega
  refine ⟨l,nonempty,len.trans_le hiK,?_,parts⟩
  rw [sum,Nat.mul_comm,Nat.div_add_mod]

#print axioms interval_lower
#print axioms bounded_allocation
end KiwiLean.R404.IntervalSmoothing
