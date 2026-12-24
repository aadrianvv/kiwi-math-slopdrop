import KiwiLean.S0047.NarrowLeadingCapacity
/-! Genuine high-tail certificate for the ordinary top-priority gated staircase.
The exact number of rows with a high tail matters, not their positions.
Together with total area it forces every lower and every upper rank cut. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

theorem min_rank_secant {J:Type*} [Fintype J] (z:J→ℕ) {u v:ℕ} (h:u≤v):
    (∑i:J,min (z i) v)*u≤(∑i:J,min (z i) u)*v:=by
  simp only [sum_mul]
  apply sum_le_sum;intro i _
  by_cases a:z i≤u
  · rw [min_eq_left a,min_eq_left (a.trans h)];exact Nat.mul_le_mul_left _ h
  · rw [min_eq_right (by omega:u≤z i)]
    by_cases b:z i≤v
    · rw [min_eq_left b,Nat.mul_comm u v];exact Nat.mul_le_mul_right _ b
    · rw [min_eq_right (by omega:v≤z i),Nat.mul_comm]

theorem tail_demand_floor (m k l a:ℕ) (hl:l≤k) (ha:a+k≤m+1):
    demandPrefix m l+(k-l)*a≤demandPrefix m k:=by
  induction k with
  | zero=>
    have e:l=0:=by omega
    subst l;simp
  | succ k ih=>
    by_cases e:l=k+1
    · subst l;simp
    · have h:l≤k:=by omega
      have p:=ih h (by omega)
      have E:demandPrefix m (k+1)=demandPrefix m k+(m-k):=by simp [demandPrefix,Fin.sum_univ_castSucc]
      rw [E,Nat.succ_sub h,Nat.succ_mul]
      omega

theorem ranked_mass_excess {J:Type*} [Fintype J] [DecidableEq J] (z:J→ℕ)
    (wide:Finset J) {p q t:ℕ} (floor:q≤t) (cap:∀i,z i≤p) (trim:∀i∉wide,z i≤q):
    (∑i:J,z i)≤(∑i:J,min (z i) t)+wide.card*(p-t):=by
  have K(i:J):z i≤min (z i) t+(if i∈wide then p-t else 0):=by
    by_cases h:i∈wide
    · have hcap:=cap i
      rw [ite_eq_left h];omega
    · have ht: z i≤t:=(trim i h).trans floor
      simp only [ite_eq_right h,min_eq_left ht,add_zero,le_refl]
  have S:=sum_le_sum (s:=univ) (fun i _=>K i)
  simpa [sum_add_distrib,Nat.mul_comm] using S

theorem sparse_high_columns {J:Type*} [Fintype J] [DecidableEq J] (z:J→ℕ)
    (wide:Finset J) {m j k:ℕ} (jp:2≤j) (fits:j≤k) (scale:k+j=m)
    (size:(∑i:J,z i)=demandPrefix m k) (hooks:j.choose 2≤m)
    (capacity:∀i,z i≤k-1) (few:wide.card≤j+1) (shallow:∀i∉wide,z i≤j-1):
    (∀t:ℕ,t<j-1→demandPrefix m t≤∑i:J,min (z i) t) ∧
    (∀t:ℕ,j-1≤t→t≤k-1→demandPrefix m (t+1)≤∑i:J,min (z i) t):=by
  have upper (t:ℕ) (lo:j-1≤t) (hi:t≤k-1):demandPrefix m (t+1)≤∑i:J,min (z i) t:=by
    have d:=tail_demand_floor m k (t+1) (j+1) (by omega) (by omega)
    have raw:=ranked_mass_excess z wide lo capacity shallow
    rw [size] at raw
    have gap:k-(t+1)=(k-1)-t:=by omega
    rw [gap] at d
    have mc:=Nat.mul_le_mul_right ((k-1)-t) few
    rw [Nat.mul_comm ((k-1)-t) (j+1)] at d
    omega
  refine ⟨?_,upper⟩
  intro t bound
  have base:=upper (j-1) (by omega) (by omega)
  rw [show j-1+1=j by omega] at base
  have h:=prefix_closed (m:=m) (k:=j) (by omega)
  have jm:(j-1)*m+m=j*m:=by rw [←Nat.succ_mul];congr 1;omega
  have lower:(j-1)*m≤∑i:J,min (z i) (j-1):=by omega
  have conc:=min_rank_secant z (Nat.le_of_lt bound)
  have lt0:0<j-1:=by omega
  have mt:t*m≤∑i:J,min (z i) t:=by
    refine Nat.le_of_mul_le_mul_right ?_ lt0
    calc t*m*(j-1)=((j-1)*m)*t:=by ac_rfl
         _ ≤ _ :=Nat.mul_le_mul_right t lower
         _ ≤ _ :=conc
  have hh:=prefix_closed (m:=m) (k:=t) (by omega)
  omega

#print axioms sparse_high_columns
end
end KiwiLean.S0047.NarrowGate
