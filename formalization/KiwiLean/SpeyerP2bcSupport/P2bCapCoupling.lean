module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Two probability lists with the sum of their marked masses at most one
have a coupling in which both marks never occur together. -/
theorem cap_mark_coupling (u : A→ℝ) (v : B→ℝ) (p : A→Bool) (q : B→Bool)
    (hu : ∀ a,0≤u a) (hv : ∀ b,0≤v b)
    (su : ∑ a,u a=1) (sv : ∑ b,v b=1)
    (h : (∑ a,if p a then u a else 0)+(∑ b,if q b then v b else 0)≤1) :
    ∃ k : A→B→ℝ, (∀ a b,0≤k a b) ∧ (∀ a,∑ b,k a b=u a) ∧
      (∀ b,∑ a,k a b=v b) ∧ (∀ a b,p a=true → q b=true → k a b=0) := by
  classical
  let t := ∑ a,if p a then u a else 0
  let s := ∑ b,if q b then v b else 0
  have ht : 0≤t := Finset.sum_nonneg fun a _=>by split <;> simp [hu]
  have hs : 0≤s := Finset.sum_nonneg fun b _=>by split <;> simp [hv]
  change t+s≤1 at h
  have up : ∑ a, (if p a then 0 else u a) = 1-t := by
    have H : t+(∑ a,if p a then 0 else u a)=1 := by
      dsimp only [t]
      rw [←Finset.sum_add_distrib,←su]
      exact Finset.sum_congr rfl fun a _=>by cases p a <;> simp
    linarith
  have vp : ∑ b, (if q b then 0 else v b) = 1-s := by
    have H : s+(∑ b,if q b then 0 else v b)=1 := by
      dsimp only [s]
      rw [←Finset.sum_add_distrib,←sv]
      exact Finset.sum_congr rfl fun b _=>by cases q b <;> simp
    linarith
  have zero_u (he : t=0) (a : A) (ha : p a=true) : u a=0 := by
    have H : (if p a then u a else 0)≤t :=
      Finset.single_le_sum (f := fun x => if p x then u x else 0) (fun x _=>by split <;> simp [hu]) (Finset.mem_univ a)
    simp [ha,he] at H
    exact le_antisymm H (hu a)
  have zero_v (he : s=0) (b : B) (hb : q b=true) : v b=0 := by
    have H : (if q b then v b else 0)≤s :=
      Finset.single_le_sum (f := fun x => if q x then v x else 0) (fun x _=>by split <;> simp [hv]) (Finset.mem_univ b)
    simp [hb,he] at H
    exact le_antisymm H (hv b)
  by_cases h0 : t=0 ∨ s=0
  · refine ⟨fun a b=>u a*v b,fun a b=>mul_nonneg (hu a) (hv b),
      fun a=>by rw [←Finset.mul_sum,sv,mul_one],
      fun b=>by rw [←Finset.sum_mul,su,one_mul],?_⟩
    intro a b ha hb
    change u a*v b=0
    rcases h0 with e|e
    · rw [zero_u e a ha,zero_mul]
    · rw [zero_v e b hb,mul_zero]
  · push Not at h0
    have ep : 0<1-t := by have := lt_of_le_of_ne hs (Ne.symm h0.2); linarith
    have fp : 0<1-s := by have := lt_of_le_of_ne ht (Ne.symm h0.1); linarith
    have em : (1-t)≠0 := ep.ne'
    have fm : (1-s)≠0 := fp.ne'
    let up0 (a : A) := if p a then 0 else u a
    let up1 (a : A) := if p a then u a else 0
    let vp0 (b : B) := if q b then 0 else v b
    let vp1 (b : B) := if q b then v b else 0
    let z := (1-t-s)/((1-t)*(1-s))
    let k (a : A) (b : B) :=
      (up1 a/(1-s))*vp0 b+(up0 a/(1-t))*vp1 b+(z*up0 a)*vp0 b
    refine ⟨k,?_,?_,?_,?_⟩
    · intro a b
      have n0 : 0≤up0 a := by dsimp [up0]; split <;> simp [hu]
      have n1 : 0≤up1 a := by dsimp [up1]; split <;> simp [hu]
      have m0 : 0≤vp0 b := by dsimp [vp0]; split <;> simp [hv]
      have m1 : 0≤vp1 b := by dsimp [vp1]; split <;> simp [hv]
      have hz : 0≤z := div_nonneg (by linarith) (mul_nonneg ep.le fp.le)
      exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg n1 fp.le) m0)
        (mul_nonneg (div_nonneg n0 ep.le) m1)) (mul_nonneg (mul_nonneg hz n0) m0)
    · intro a
      simp only [k,Finset.sum_add_distrib,←Finset.mul_sum]
      have e : ∑ b,vp0 b=1-s := vp
      have f : ∑ b,vp1 b=s := rfl
      rw [e,f]
      cases ha : p a <;> simp [up0,up1,ha,z]
      all_goals (field_simp; try ring)
    · intro b
      simp only [k,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
      have e : ∑ a,up0 a=1-t := up
      have f : ∑ a,up1 a=t := rfl
      rw [←Finset.sum_div,←Finset.sum_div,e,f]
      cases hb : q b <;> simp [vp0,vp1,hb,z]
      all_goals (field_simp; try ring)
    · intro a b ha hb
      simp [k,up0,up1,vp0,vp1,ha,hb]

#print axioms cap_mark_coupling
end KiwiLean.Speyer.Structure.Penultimate
