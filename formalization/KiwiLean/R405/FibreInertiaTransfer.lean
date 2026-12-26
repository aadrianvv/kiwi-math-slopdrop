import KiwiLean.R405.GenuineExceptionalPoints
import Mathlib.Algebra.GCDMonoid.Finset
/-! # The entire fibre-LCM of an actual semiconjugacy of rational spheres
This avoids constructing a compact ordered-tuple surface. The weight over
w is the least common multiple of e_h (x)v (x) over ALL x with h (x)=w. At
exceptional branch values we use surjectivity on this very finite fibre,
not an assertion that the generic diagram remains an unramified square. -/
namespace KiwiLean.R405
open Set Function
noncomputable section
variable {X:Type*} {h f g:X→X}

def fibreLcmWeight (H:SphereBranchData h) (v:X→ℕ) (w:X) :ℕ :=
  (H.fiber w).lcm (fun x=>H.e x * v x)

def fibreDivWeight (H:SphereBranchData h) (n:X→ℕ) (x:X) :ℕ := n (h x)/H.e x

theorem fibre_lcm_pos (H:SphereBranchData h) {v:X→ℕ} (vp:∀x,0<v x) (w:X) :
    0<fibreLcmWeight H v w := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro x _
  exact Nat.mul_ne_zero (Nat.ne_of_gt (H.epos _)) (Nat.ne_of_gt (vp _))

theorem fibre_weight_dvd (H:SphereBranchData h) (v:X→ℕ) (x:X) :
    H.e x*v x ∣ fibreLcmWeight H v (h x) :=
  Finset.dvd_lcm ((H.mem_fiber x (h x)).mpr rfl)

theorem fibre_push_finite (H:SphereBranchData h) {v:X→ℕ} (fin:(marks v).Finite) :
    (marks (fibreLcmWeight H v)).Finite := by
  apply ((fin.union H.critical.finite_toSet).image h).subset
  intro w hw
  by_contra no
  apply hw
  apply Nat.dvd_one.mp
  apply Finset.lcm_dvd
  intro x hx
  have E:h x=w:=(H.mem_fiber _ _).mp hx
  have rev:x∉marks v ∪ (↑H.critical:Set X):=fun a=>no ⟨x,a,E⟩
  have one:v x=1:=by by_contra ne;exact rev (Or.inl ne)
  have e:H.e x=1:=H.unramified _ (fun h'=>rev (Or.inr h'))
  rw [e,one,one_mul]

theorem fibre_push_compatible (H:SphereBranchData h) (ef eg v:X→ℕ)
    (all:∀w y,h y=f w→∃x,h x=w ∧ g x=y)
    (ram:∀x,H.e (g x)*eg x=ef (h x)*H.e x)
    (compat:Compatible g eg v) : Compatible f ef (fibreLcmWeight H v) := by
  intro w
  apply Finset.lcm_dvd
  intro y hy
  obtain ⟨x,xe,rfl⟩:=all w y ((H.mem_fiber _ _).mp hy)
  have H1:=Nat.mul_dvd_mul_left (H.e (g x)) (compat x)
  rw [←Nat.mul_assoc,ram,xe,Nat.mul_assoc] at H1
  exact H1.trans (Nat.mul_dvd_mul_left _ (xe ▸ fibre_weight_dvd H v x))

theorem fibre_div_factor (H:SphereBranchData h) {n:X→ℕ}
    (de:∀x,H.e x∣n (h x)) (x:X) : H.e x*fibreDivWeight H n x=n (h x) :=
  Nat.mul_div_cancel' (de x)

theorem fibre_pull_finite (H:SphereBranchData h) {n:X→ℕ} (de:∀x,H.e x∣n (h x))
    (fin:(marks n).Finite) : (marks (fibreDivWeight H n)).Finite := by
  have pre:(h ⁻¹' marks n).Finite:=fin.preimage' (fun y _=>by
    have e: h ⁻¹' {y}=(H.fiber y : Set X):=by ext x; exact (H.mem_fiber x y).symm
    rw [e];exact Finset.finite_toSet _)
  apply pre.subset
  intro x hx
  by_contra no
  have one:n (h x)=1:=by by_contra ne;exact no ne
  have e:H.e x=1:=Nat.dvd_one.mp (one ▸ de x)
  exact hx (by simp [fibreDivWeight,one,e])

theorem fibre_pull_compatible (H:SphereBranchData h) (ef eg n:X→ℕ)
    (s:Semiconj h g f) (ram:∀x,H.e (g x)*eg x=ef (h x)*H.e x)
    (de:∀x,H.e x∣n (h x)) (compat:Compatible f ef n) :
    Compatible g eg (fibreDivWeight H n) := by
  intro x
  have T:=compat (h x)
  rw [←s x,←fibre_div_factor H de (g x),←fibre_div_factor H de x,
    ←Nat.mul_assoc,←ram, Nat.mul_assoc] at T
  exact Nat.dvd_of_mul_dvd_mul_left (H.epos _) T

theorem finite_backward_orbits_pull (H:SphereBranchData h) (s:Semiconj h g f)
    (forever:∀x:X,{z|∃m:ℕ,(g^[m]) z=x}.Infinite) :
    ∀w:X,{z|∃m:ℕ,(f^[m]) z=w}.Infinite := by
  intro w fin
  obtain ⟨x,hx⟩:=branch_surjective H w
  let A:Set X:={z|∃m:ℕ,(f^[m]) z=w}
  have pre:(h ⁻¹' A).Finite:=fin.preimage' (fun y _=>by
    have e:h ⁻¹' {y}=(H.fiber y : Set X):=by ext u;exact (H.mem_fiber u y).symm
    rw [e];exact Finset.finite_toSet _)
  apply forever x (pre.subset ?_)
  rintro z ⟨m,hm⟩
  exact ⟨m,((s.iterate_right m z).symm.trans ((congrArg h hm).trans hx))⟩

#print axioms fibre_push_finite
#print axioms fibre_push_compatible
#print axioms fibre_pull_compatible
#print axioms finite_backward_orbits_pull
end
end KiwiLean.R405
