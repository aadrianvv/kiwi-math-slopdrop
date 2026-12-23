import Mathlib.Tactic.Linarith
import KiwiLean.S0047.NarrowScalarExcess
/-! An actual Young diagram of triangular area and small first-four-row
sum has a uniformly large capped mass. No shape profile is an input. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

theorem two_band_mass {J:Type*} [Fintype J] [DecidableEq J] (z:J→ℕ)
    (s:Finset J) {u k q:ℕ} (up:0<u) (ku:k≤u)
    (high:∀i∈s,k≤z i) (low:∀i∉s,z i≤u)
    (mass:q*u≤∑i∈univ\s,z i):
    (s.card+q)*k≤∑i,min (z i) k:=by
  have E:(∑i∈univ\s,min (z i) k)+(∑i∈s,min (z i) k)=∑i,min (z i) k:=
    sum_sdiff (subset_univ s)
  have f:(∑i∈s,min (z i) k)=s.card*k:=by
    calc _=∑_i∈s,k:=sum_congr rfl (fun i hi=>min_eq_right (high i hi))
         _=_:=by simp
  rw [f] at E
  have H:(∑i∈univ\s,z i)*k≤(∑i∈univ\s,min (z i) k)*u:=by
    rw [sum_mul,sum_mul];apply sum_le_sum;intro i hi
    have zu:=low i (mem_sdiff.mp hi).2
    by_cases small:z i≤k
    · rw [min_eq_left small];exact Nat.mul_le_mul_left _ ku
    · rw [min_eq_right (by omega:k≤z i),Nat.mul_comm k u];exact Nat.mul_le_mul_right _ zu
  have F:q*k≤∑i∈univ\s,min (z i) k:=by
    apply Nat.le_of_mul_le_mul_right _ up
    calc q*k*u=(q*u)*k:=by ac_rfl
         _≤_:=Nat.mul_le_mul_right k mass
         _≤_:=H
  rw [Nat.add_mul];omega

theorem four_row_density (μ:YoungDiagram) {m k:ℕ} (hm:2≤m) (degree:μ.card=demandPrefix m m)
    (first:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3≤2*m-1)
    (pos:0<k) (low:k≤μ.rowLen 3):
    (m+2)*k≤∑i:Fin (μ.colLen 0),min (μ.rowLen i.val) k:=by
  have m0:=μ.rowLen_anti 0 3 (by decide)
  have m1:=μ.rowLen_anti 1 3 (by decide)
  have m2:=μ.rowLen_anti 2 3 (by decide)
  have tiny:2*μ.rowLen 3+1≤m:=by omega
  have cell:(3,0)∈μ:=YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have hh:4≤μ.colLen 0:=YoungDiagram.mem_iff_lt_colLen.mp cell
  let s:Finset (Fin (μ.colLen 0)):=univ.map (Fin.castLEEmb hh)
  have size:s.card=4:=by simp [s]
  have sum4:(∑i∈s,μ.rowLen i.val)=μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3:=by
    change (∑i∈univ.map (Fin.castLEEmb hh),μ.rowLen i.val)=_
    rw [sum_map];simp [Fin.sum_univ_succ];omega
  have htri:2*μ.card=m*m+m:=by
    rw [degree]
    have F:=prefix_closed (m:=m) (k:=m) (by omega)
    have G:=triangle_area m
    omega
  have reserve:(μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3)+(m-2)*μ.rowLen 3≤μ.card:=by
    obtain ⟨q,rfl⟩:=Nat.exists_eq_add_of_le hm
    rw [show 2+q-2=q by omega]
    have H:=Nat.mul_le_mul_left q tiny
    have B:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3+1≤2*(2+q):=by omega
    nlinarith
  have D:(∑i∈univ\s,μ.rowLen i.val)+(∑i∈s,μ.rowLen i.val)=∑i:Fin (μ.colLen 0),μ.rowLen i.val:=
      sum_sdiff (subset_univ s)
  rw [total_rows,sum4] at D
  have rest:(m-2)*μ.rowLen 3≤∑i∈univ\s,μ.rowLen i.val:=by omega
  rw [show m+2=s.card+(m-2) by omega]
  apply two_band_mass _ s (u:=μ.rowLen 3) (by omega) low _ _ rest
  · intro i hi
    obtain ⟨b,_,rfl⟩:=mem_map.mp hi
    exact low.trans (μ.rowLen_anti b.val 3 (by have :=b.isLt;omega))
  · intro i hi
    apply μ.rowLen_anti
    by_contra! h
    exact hi (mem_map.mpr ⟨⟨i.val,by omega⟩,mem_univ _,Fin.ext rfl⟩)
#print axioms four_row_density
end
end KiwiLean.S0047.NarrowGate
