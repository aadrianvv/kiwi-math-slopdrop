import KiwiLean.R404.TriangularArmIndependence
/-! An elementary last-exit skeleton of a bounded-step path on coarse
lattice cells. All later centers lie outside the fixed-radius ball
about every earlier center. This replaces both loop erasure and coloring. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Function
open scoped Classical
private theorem last_step (q:ℕ→Site) (N h a:ℕ) (aN:a≤N) (far:h<latticeDist (q a) (q N))
    (edge:∀j<N,latticeDist (q j) (q (j+1))≤1):
    ∃b:ℕ,a<b ∧ b≤N ∧ latticeDist (q a) (q b)≤h+1 ∧ ∀j,b≤j→j≤N→h<latticeDist (q a) (q j):=by
  let V:Finset ℕ:=(Finset.Icc a N).filter (fun j=>latticeDist (q a) (q j)≤h)
  have aV:a∈V:=by simp [V,aN,latticeDist_self]
  let k:=V.max' ⟨a,aV⟩
  have kin:k∈V:=Finset.max'_mem V _
  have kp:a≤k ∧ k≤N ∧ latticeDist (q a) (q k)≤h:=by
    obtain ⟨u,v⟩:=Finset.mem_filter.mp kin
    exact ⟨(Finset.mem_Icc.mp u).1,(Finset.mem_Icc.mp u).2,v⟩
  have kN:k<N:=by
    by_contra! h'
    have e:k=N:=by omega
    exact (not_le_of_gt far) (e▸kp.2.2)
  refine ⟨k+1,by omega,by omega,?_,?_⟩
  · exact (latticeDist_triangle _ _ _).trans (Nat.add_le_add kp.2.2 (edge k kN))
  · intro j jj jN
    by_contra! hj
    have jv:j∈V:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,jN⟩,hj⟩
    have bound:j≤k:=Finset.le_max' V _ jv
    omega
/-- Actual indices in the path, not an assumed independent coarse path. -/
theorem separated_skeleton (q:ℕ→Site) (N h m:ℕ) (edge:∀j<N,latticeDist (q j) (q (j+1))≤1)
    (far:(h+1)*m<latticeDist (q 0) (q N)) :
    ∃f:ℕ→ℕ, f 0=0 ∧ (∀i≤m,f i≤N ∧ latticeDist (q 0) (q (f i))≤(h+1)*i) ∧
      (∀i<m,f i<f (i+1) ∧ latticeDist (q (f i)) (q (f (i+1)))≤h+1) ∧
      ∀i j,i<j→j≤m→h<latticeDist (q (f i)) (q (f j)):=by
  let G (a b:ℕ):Prop:=a<b ∧ b≤N ∧ latticeDist (q a) (q b)≤h+1 ∧
    ∀j,b≤j→j≤N→h<latticeDist (q a) (q j)
  let n (a:ℕ):ℕ:=if ok:∃b,G a b then ok.choose else a
  let f:ℕ→ℕ:=Nat.rec 0 (fun _ a=>n a)
  have z:f 0=0:=rfl
  have suc (i:ℕ):f (i+1)=n (f i):=rfl
  have spec (a:ℕ) (A:a≤N) (F:h<latticeDist (q a) (q N)):G a (n a):=by
    have exist:∃b,G a b:=last_step q N h a A F edge
    simpa only [n,dite_eq_left exist] using exist.choose_spec
  have prec (i:ℕ) (hi:i<m) (A:f i≤N) (len:latticeDist (q 0) (q (f i))≤(h+1)*i):
      G (f i) (f (i+1)):=by
    rw [suc];apply spec _ A
    have far' :=(latticeDist_triangle (q 0) (q (f i)) (q N))
    have mult:(h+1)*(i+1)≤(h+1)*m:=Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at mult
    omega
  have dist (i:ℕ) (hi:i≤m):f i≤N ∧ latticeDist (q 0) (q (f i))≤(h+1)*i:=by
    induction i with
    | zero => simp [z,latticeDist_self]
    | succ i ih =>
      have pr:=ih (by omega)
      have next:=prec i (by omega) pr.1 pr.2
      refine ⟨next.2.1,?_⟩
      rw [Nat.mul_succ]
      exact (latticeDist_triangle _ _ _).trans (Nat.add_le_add pr.2 next.2.2.1)
  have good (i:ℕ) (hi:i<m):G (f i) (f (i+1)):=prec i hi (dist i hi.le).1 (dist i hi.le).2
  have mono {i j:ℕ} (a:i≤j) (b:j≤m):f i≤f j:=by
    induction j with
    | zero => have e:i=0:=by omega
              rw [e]
    | succ j ih =>
      by_cases e:i=j+1
      · rw [e]
      · exact (ih (by omega) (by omega)).trans (good j (by omega)).1.le
  exact ⟨f,z,dist,fun i hi=>⟨(good i hi).1,(good i hi).2.2.1⟩,
    fun i j ij jm=>(good i (by omega)).2.2.2 _ (mono ij jm) (dist j jm).1⟩
#print axioms separated_skeleton
end KiwiLean.R404.Triangular.Shape
