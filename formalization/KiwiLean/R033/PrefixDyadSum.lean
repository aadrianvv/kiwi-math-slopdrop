import KiwiLean.R033.DyadCoordinates
/-! Read any original prefix by the actual dyadic blocks containing its sites.
A cutoff through a block does not introduce an extra endpoint site. -/
set_option autoImplicit false
namespace KiwiLean.R033
open Finset
theorem prefix_dyad_total (N:ℕ)(f:ℕ→ℝ):
    (∑j∈range (firstDyadSite N),f j)=
    ∑i∈range N,∑v:Fin ((2^i)*2),f (firstDyadSite i+v.val):=by
  induction N with
  | zero=>simp [firstDyadSite]
  | succ N ih=>
    rw [firstDyad_next,Finset.sum_range_add,Finset.sum_range_succ,←ih,
        Fin.sum_univ_eq_sum_range (fun j=>f (firstDyadSite N+j))]

theorem prefix_dyad_filter (N H:ℕ)(cap:H≤firstDyadSite N)(f:ℕ→ℝ):
    (∑j∈range H,f j)=∑i∈range N,∑v:Fin ((2^i)*2),
      if firstDyadSite i+v.val<H then f (firstDyadSite i+v.val) else 0:=by
  let g:=fun j=>if j<H then f j else 0
  have E:(∑j∈range H,f j)=(∑j∈range H,g j):=by
    apply Finset.sum_congr rfl;intro j hj
    exact (ite_eq_left (Finset.mem_range.mp hj)).symm
  have T:(∑j∈range H,g j)=(∑j∈range (firstDyadSite N),g j):=by
    apply Finset.sum_subset (Finset.range_mono cap)
    intro j _ hj
    exact ite_eq_right (fun m=>hj (Finset.mem_range.mpr m))
  exact E.trans (T.trans (prefix_dyad_total N g))

theorem first_dyad_even (i:ℕ):Even (firstDyadSite i):=by
  unfold firstDyadSite;refine ⟨2^i-1,?_⟩
  have pos:0<(2:ℕ)^i:=by positivity
  omega

theorem first_dyad_pow {s:ℝ}(hs:s^2=1)(i j:ℕ):s^(firstDyadSite i+j)=s^j:=by
  obtain ⟨k,h⟩:=first_dyad_even i
  rw [pow_add,show firstDyadSite i=2*k by omega,pow_mul,hs,one_pow,one_mul]

#print axioms prefix_dyad_filter
end KiwiLean.R033
