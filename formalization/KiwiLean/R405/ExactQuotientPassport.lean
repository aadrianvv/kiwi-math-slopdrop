import KiwiLean.R405.OrbifoldDefect
/-! # Exact sphere passports from homogeneous power divisibilities and degree
For a proposed spherical quotient there is no need to prove simple roots or
to identify the rotation-group orbits separately. The ordinary sphere
Riemann--Hurwitz formula saturates every pointwise lower bound at once. -/
namespace KiwiLean.R405
open Set
noncomputable section
theorem saturated_quotient_orders {X:Type*} {p:X→X} (H:SphereBranchData p)
    (n:X→ℕ) (fin:(marks n).Finite) (pos:∀x,0<n x)
    (div:∀x,n (p x)∣H.e x) (total:(H.degree:ℝ)*orbChi n fin=2) :
    ∀x,H.e x=n (p x) := by
  classical
  intro x
  let T:=fin.toFinset
  let S:=insert x (H.critical∪T.biUnion H.fiber)
  let c:=fun w:X=>(1:ℝ)-1/n w
  have hoff (w:X) (hw:w∉T):c w=0 :=by
    have e:n w=1 :=by by_contra ng;exact hw (fin.mem_toFinset.mpr ng)
    simp [c,e]
  have cover (w:X) (hw:w∈T):H.fiber w⊆S:=by
    intro z hz
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,hw,hz⟩))
  have hc:H.critical⊆S:=fun z hz=>Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)
  have f:=weighted_fiber_debit H c T S hoff cover
  have r:(∑z∈S,((H.e z:ℝ)-1))=2*H.degree-2 := by
    rw [←H.hurwitz]
    exact (Finset.sum_subset hc fun z _ hz=>by simp [H.unramified z hz]).symm
  have bal:(∑z∈S,((H.e z:ℝ)/n (p z)-1))=0:=by
    have e:(∑z∈S,((H.e z:ℝ)/n (p z)-1)) =
      (∑z∈S,((H.e z:ℝ)-1))-(∑z∈S,(H.e z:ℝ)*c (p z)) :=by
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z _
      dsimp [c]
      ring
    change (H.degree:ℝ)*(2-∑w∈T,c w)=2 at total
    rw [e,r,f]
    linarith
  have nonneg (z:X) : 0≤(H.e z:ℝ)/n (p z)-1 :=by
    have le:n (p z) ≤ H.e z:=Nat.le_of_dvd (H.epos z) (div z)
    have np:(0:ℝ)<n (p z):=by exact_mod_cast pos _
    apply sub_nonneg.mpr
    apply (le_div_iff₀ np).mpr
    simpa only [one_mul] using (show (n (p z):ℝ)≤H.e z by exact_mod_cast le)
  have one: (H.e x:ℝ)/n (p x)-1=0:=(Finset.sum_eq_zero_iff_of_nonneg (fun z _=>nonneg z)).mp bal x (Finset.mem_insert_self _ _)
  have e: (H.e x:ℝ)=(n (p x):ℝ):=by
    have np:(n (p x):ℝ)≠0:=by exact_mod_cast (pos _).ne'
    rw [sub_eq_zero,div_eq_iff np,one_mul] at one
    exact one
  exact_mod_cast e
#print axioms saturated_quotient_orders
end
end KiwiLean.R405