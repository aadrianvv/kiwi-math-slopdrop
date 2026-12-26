import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Find
import Mathlib.Tactic
/-! # The finite real-monodromy lemma, by two involutions
Peter Müller, *Decompositions of rational functions over real and complex numbers
and a question about invariant curves*, arXiv:1502.07336,
Prop. 1.6. We use the involution with a unique fixed point on the fibre.
The orbit of its product with a conjugate has odd period at that point.
Its midpoint gives a representative reversed by conjugation. This proves
block rigidity without finding a real Lüroth generator. -/
namespace KiwiLean.R405
open Equiv
noncomputable section

private theorem odd_period_at_unique_fixed {Ω : Type*} [Finite Ω] (t u : Perm Ω) (o : Ω)
    (to' : t o = o) (uniq : ∀ x : Ω, t x = x → x = o)
    (rev : t*u*t⁻¹ = u⁻¹) : ∃ m : ℕ, (u^(m+1+m)) o = o := by
  classical
  have H (k : ℕ) : t*(u^k)*t⁻¹ = (u^k)⁻¹ := by
    change (MulAut.conj t) (u^k) = _
    rw [map_pow, MulAut.conj_apply, rev, inv_pow]
  have atO (k : ℕ) : t ((u^k) o) = (u^k)⁻¹ o := by
    have inv0 : t.symm o = o := (Perm.inv_eq_iff_eq.mpr to'.symm : t⁻¹ o=o)
    have e := congrArg (fun (v : Perm Ω) => v o) (H k)
    simpa only [Perm.mul_apply, Perm.inv_def, inv0] using e
  have periods : ∃ k : ℕ, 0 < k ∧ (u^k) o = o :=
    ⟨orderOf u, orderOf_pos u, by rw [pow_orderOf_eq_one]; rfl⟩
  let n := Nat.find periods
  obtain ⟨hn, hper⟩ := Nat.find_spec periods
  have minimal {j : ℕ} (hj : 0 < j) (per : (u^j) o = o) : n ≤ j :=
    Nat.find_min' periods ⟨hj,per⟩
  have hn' : 0 < n := hn
  have hper' : (u^n) o = o := hper
  let m := n / 2
  by_cases even : n = m+m
  · have hm : 0 < m := by omega
    have sq : (u^m) ((u^m) o) = o := by
      rw [← Perm.mul_apply, ← pow_add, ← even, hper']
    have fixed : t ((u^m) o) = (u^m) o := (atO m).trans (Perm.inv_eq_iff_eq.mpr sq.symm)
    have le := minimal hm (uniq _ fixed)
    omega
  · refine ⟨m, ?_⟩
    have e : m+1+m=n := by dsimp [m] at *; omega
    simpa only [e] using hper'

/-- The representative is a power of the product of two reflections. In
particular it lies in the prescribed monodromy group, not just its normalizer. -/
theorem reversed_orbit_representative {Ω : Type*} [Finite Ω] (G : Subgroup (Perm Ω))
    (t : Perm Ω) (o : Ω) (ht : t*t=1) (to' : t o=o)
    (uniq : ∀ x : Ω, t x = x → x = o)
    (norm : ∀ k ∈ G, t*k*t⁻¹∈G) (g : Perm Ω) (hg : g∈G) :
    ∃ h ∈ G, h o=g o ∧ t*h*t⁻¹=h⁻¹ := by
  classical
  let s := g*t*g⁻¹
  let u := s*t
  have ht' : t⁻¹=t := inv_eq_of_mul_eq_one_right ht
  have hs : s⁻¹=s := by simp only [s, mul_inv_rev, inv_inv, ht', mul_assoc]
  have ur : t*u*t⁻¹=u⁻¹ := by
    calc t*u*t⁻¹=t*s := by simp [u,mul_assoc]
         _=u⁻¹ := by simp only [u,mul_inv_rev,ht',hs]
  have ug : u ∈ G := by
    rw [show u=g*(t*g⁻¹*t⁻¹) by simp only [u,s,ht',mul_assoc]]
    exact G.mul_mem hg (norm _ (G.inv_mem hg))
  obtain ⟨m, mp⟩ := odd_period_at_unique_fixed t u o to' uniq ur
  let h := u^(m+1)
  have hr : t*h*t⁻¹=h⁻¹ := by
    change (MulAut.conj t) (u^(m+1))=_
    rw [map_pow, MulAut.conj_apply, ur, inv_pow]
  have ho : t (h o)=h⁻¹ o := by
    have inv0:t.symm o=o := (Perm.inv_eq_iff_eq.mpr to'.symm : t⁻¹ o=o)
    have e:=congrArg (fun (v:Perm Ω)=>v o) hr
    simpa only [Perm.mul_apply,Perm.inv_def,inv0] using e
  have hi : h⁻¹ o=(u^m) o := Perm.inv_eq_iff_eq.mpr (by
    change o=(u^(m+1)) ((u^m) o)
    rw [←Perm.mul_apply,←pow_add,mp])
  have so : s (h o)=h o := by
    calc s (h o) = (u*t) (h o) := congrArg (fun v:Perm Ω=> v (h o)) (show s=u*t by simp only [u,mul_assoc,ht,mul_one])
         _=u ((u^m) o) := congrArg u (ho.trans hi)
         _=(u^(m+1)) o := by rw [pow_succ']; rfl
         _=h o := rfl
  have fixed : t (g⁻¹ (h o))=g⁻¹ (h o) := by
    have e:=congrArg (fun x=>g⁻¹ x) so
    simpa only [s,Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_apply] using e
  exact ⟨h,G.pow_mem ug _,(Perm.inv_eq_iff_eq.mp (uniq _ fixed)),hr⟩

/-- All intermediate fibre stabilizers descend through complex conjugation
(Müller, Prop. 1.6). No transitivity is needed outside the marked orbit. -/
theorem real_monodromy_intermediate {Ω : Type*} [Finite Ω] (G M : Subgroup (Perm Ω))
    (sub : M≤G) (t : Perm Ω) (o : Ω) (ht : t*t=1) (to' : t o=o)
    (uniq : ∀ x : Ω, t x=x → x=o)
    (norm : ∀ k ∈ G, t*k*t⁻¹∈G)
    (stab : ∀ k ∈ G, k o=o → k∈M) (g : Perm Ω) :
    t*g*t⁻¹∈M ↔ g∈M := by
  have ti:t⁻¹=t:=inv_eq_of_mul_eq_one_right ht
  have forward (k:Perm Ω) (hk:k∈M) : t*k*t⁻¹∈M := by
    obtain ⟨h,hG,ho,rev⟩:=reversed_orbit_representative G t o ht to' uniq norm k (sub hk)
    let v:=h⁻¹*k
    have vo : v o=o := by simp only [v,Perm.mul_apply,←ho,Perm.inv_def,Equiv.symm_apply_apply]
    have vG : v∈G:=G.mul_mem (G.inv_mem hG) (sub hk)
    have vM := stab v vG vo
    have hM : h∈M := by
      rw [show h=k*v⁻¹ by simp only [v,mul_inv_rev,inv_inv,mul_inv_cancel_left]]
      exact M.mul_mem hk (M.inv_mem vM)
    have tvM : t*v*t⁻¹∈M := by
      apply stab _ (norm _ vG)
      simp only [Perm.mul_apply,ti,to',vo]
    have eq : t*k*t⁻¹=(t*h*t⁻¹)*(t*v*t⁻¹) := by simp only [v,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]
    rw [eq,rev]
    exact M.mul_mem (M.inv_mem hM) tvM
  refine ⟨fun h=>?_,forward g⟩
  have z:=forward _ h
  have round:t*(t*g*t⁻¹)*t⁻¹=g := by
    calc t*(t*g*t⁻¹)*t⁻¹=(t*t)*g*(t*t)⁻¹:=by group
         _=g:=by rw [ht]; simp
  simpa only [round] using z

/-- Every invariant equivalence relation on a transitive geometric fibre is
conjugation-stable, including one defined by equality of two holomorphic
sheet germs. This formulation avoids any function-field generator choices. -/
theorem real_monodromy_blocks {Ω : Type*} [Finite Ω] (G : Subgroup (Perm Ω))
    (t : Perm Ω) (o : Ω) (ht : t*t=1) (to' : t o=o)
    (uniq : ∀ x : Ω, t x=x → x=o) (norm : ∀ k∈G,t*k*t⁻¹∈G)
    (trans : ∀x:Ω,∃k∈G,k o=x)
    (E:Setoid Ω) (inv : ∀ k∈G,∀a b, E.r a b → E.r (k a) (k b)) :
    ∀a b, E.r (t a) (t b) ↔ E.r a b := by
  have ti:t⁻¹=t:=inv_eq_of_mul_eq_one_right ht
  have atO {y:Ω} (rel:E.r o y) : E.r o (t y) := by
    obtain ⟨g,hg,rfl⟩:=trans y
    obtain ⟨h,hg',ho,rev⟩:=reversed_orbit_representative G t o ht to' uniq norm g hg
    rw [←ho] at rel ⊢
    have rel' := inv _ (G.inv_mem hg') o (h o) rel
    have orient : t (h o)=h⁻¹ o := by
      have inv0:t.symm o=o := (Perm.inv_eq_iff_eq.mpr to'.symm : t⁻¹ o=o)
      have e:=congrArg (fun (v:Perm Ω)=>v o) rev
      simpa only [Perm.mul_apply,Perm.inv_def,inv0] using e
    simpa only [orient,Perm.inv_def,Equiv.symm_apply_apply] using E.symm rel'
  have all' {a b:Ω} (rel:E.r a b) : E.r (t a) (t b) := by
    obtain ⟨k,hk,rfl⟩:=trans a
    have R:=inv _ (G.inv_mem hk) (k o) b rel
    have S:=atO (y:=k⁻¹ b) (by simpa only [Perm.inv_def,Equiv.symm_apply_apply] using R)
    have T:=inv _ (norm _ hk) o (t (k⁻¹ b)) S
    have toinv : t.symm o=o := by change t⁻¹ o=o; rw [ti,to']
    simpa only [Perm.mul_apply,Perm.inv_def,toinv,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using T
  have tt (a:Ω): t (t a)=a := by simpa only [Perm.mul_apply,Perm.one_apply] using congrArg (fun (p:Perm Ω)=>p a) ht
  exact fun a b=>⟨fun h=>by simpa only [tt] using all' h, fun h=>all' h⟩

#print axioms reversed_orbit_representative
#print axioms real_monodromy_intermediate
#print axioms real_monodromy_blocks
end
end KiwiLean.R405
