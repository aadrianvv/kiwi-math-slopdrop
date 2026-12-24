import KiwiLean.P25b.SampleStrip

/-! R408 §6. The sampled record path inherits all its products and
steps from the actual concatenations of strips. The repeated record
lemma then forces an eligible triple. -/

namespace KiwiLean.P25b.Surgery.Picture
open Normalize Finset Forward
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {Q : Finset (Products P)}
    {N : ℕ} {t : Picture Q N} {k : ℕ}

private theorem sampled_step {M : Type*} [Monoid M] {n : ℕ} (f : ℕ → M)
    {i : ℕ} (hi : i < n) :
    (chain (List.ofFn (fun j : Fin n => f j))).seg i (i+1) = f i := by
  let xs := List.ofFn (fun j : Fin n => f j)
  have short : i < xs.length := by simpa [xs]
  have ok : i ≤ (xs.take i).length := by simp [short.le]
  change ((xs.take (i+1)).drop i).prod = f i
  rw [List.take_succ_eq_append_getElem short,List.drop_append_of_le_length ok,
    List.drop_take,Nat.sub_self,List.take_zero]
  simp [xs]

variable [DecidableEq α] {ops : Finset (Branch (Colours P))}

theorem stretch_le (hk : k < N) (v : Live ops t)
    (tr : AllNodes (fun x => ¬ Eligible k x) t) (rd : AllNodes (fun x => ¬ Reducible x) t) :
    stretch k t ≤ 3 * threshold Q N + 5 := by
  by_contra! long
  let n := threshold Q N
  obtain ⟨s,L,U,root,lev,links⟩ := sample n rd long
  let f := fun i => Context.prod (L i)
  let p := chain (List.ofFn (fun j : Fin n => f j))
  have edge (i : ℕ) (hi : i < n) : p.seg i (i+1) = Context.prod (L i) :=
    sampled_step f hi
  have reach (i : ℕ) (hi : i ≤ n) : ∃ M, Strip k t (s i) M := by
    induction i with
    | zero => exact ⟨_,root⟩
    | succ i ih =>
      obtain ⟨M,way⟩ := ih (by omega)
      exact ⟨_,way.append (links i hi).1⟩
  have block (i j : ℕ) (ij : i < j) (hj : j ≤ n) :
      ∃ M, Strip k (s i) (s j) M ∧ (s j).branches < (s i).branches ∧
        Context.prod M = p.seg i j := by
    induction j,ij using Nat.le_induction with
    | base =>
      obtain ⟨a,b⟩ := links i hj
      exact ⟨_,a,b,(edge i hj).symm⟩
    | succ j ij ih =>
      obtain ⟨M,a,b,c⟩ := ih (by omega)
      obtain ⟨d,e⟩ := links j hj
      exact ⟨_,a.append d,e.trans b,by
        rw [Context.prod_append,c,←edge j hj,p.add (by omega : i ≤ j) (Nat.le_succ j)]⟩
  have steps (i j : ℕ) (ij : i < j) (hj : j ≤ n) :
      Step (s i).top (s j).top (p.seg i j) := by
    obtain ⟨M,a,b,c⟩ := block i j ij hj
    obtain ⟨_,way⟩ := reach i (by omega)
    rw [← c]
    exact a.step (way.to_end v) (lev _ (by omega)) (lev _ hj) b
  obtain ⟨a,b,c,d,e,ab,bc,cd,dh,u,w,z,l,m,r,_,idem,_⟩ :=
    loop p (fun i => (s i).top) ⟨k,hk⟩ (fun i hi => Fin.ext (lev _ hi)) steps
  change d < n at dh
  obtain ⟨_,way⟩ := reach a (by omega)
  obtain ⟨l',p₁,q₁,s₁⟩ := block a b (by omega) (by omega)
  obtain ⟨m',p₂,q₂,s₂⟩ := block b c (by omega) (by omega)
  obtain ⟨r',p₃,q₃,s₃⟩ := block c d (by omega) (by omega)
  exact (way.all tr).here ⟨_,_,_,_,_,_,_,p₁,p₂,p₃,lev _ (by omega),u,w,z,q₁,q₂,q₃,
    s₁.trans l,s₂.trans m,s₃.trans r,idem⟩

#print axioms stretch_le
end KiwiLean.P25b.Surgery.Picture
