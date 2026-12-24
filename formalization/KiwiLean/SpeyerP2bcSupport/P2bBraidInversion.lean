module

public import KiwiLean.SpeyerP2bcSupport.P2bRootIncidence

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {V : Type*} [DecidableEq V]

def basisCoord (v : V) : V → ℤ := Pi.single v 1

theorem RootArrow.coords_sub (e : RootArrow V) :
    e.coords = basisCoord e.head-basisCoord e.tail := by
  funext v
  by_cases hh : v=e.head <;> by_cases ht : v=e.tail
  · exact (e.distinct (hh.symm.trans ht)).elim
  · subst v
    simp [RootArrow.coords,basisCoord,Pi.single_eq_of_ne ht]
  · subst v
    simp [RootArrow.coords,basisCoord,hh]
  · simp [RootArrow.coords,basisCoord,hh,ht]

variable {n : ℕ}

def braidArrow (p : Equiv.Perm (Fin (n+1))) (i : Fin n) : RootArrow (Fin (n+1)) :=
  ⟨p i.castSucc,p i.succ,fun h => by
    have H := congrArg Fin.val (p.injective h)
    simp only [Fin.val_castSucc,Fin.val_succ] at H
    omega⟩

theorem adjacent_inversion_of_different (p q : Equiv.Perm (Fin (n+1))) (hne : p≠q) :
    ∃ i : Fin n, q.symm (p i.succ) < q.symm (p i.castSucc) := by
  by_contra h
  have H : StrictMono (fun i => q.symm (p i)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have ne : q.symm (p i.castSucc) ≠ q.symm (p i.succ) := by
      intro he
      have hh := congrArg Fin.val (p.injective (q.symm.injective he))
      simp only [Fin.val_castSucc,Fin.val_succ] at hh
      omega
    exact lt_of_le_of_ne (le_of_not_gt (fun hlt=>h ⟨i,hlt⟩)) ne
  apply hne
  apply Equiv.ext
  intro i
  have E := congrFun H.eq_id i
  change q.symm (p i) = i at E
  exact (q.symm_apply_eq).mp E

theorem braid_positive_path (p : Equiv.Perm (Fin (n+1)))
    (C : AddSubmonoid (Fin (n+1) → ℤ))
    (hC : ∀ i, (braidArrow p i).coords ∈ C)
    (i j : Fin (n+1)) (h : i≤j) : basisCoord (p i)-basisCoord (p j) ∈ C := by
  let m := j.val
  have aux (m : ℕ) : ∀ j : Fin (n+1), j.val=m → i≤j →
      basisCoord (p i)-basisCoord (p j) ∈ C := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hj hij
      by_cases eq : i=j
      · rw [eq,sub_self]; exact C.zero_mem
      have lt : i<j := lt_of_le_of_ne hij eq
      let k : Fin n := ⟨j.val-1,by omega⟩
      have ks : k.succ=j := Fin.ext (by simp [k]; omega)
      have hk : i≤k.castSucc := by
        change i.val≤j.val-1
        exact Nat.le_sub_one_of_lt lt
      have W := ih k.val (by change j.val - 1 < m; omega) k.castSucc rfl hk
      have E := hC k
      rw [RootArrow.coords_sub] at E
      change basisCoord (p k.castSucc)-basisCoord (p k.succ) ∈ C at E
      rw [ks] at E
      have H := C.add_mem W E
      convert H using 1
      abel
  exact aux m j rfl h

theorem chamber_negative_normal_of_different (p q : Equiv.Perm (Fin (n+1)))
    (hne : p≠q) (C : AddSubmonoid (Fin (n+1) → ℤ))
    (hq : ∀ i, (braidArrow q i).coords ∈ C) :
    ∃ i, -(braidArrow p i).coords ∈ C := by
  obtain ⟨i,hi⟩ := adjacent_inversion_of_different p q hne
  refine ⟨i,?_⟩
  have H := braid_positive_path q C hq _ _ hi.le
  rw [q.apply_symm_apply,q.apply_symm_apply] at H
  rw [RootArrow.coords_sub, neg_sub]
  exact H

theorem braid_arrow_leaf_pivot (p : Equiv.Perm (Fin (n+1))) :
    LeafPivot (fun i => (braidArrow p i).coords) := by
  intro S hs
  let i := S.min' hs
  have hi : i ∈ S := S.min'_mem hs
  refine ⟨i,hi,p i.castSucc,Or.inl (by simp [braidArrow,RootArrow.coords]),?_⟩
  intro j hj
  have hn := Finset.ne_of_mem_erase hj
  have ij : i < j := lt_of_le_of_ne (S.min'_le j (Finset.mem_of_mem_erase hj)) (Ne.symm hn)
  have hc : i.castSucc ≠ j.castSucc := fun eq => hn (Fin.castSucc_injective _ eq).symm
  have hh : i.castSucc ≠ j.succ := by
    intro eq
    have H := congrArg Fin.val eq
    have lt : i.val < j.val := ij
    simp only [Fin.val_castSucc,Fin.val_succ] at H
    omega
  simp [braidArrow,RootArrow.coords, hc, hh]

theorem braid_arrow_linearIndependent (p : Equiv.Perm (Fin (n+1))) :
    LinearIndependent ℚ (fun i v => ((braidArrow p i).coords v : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hz (v : Fin (n+1)) :
      (∑ e : Fin n, (c e : ℝ) * ((braidArrow p e).coords v : ℝ)) = 0 := by
    have H := congrFun hc v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at H
    exact_mod_cast H
  have K := leaf_pivot_trivial_kernel (fun i=>(braidArrow p i).coords)
    (braid_arrow_leaf_pivot p) Finset.univ (fun i => (c i : ℝ)) hz i (Finset.mem_univ _)
  exact_mod_cast K

#print axioms adjacent_inversion_of_different
#print axioms chamber_negative_normal_of_different
#print axioms braid_arrow_linearIndependent
end KiwiLean.Speyer.Structure.Cells
