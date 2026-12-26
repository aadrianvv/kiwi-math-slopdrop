import KiwiLean.S0047.FinitePieriRowGate
import TauCeti.Combinatorics.Young.HookLength.Basic

/-! A true finite partition carries its own nonconstant first-row sentinel.
No half-degree hypothesis or assumption of linear independence of artificial tags is needed. -/
namespace KiwiLean.S0047.BlockSkew.Pieri
open Finset YoungDiagram
noncomputable section
open scoped Classical
variable {A : Type*} [AddCommGroup A]

private theorem at_shape (n : ℕ) (v t : List ℕ) (fit : Below (n-v.sum) v) (a : A) :
  vertical v (fun q=>gate a (n-t.sum) q t)=if v=t then a else 0 := by
  by_cases h : v.sum<t.sum
  · have ne : v≠t:=fun e=>(lt_irrefl _) (e ▸ h)
    rw [ite_eq_right ne]
    exact vertical_zero_of_mass v _ fun q hq=>gate_zero_of_mass _ _ _ a (lt_of_le_of_lt hq h)
  · exact vertical_gate _ _ _ (below_mono (by omega : n-v.sum≤n-t.sum) v fit) a

private theorem sum_read (μ : YoungDiagram) (i L : ℕ) :
    (read μ i L).sum=∑j∈range L,μ.rowLen (i+j) := by
  induction L generalizing i with
  | zero=>simp [read]
  | succ L ih=>
    rw [read,List.sum_cons,ih,Finset.sum_range_succ',Nat.add_zero,add_comm]
    apply congrArg (· + μ.rowLen i)
    apply Finset.sum_congr rfl
    intro j _
    congr 1; omega

private theorem read_values (μ ν : YoungDiagram) (i L : ℕ) (H : read μ i L=read ν i L) :
  ∀j<L,μ.rowLen (i+j)=ν.rowLen (i+j) := by
  induction L generalizing i with
  | zero=>simp
  | succ L ih=>
    have E:=List.cons.inj H
    intro j hj
    cases j with
    | zero=>simpa using E.1
    | succ j=>simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (i+1) E.2 j (by omega)

private theorem read_below (μ : YoungDiagram) (i L : ℕ) (u : ℕ) (e : μ.rowLen i≤u) :
    Below u (read μ i L) := by
  induction L generalizing i u with
  | zero=>trivial
  | succ L ih=>exact ⟨e,ih (i+1) _ (μ.rowLen_anti i (i+1) (Nat.le_succ _))⟩

abbrev tailTag {n : ℕ} (p : n.Partition) := read (ofPartition p) 1 (n+1)

private theorem hgt {n : ℕ} (p : n.Partition) : (ofPartition p).colLen 0≤n+1 := by
  have E:=(ofPartition p).rowLen_zero_add_colLen_zero_le
  rw [card_ofPartition] at E
  omega

private theorem sentinel {n : ℕ} (p : n.Partition) : (ofPartition p).rowLen 0=n-(tailTag p).sum := by
  have C:=card_eq_sum_range_rowLen (ofPartition p) (N:=(n+1)+1) (by have:=hgt p;omega)
  rw [card_ofPartition,Finset.sum_range_succ'] at C
  change _=n-(read (ofPartition p) 1 (n+1)).sum
  rw [sum_read]
  simp only [Nat.add_comm 1] at *
  omega

private theorem unique_tag {n : ℕ} : Function.Injective (tailTag (n:=n)) := by
  intro p v H
  apply ofPartition_injective
  have rows (i : ℕ) : (ofPartition p).rowLen i=(ofPartition v).rowLen i := by
    cases i with
    | zero=>rw [sentinel p,sentinel v,H]
    | succ j=>
      by_cases hj : j<n+1
      · have E:=read_values _ _ 1 (n+1) H j hj
        simpa [Nat.add_comm] using E
      · rw [rowLen_eq_zero_of_colLen_le (by have:=hgt p;omega),
          rowLen_eq_zero_of_colLen_le (by have:=hgt v;omega)]
  exact le_antisymm (le_of_forall_rowLen_le fun i=>(rows i).le) (le_of_forall_rowLen_le fun i=>(rows i).ge)

def observedBill {n : ℕ} (f : n.Partition→A) (q : List ℕ) :=
    ∑l : n.Partition,gate (f l) ((ofPartition l).rowLen 0) q (tailTag l)

/-- On any literal small shape, the gate bill counts precisely all true interlacing outputs. -/
theorem observed_actual {n : ℕ} (f : n.Partition→A) (v : YoungDiagram) (hv : v.colLen 0≤n+1) :
  observedBill f (read v 0 (n+1))=∑l : n.Partition with (ofPartition l).InterlacedBy v,f l := by
  rw [observedBill,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  exact true_interlacing_gate _ _ _ (by have:=hgt p;omega) hv _

/-- The diagonal coefficient is the value at the original Young diagram, with no tag collision. -/
theorem true_pieri_inverse {n : ℕ} (f : n.Partition→A) (p : n.Partition) :
    vertical (tailTag p) (observedBill f)=f p := by
  change vertical (tailTag p) (fun q=>∑l : n.Partition,gate (f l) ((ofPartition l).rowLen 0) q (tailTag l))=_
  rw [vertical_sum]
  have fit : Below (n-(tailTag p).sum) (tailTag p) := by
    rw [←sentinel p]
    exact read_below _ 1 _ _ ((ofPartition p).rowLen_anti 0 1 (by decide))
  have E (l : n.Partition) : vertical (tailTag p) (fun q=>gate (f l) ((ofPartition l).rowLen 0) q (tailTag l))=
      if p=l then f l else 0 := by
    rw [sentinel l,at_shape _ _ _ fit]
    simp only [unique_tag.eq_iff]
  simp only [E,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

#print axioms observed_actual
#print axioms true_pieri_inverse
end
end KiwiLean.S0047.BlockSkew.Pieri
