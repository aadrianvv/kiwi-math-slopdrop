import KiwiLean.S0047.FiniteSixAtoms

/-! A finite check for sorted six-row targets. The first five gaps
and last row determine the diagram. We recover the second gap from
the total size, so there is no search over that variable. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

structure SixLabel where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
deriving DecidableEq

def sixLabel (μ : YoungDiagram) : SixLabel :=
  ⟨μ.rowLen 0,μ.rowLen 1,μ.rowLen 2,μ.rowLen 3,μ.rowLen 4,μ.rowLen 5⟩

def sixAll (n g : ℕ) (R : SixLabel → Bool) :=
  (List.range (n/6)).all fun i =>
    let f := i+1
    let N := n-6*f
    (List.range (N/5+1)).all fun j =>
      let e := f+j
      let M := N-5*j
      (List.range (M/4+1)).all fun k =>
        let d := e+k
        let L := M-4*k
        (List.range (L/3+1)).all fun l =>
          let c := d+l
          let K := L-3*l
          (List.range (g+1)).all fun m =>
            let b := c+(K-m)/2
            let a := b+m
            if a+b+c+d+e+f = n ∧ a < max 2 b+g then R ⟨a,b,c,d,e,f⟩ else true

set_option maxHeartbeats 0 in
lemma six_all_at {n g : ℕ} {R : SixLabel → Bool} (all : sixAll n g R = true)
    {μ : YoungDiagram} (size : μ.card = n) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+g) : R (sixLabel μ) = true := by
  have H := μ.rowLen_anti 0 1 (by decide)
  have K := μ.rowLen_anti 1 2 (by decide)
  have L := μ.rowLen_anti 2 3 (by decide)
  have M := μ.rowLen_anti 3 4 (by decide)
  have N := μ.rowLen_anti 4 5 (by decide)
  have P := mem_iff_lt_rowLen.mp (show (5,0) ∈ μ from mem_iff_lt_colLen.mpr (by omega))
  have E := rowPrefix_eq_card μ height.le
  simp only [rowPrefix,sum_range_succ,sum_range_zero,size,zero_add] at E
  let i := μ.rowLen 5 - 1
  let j := μ.rowLen 4 - μ.rowLen 5
  let k := μ.rowLen 3 - μ.rowLen 4
  let l := μ.rowLen 2 - μ.rowLen 3
  let m := μ.rowLen 0 - μ.rowLen 1
  unfold sixAll at all
  have A := List.all_eq_true.mp all i (List.mem_range.mpr (by unfold i;omega))
  dsimp only at A
  have B := List.all_eq_true.mp A j (List.mem_range.mpr (by unfold j i;omega))
  have C := List.all_eq_true.mp B k (List.mem_range.mpr (by unfold k j i;omega))
  have D := List.all_eq_true.mp C l (List.mem_range.mpr (by unfold l k j i;omega))
  have F := List.all_eq_true.mp D m (List.mem_range.mpr (by unfold m;omega))
  have b : μ.rowLen 2 + (n-6*μ.rowLen 5-5*j-4*k-3*l-m)/2 = μ.rowLen 1 := by
    unfold j k l m
    omega
  rw [show i+1=μ.rowLen 5 by unfold i;omega,show μ.rowLen 5+j=μ.rowLen 4 by unfold j;omega,
      show μ.rowLen 4+k=μ.rowLen 3 by unfold k;omega,show μ.rowLen 3+l=μ.rowLen 2 by unfold l;omega,
      b,show μ.rowLen 1+m=μ.rowLen 0 by unfold m;omega,ite_eq_left ⟨E,thin⟩] at F
  exact F

#print axioms six_all_at
end
end KiwiLean.S0047.FiniteCore
