import KiwiLean.S0047.CriticalHookOrdinaryAlgebra
import KiwiLean.S0047.CriticalHookPieriReduction

/-! The precise nonnegative ordinary quadratic form for each layer, together
with its genuine two-adjacent-hook rank interpretation under ordinary
branching and Pieri. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

lemma partition_transpose {n:ℕ} (p:Nat.Partition n) :
    partitionDiagram p.conjugate=(partitionDiagram p).transpose := by
  change YoungDiagram.ofPartition ((YoungDiagram.ofPartition p).transpose.toPartition _)=_
  rw [YoungDiagram.ofPartition_toPartition];rfl

lemma transpose_delta {n:ℕ} (b d:Nat.Partition n) :
    partitionDiagram b=(partitionDiagram d).transpose ↔ d=b.conjugate := by
  rw [←partition_transpose]
  constructor
  · intro E
    have :=congrArg Nat.Partition.conjugate (partitionDiagram_injective E)
    simpa using this.symm
  · intro E;rw [E,Nat.Partition.conjugate_conjugate]

def skewPair {m r:ℕ} (a : Level m r) : ℕ := ∑b:Nat.Partition r,skewWeight a b*skewWeight a b.conjugate
def ordinaryLayer (m r:ℕ) : ℕ := ∑a : Level m r,skewPair a

theorem true_ordinary_layer {m r:ℕ} (hr : r≤(staircase m).card) (E : SkewBranchExpansion m r hr) :
    restrictedRank m r hr true+restrictedRank m r hr false=ordinaryLayer m r := by
  let I:= Level m r × Nat.Partition r
  let c (i:I) := (skewWeight i.1 i.2 : ℂ)
  let A (i:I) := (spechtRep (leftTableau i.1)).character
  let B (i:I) := (spechtRep (partitionTableau i.2)).character
  let mate (i:I) : I := (i.1,i.2.conjugate)
  have matrix (i j:I) :
      chiAvg (fun g=>A i g*A j g*lineWeight false g)*chiAvg (fun g=>B i g*B j g*lineWeight true g) =
      if j=mate i then (1:ℂ) else 0 := by
    change chiAvg (fun g=>(spechtRep _).character g*(spechtRep _).character g*lineWeight false g) *
      chiAvg (fun g=>(spechtRep _).character g*(spechtRep _).character g*lineWeight true g) = _
    rw [right_pair,right_pair]
    have L : i.1.val=j.1.val ↔ j.1=i.1 := ⟨fun e=>Subtype.ext e.symm,fun e=>congrArg Subtype.val e.symm⟩
    simp only [Bool.false_eq_true,ite_false,ite_true,L,transpose_delta]
    by_cases h1:j.1=i.1 <;> by_cases h2:j.2=i.2.conjugate
    · have h3:j=mate i:=Prod.ext h1 h2;simp only [ite_eq_left h1,ite_eq_left h2,ite_eq_left h3,mul_one]
    · have h3:j≠mate i:=fun ee=>h2 (congrArg Prod.snd ee);simp [h1,h2,h3]
    · have h3:j≠mate i:=fun ee=>h1 (show j.1 = (mate i).1 from congrArg Prod.fst ee);simp [h1,h2,h3]
    · have h3:j≠mate i:=fun ee=>h1 (show j.1 = (mate i).1 from congrArg Prod.fst ee);simp [h1,h2,h3]
  have weights (u:PermN ((staircase m).card-r) × PermN r) :
      (restrictedStair m r hr).character u=∑i:I,c i*A i u.1*B i u.2 := by
    rw [E u,Fintype.sum_prod_type]
  have T : (restrictedRank m r hr true:ℂ)+(restrictedRank m r hr false:ℂ)=
       ∑i:I,c i*c (mate i) := by
    calc
      _ = chiAvg (fun u:PermN ((staircase m).card-r) × PermN r=>
            (∑i:I,c i*A i u.1*B i u.2)^2*(lineWeight false u.1*lineWeight true u.2)) := by
          rw [actual_plain_restriction]
          apply congrArg chiAvg;funext u;rw [weights u];simp [lineWeight]
      _ = ∑i:I,∑j:I,(c i*c j)*(if j=mate i then 1 else 0) := by
          rw [average_of_sq_sum]
          apply Finset.sum_congr rfl;intro i _
          apply Finset.sum_congr rfl;intro j _;rw [matrix]
      _ = _ := by
        apply Finset.sum_congr rfl;intro i _
        rw [Finset.sum_eq_single (mate i)]
        · simp
        · intro j _ h; simp [h]
        · simp
  simp only [I,Fintype.sum_prod_type,c,mate] at T
  unfold ordinaryLayer skewPair
  exact_mod_cast T

def ordinaryHook (m r:ℕ) := hookRank m r true+hookRank m r false

theorem ordinary_layer_to_hooks {m r:ℕ} {hm : 1≤m} (hr:r<m)
    (E:SkewBranchExpansion m r (level_bound hm hr).le) (P:HookPieri m hm) :
    ordinaryLayer m r=ordinaryHook m r+(if r=0 then 0 else ordinaryHook m (r-1)) := by
  rw [←true_ordinary_layer _ E,P r hr true,P r hr false]
  unfold ordinaryHook
  split <;> omega

#print axioms true_ordinary_layer
#print axioms ordinary_layer_to_hooks
end
end KiwiLean.S0047.CriticalHook
