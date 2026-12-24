import KiwiLean.S0047.CriticalHookRestoreFactor
import KiwiLean.S0047.CriticalHookYoungPairing
import KiwiLean.S0047.CriticalHookOrdinaryLayer
import KiwiLean.S0047.CriticalHookPieriShapes
import KiwiLean.S0047.SignMultiplicityLocation

/-! The remaining inputs to the exceptional all-size hook are literal
representation-theoretic identities. One ordinary restriction formula and
one isolated-corner induction step suffice alongside the unsigned Pieri
coefficient. The factorial floor, sign-twisted adjunction, multi-corner
factorization, and full two-sector conclusion are derived, not hypotheses. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
open YoungGraph
noncomputable section
open scoped Classical

def coeffVec {n:ℕ} (f:Nat.Partition n→ℕ) : Vec :=
  ∑b:Nat.Partition n,f b • atom (partitionDiagram b)

lemma coeffVec_value {n:ℕ} (f:Nat.Partition n→ℕ) (j:Nat.Partition n) :
    coeffVec f (partitionDiagram j)=f j := by
  rw [coeffVec,Finsupp.finsetSum_apply,Finset.sum_eq_single j]
  · simp [atom,Finsupp.smul_single]
  · intro p _ h
    have ne: partitionDiagram p≠partitionDiagram j := fun e=>h (partitionDiagram_injective e)
    simp [atom,Finsupp.smul_single,ne]
  · simp

lemma twist_coeffVec {n:ℕ} (f:Nat.Partition n→ℕ) : twist (coeffVec f) (coeffVec f)=∑j:Nat.Partition n,f j*f j.conjugate := by
  change twist (∑j:Nat.Partition n,f j • atom (partitionDiagram j)) (coeffVec f)=_
  rw [map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl;intro j _
  simp only [map_nsmul,LinearMap.smul_apply,twist_atom_left,←partition_transpose,coeffVec_value,nsmul_eq_mul]
  rfl

def retainedVector (m:ℕ) (p:YoungDiagram) : Vec :=
  if h:p≤staircase m then coeffVec (skewWeight (⟨p,h,rfl⟩ : Level m (deleted m p).card)) else 0

lemma retainedVector_eq {m r:ℕ} (a:Level m r) :
    retainedVector m a.val=coeffVec (skewWeight a) := by
  rcases a with ⟨p,h,e⟩
  subst r
  simp [retainedVector,h]

lemma literal_layer (m r:ℕ) :
    (∑a:Level m r,twist (retainedVector m a.val) (retainedVector m a.val))=ordinaryLayer m r := by
  apply Finset.sum_congr rfl;intro a _
  rw [retainedVector_eq,twist_coeffVec];rfl

theorem sign_hook_zero {m:ℕ} (hm:1≤m) : ordinaryHook m 0=1 := by
  let N := (staircase m).card
  have h : 0<N := level_bound hm (by omega)
  let t:=partitionTableau (conjugateHook N 0 h)
  have w : (partitionDiagram (conjugateHook N 0 h)).rowLen 0=1 := by
    change (YoungDiagram.ofPartition _).rowLen 0=1
    rw [hook_row];simp
  have G:=self_conjugate_sign_location (staircase_transpose m) (stairTableau m) t w
  have hn : 0 < (staircase m).card := h
  simp [ordinaryHook,hookRank,hn]
  change signedMultiplicity (stairTableau m) t true+signedMultiplicity (stairTableau m) t false=1
  cases e:signFlip (staircase m) <;> simp [e] at G <;> omega

/-- Only one local structural input: adding an isolated box in the actual skew
Specht module induces the usual ordinary one-box branching on its coefficients. -/
def SkewBoxInduction (m:ℕ) : Prop :=
  ∀r,r+1<m→∀p:Level m r,∀q:Level m (r+1),Link p q → retainedVector m q.val=U (retainedVector m p.val)

theorem critical_from_ordinary_and_one_box {m:ℕ} (hm:8≤m)
    (decomp:∀r (hr:r<m),SkewBranchExpansion m r (level_bound (by omega) hr).le)
    (pieri:HookPieri m (by omega)) (isolatedStep:SkewBoxInduction m) :
    0<hookRank m (m-1) true ∧ 0<hookRank m (m-1) false := by
  have hm' : 1≤m := by omega
  have zero : ordinaryLayer m 0=ordinaryHook m 0 := by
    simpa using ordinary_layer_to_hooks (hm:=hm') (r:=0) (by omega) (decomp 0 (by omega)) pieri
  apply genuine_critical_from_branching hm decomp pieri
  apply hook_floor_concrete (by omega) (retainedVector m) (ordinaryHook m)
  · rw [literal_layer,zero,sign_hook_zero hm']
  · rw [literal_layer,zero]
  · intro r hr
    rw [literal_layer]
    simpa using ordinary_layer_to_hooks (r:=r+1) hr (decomp _ hr) pieri
  · exact isolatedStep
  · intro r hr p
    exact isolated_factor_from_edges (retainedVector m) U isolatedStep r (by omega) p

#print axioms sign_hook_zero
#print axioms critical_from_ordinary_and_one_box
end
end KiwiLean.S0047.CriticalHook
