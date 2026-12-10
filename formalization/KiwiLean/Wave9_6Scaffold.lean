module

public import KiwiLean.Wave9_6EmbedUniform
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Greedy embedding of short scaffolds. Candidate sets belong to vertex
occurrences, so different occurrences may have the same ambient cluster. -/
public section
namespace KiwiLean.Wave9_6
open Finset
variable {I V : Type*} [DecidableEq I] [Nonempty V]

/-- Embed the remaining scaffold vertices, avoiding an existing forbidden set.
Each future neighbour consumes one candidate-size level. -/
private theorem scaffold_aux (D : I → Finset I) (dSym : ∀ i j, j ∈ D i ↔ i ∈ D j)
    (dLoop : ∀ i, i ∉ D i) (dTwo : ∀ i, (D i).card ≤ 2)
    (E : I → I → V → V → Prop) [∀ i j, DecidableRel (E i j)]
    (eSym : ∀ i j a b, E i j a b ↔ E j i b a)
    (pool : I → Finset V) (size : ℕ → ℕ) (mon : Monotone size) (e M : ℕ)
    (hbase : M+2*e < size 0)
    (typ : ∀ i j, j ∈ D i → ∀ k < 2, ∀ Y ⊆ pool j, size (k+1) ≤ Y.card →
      ((pool i).filter (fun v => ((Y.filter (E i j v)).card < size k))).card ≤ e)
    (U : Finset I) (F : Finset V) (C : I → Finset V) (hbudget : F.card + U.card ≤ M)
    (hc : ∀ j ∈ U, C j ⊆ pool j)
    (hs : ∀ j ∈ U, size ((D j ∩ U).card) ≤ (C j).card) :
    ∃ f : I → V, Set.InjOn f U ∧ (∀ j ∈ U, f j ∈ C j ∧ f j ∉ F) ∧
      ∀ i ∈ U, ∀ j ∈ U, j ∈ D i → E i j (f i) (f j) := by
  classical
  by_cases empty : U = ∅
  · subst U; exact ⟨fun _ => Classical.choice inferInstance,by simp,by simp,by simp⟩
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  let U' := U.erase x
  let future := (D x) ∩ U'
  let bad (j : I) := (pool x).filter (fun v =>
    (((C j).filter (E x j v)).card < size ((D j ∩ U').card)))
  have diff (j : I) (hj : j ∈ D x) :
      (D j ∩ U').card+1 = (D j ∩ U).card := by
    have h : D j ∩ U' = (D j ∩ U).erase x := by ext; simp only [U',mem_inter,mem_erase]; tauto
    rw [h,card_erase_add_one (mem_inter.mpr ⟨(dSym x j).mp hj,hx⟩)]
  have small (j : I) (hj : j ∈ future) : (bad j).card ≤ e := by
    obtain ⟨hne,hj'⟩ := mem_inter.mp hj
    have hjU := mem_of_mem_erase hj'
    have eq := diff j hne
    have hd := (card_le_card (inter_subset_left : D j ∩ U ⊆ D j)).trans (dTwo j)
    exact typ x j hne _ (by omega) _ (hc j hjU) (eq ▸ hs j hjU)
  let excluded := F ∪ future.biUnion bad
  have exc : excluded.card ≤ M+2*e := by
    have hd := (card_le_card (inter_subset_left : future ⊆ D x)).trans (dTwo x)
    have hb := card_biUnion_le_card_mul future bad e small
    exact (card_union_le ..).trans (Nat.add_le_add (by omega) (hb.trans (Nat.mul_le_mul_right _ hd)))
  obtain ⟨v,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card
    (exc.trans_lt (hbase.trans_le ((mon (Nat.zero_le _)).trans (hs x hx))))
  have safe : v ∉ F := fun h => hv' (mem_union_left _ h)
  let C' (j : I) := if j ∈ D x then (C j).filter (E x j v) else C j
  have sub (j : I) : C' j ⊆ C j := by dsimp [C']; split <;> simp
  have hsize (j : I) (hj : j ∈ U') : size ((D j ∩ U').card) ≤ (C' j).card := by
    have hjU := mem_of_mem_erase hj
    by_cases hd : j ∈ D x
    · simp only [C',ite_eq_left hd]
      by_contra! hf
      apply hv'
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_inter.mpr ⟨hd,hj⟩,mem_filter.mpr ⟨hc x hx hv,hf⟩⟩)
    · simp only [C',ite_eq_right hd]
      exact (mon (card_le_card (inter_subset_inter_left (erase_subset ..)))).trans (hs j hjU)
  obtain ⟨f,inj,hf,he⟩ := scaffold_aux D dSym dLoop dTwo E eSym pool size mon e M hbase typ
    U' (insert v F) C' (by rw [card_insert_of_notMem safe]; have := card_erase_add_one hx; dsimp [U']; omega)
    (fun j hj => (sub j).trans (hc j (mem_of_mem_erase hj))) hsize
  let g (j : I) := if j = x then v else f j
  have other {j} (hj : j ∈ U) (hn : j ≠ x) : j ∈ U' := mem_erase.mpr ⟨hn,hj⟩
  have nev {j} (hj : j ∈ U') : f j ≠ v := fun e => (hf j hj).2 (by simp [e])
  have forward (j : I) (hj : j ∈ U') (hd : j ∈ D x) : E x j v (f j) := by
    have h := (hf j hj).1
    simp only [C',ite_eq_left hd,mem_filter] at h
    exact h.2
  refine ⟨g,?_,?_,?_⟩
  · intro i hi j hj eq
    by_cases ix : i=x <;> by_cases jx : j=x
    · exact ix.trans jx.symm
    · exact False.elim (nev (other hj jx) (by simpa [g,ix,jx] using eq.symm))
    · exact False.elim (nev (other hi ix) (by simpa [g,ix,jx] using eq))
    · exact inj (other hi ix) (other hj jx) (by simpa [g,ix,jx] using eq)
  · intro j hj
    by_cases jx : j=x
    · simpa [g,jx] using And.intro hv safe
    · have z := hf j (other hj jx)
      exact (show g j = f j by simp [g,jx]) ▸ ⟨sub j z.1,fun h => z.2 (mem_insert_of_mem h)⟩
  · intro i hi j hj hd
    by_cases ix : i=x
    · subst i
      have jx : j ≠ x := fun h => dLoop x (h ▸ hd)
      simpa [g,jx] using forward j (other hj jx) hd
    · by_cases jx : j=x
      · subst j
        simpa [g,ix] using (eSym x i v (f i)).mp (forward i (other hi ix) ((dSym i x).mp hd))
      · simpa [g,ix,jx] using he i (other hi ix) j (other hj jx) hd
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hx


/-- A bounded-degree scaffold in regular pairs can be embedded injectively
from separate per-occurrence candidate sets. Repeated cluster labels are allowed. -/
theorem embed_regular_scaffold [Fintype I] [DecidableEq V]
    (D : I → Finset I) (dSym : ∀ i j, j ∈ D i ↔ i ∈ D j)
    (dLoop : ∀ i, i ∉ D i) (dTwo : ∀ i, (D i).card ≤ 2)
    (G : Fin 3 → SimpleGraph V) [∀ c, DecidableRel (G c).Adj]
    (label : I → I → Fin 3) (sym : ∀ i j, label i j = label j i)
    (A C : I → Finset V) (ε : ℚ) (e : ℕ)
    (hc : ∀ i, C i ⊆ A i) (hsize : ∀ i, 64*(Fintype.card I+2*e+1) ≤ (C i).card)
    (hb : ∀ i, ((A i).card : ℚ)*ε ≤ (e:ℚ)+1)
    (hreg : ∀ i j, j ∈ D i → (G (label i j)).IsUniform ε (A i) (A j))
    (hd : ∀ i j, j ∈ D i → (1:ℚ)/8 ≤ (G (label i j)).edgeDensity (A i) (A j)-ε) :
    ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ C i) ∧
      ∀ i j, j ∈ D i → (G (label i j)).Adj (f i) (f j) := by
  classical
  let s := Fintype.card I + 2*e + 1
  let size (k : ℕ) := 8^k*s
  have hm : Monotone size := fun k j h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
  have h₀ : Fintype.card I+2*e < size 0 := by simp [size,s]
  let E i j := (G (label i j)).Adj
  have es i j a b : E i j a b ↔ E j i b a := by
    dsimp [E]; rw [sym i j]; exact SimpleGraph.adj_comm ..
  have typ (i j) (hj : j ∈ D i) (k : ℕ) (_ : k < 2) (Y : Finset V) (hy : Y ⊆ A j)
      (hY : size (k+1) ≤ Y.card) :
      ((A i).filter fun v => (Y.filter (E i j v)).card < size k).card ≤ e := by
    have gap := hd i j hj
    have base : e+1 ≤ size (k+1) := by
      exact (show e+1 ≤ size 0 by simp [size,s]; omega).trans (hm (Nat.zero_le _))
    have hsc : 8*(size k) ≤ Y.card := by simpa [size,pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hY
    have hrat : (size k : ℚ) ≤ (1/8:ℚ)*(Y.card : ℚ) := by
      have h8 : (8:ℚ)*(size k : ℚ) ≤ (Y.card : ℚ) := by exact_mod_cast hsc
      linarith
    have h := uniform_bad_degree (G (label i j)) (hreg i j hj) (hb i) hy
      ((hb j).trans (by exact_mod_cast base.trans hY)) (by linarith only [gap])
      (hrat.trans (mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg _)))
    apply le_trans (card_le_card ?_) h
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.le⟩
  obtain ⟨f,hinj,hf,hadj⟩ := scaffold_aux D dSym dLoop dTwo E es A size hm e (Fintype.card I)
    h₀ typ univ ∅ C (by simp) (fun j _ => hc j) (fun j _ => by
      rw [inter_univ]; exact (hm (dTwo j)).trans (hsize j))
  exact ⟨f,fun _ _ h => hinj (mem_univ _) (mem_univ _) h,fun i => (hf i (mem_univ i)).1,
    fun i j => hadj i (mem_univ _) j (mem_univ _)⟩

#print axioms embed_regular_scaffold

private theorem rotate_twice_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finRotate n (finRotate n i) ≠ i := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply,finRotate_apply,add_assoc]
  intro h
  have hh : (1:Fin n)+1 = 0 := add_left_cancel (a := i) (by simpa using h)
  have hv := congrArg Fin.val hh
  change (1%n+1%n)%n = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 < n),Nat.mod_eq_of_lt (by omega : 1+1 < n)] at hv
  contradiction

/-- Embed a closed reduced walk as a simple cycle, respecting its prescribed
edge colours. The walk can revisit clusters, including on consecutive returns. -/
theorem embed_regular_cycle [DecidableEq V] {n : ℕ} (hn : 3 ≤ n)
    (G : Fin 3 → SimpleGraph V) [∀ c, DecidableRel (G c).Adj]
    (edge : Fin n → Fin 3) (A C : Fin n → Finset V) (ε : ℚ) (e : ℕ)
    (hc : ∀ i, C i ⊆ A i) (hsize : ∀ i, 64*(n+2*e+1) ≤ (C i).card)
    (hb : ∀ i, ((A i).card : ℚ)*ε ≤ (e:ℚ)+1)
    (hreg : ∀ i, (G (edge i)).IsUniform ε (A i) (A (finRotate n i)))
    (hd : ∀ i, (1:ℚ)/8 ≤ (G (edge i)).edgeDensity (A i) (A (finRotate n i))-ε) :
    ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ C i) ∧
      ∀ i, (G (edge i)).Adj (f i) (f (finRotate n i)) := by
  classical
  let rot := finRotate n
  let D (i : Fin n) : Finset (Fin n) := {rot i, rot.symm i}
  have mem (i j) : j ∈ D i ↔ j = rot i ∨ i = rot j := by
    simp [D, Equiv.eq_symm_apply,eq_comm (a := rot j)]
  have nil (i) : rot i ≠ i := fun h => rotate_twice_ne hn i (by change rot (rot i) = i; rw [h,h])
  let label (i j : Fin n) := if j=rot i then edge i else if i=rot j then edge j else 0
  have ls (i j) : label i j = label j i := by
    dsimp only [label]
    by_cases h : j=rot i
    · have no : i ≠ rot j := fun z => rotate_twice_ne hn i (by change rot (rot i)=i; rw [← h,← z])
      rw [ite_eq_left h,ite_eq_right no,ite_eq_left h]
    · by_cases z : i=rot j
      · rw [ite_eq_right h,ite_eq_left z,ite_eq_left z]
      · rw [ite_eq_right h,ite_eq_right z,ite_eq_right z,ite_eq_right h]
  have forward (i) : label i (rot i) = edge i := by simp [label]
  obtain ⟨f,hf,hc',he⟩ := embed_regular_scaffold D
    (fun i j => by rw [mem,mem]; tauto)
    (fun i => by rw [mem]; simp [(nil i).symm])
    (fun i => (card_insert_le ..).trans (by simp)) G label ls A C ε e hc
    (by simpa using hsize) hb
    (fun i j h => by
      rcases (mem i j).mp h with rfl | rfl
      · rw [forward]; exact hreg _
      · rw [ls,forward]; exact (hreg _).symm)
    (fun i j h => by
      rcases (mem i j).mp h with rfl | rfl
      · rw [forward]; exact hd _
      · rw [ls,forward,SimpleGraph.edgeDensity_comm]; exact hd _)
  exact ⟨f,hf,hc',fun i => by simpa only [forward] using he i (rot i) ((mem i _).mpr (Or.inl rfl))⟩

#print axioms embed_regular_cycle
end KiwiLean.Wave9_6
