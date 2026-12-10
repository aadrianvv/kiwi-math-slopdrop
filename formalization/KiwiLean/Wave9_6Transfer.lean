module

public import KiwiLean.Wave9_6Scaffold
public import KiwiLean.Wave9_6EmbedCycle
public import KiwiLean.Wave9_6Reduced
import Mathlib.Tactic.Linarith

public section
namespace KiwiLean.Wave9_6
open Finset
variable {V : Type*} [DecidableEq V] [Nonempty V]

/-- Embed a scaffold whose vertices are also typical into both incident
clusters, so its designated edges admit subsequent path replacements. -/
theorem embed_typical_cycle {n m e d : ℕ} (hn : 3 ≤ n)
    (G : Fin 3 → SimpleGraph V) [∀ c, DecidableRel (G c).Adj]
    (edge : Fin n → Fin 3) (A : Fin n → Finset V) (ε : ℚ)
    (hm : ∀ i, (A i).card = m) (hsize : 64*(n+2*e+1)+2*e ≤ m)
    (hb : (m : ℚ)*ε ≤ (e:ℚ)+1) (he : ε ≤ 1) (hd : (d : ℚ) ≤ (m : ℚ)/8)
    (hreg : ∀ i, (G (edge i)).IsUniform ε (A i) (A (finRotate n i)))
    (hgap : ∀ i, (1:ℚ)/8 ≤ (G (edge i)).edgeDensity (A i) (A (finRotate n i))-ε) :
    ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧
      ∀ i, (G (edge i)).Adj (f i) (f (finRotate n i)) ∧
        d < (neighborsIn (G (edge i)).Adj (f i) (A (finRotate n i))).card ∧
        d < (neighborsIn (G (edge i)).Adj (f (finRotate n i)) (A i)).card := by
  classical
  let r := finRotate n
  let bad (i j : Fin n) (c : Fin 3) :=
    (A i).filter (fun x => (neighborsIn (G c).Adj x (A j)).card ≤ d)
  have small {i j c} (h : (G c).IsUniform ε (A i) (A j))
      (hρ : (1:ℚ)/8 ≤ (G c).edgeDensity (A i) (A j)-ε) : (bad i j c).card ≤ e := by
    apply uniform_bad_degree _ h (by simpa only [hm] using hb) (Subset.refl _)
    · rw [hm]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) he
    · linarith only [hρ]
    · rw [hm]
      have h := mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg m)
      linarith only [hd,h]
  let B i := bad i (r i) (edge i) ∪ bad i (r.symm i) (edge (r.symm i))
  let C i := A i \ B i
  have reverse (i : Fin n) : (bad i (r.symm i) (edge (r.symm i))).card ≤ e := by
    apply small
    · simpa only [← show r = finRotate n from rfl,Equiv.apply_symm_apply] using (hreg (r.symm i)).symm
    · rw [SimpleGraph.edgeDensity_comm]
      simpa only [← show r = finRotate n from rfl,Equiv.apply_symm_apply] using hgap (r.symm i)
  have sizes i : 64*(n+2*e+1) ≤ (C i).card := by
    have b := (card_union_le ..).trans (Nat.add_le_add (small (hreg i) (hgap i)) (reverse i))
    have h := card_le_card_sdiff_add_card (s := A i) (t := B i)
    change (B i).card ≤ e+e at b
    rw [hm] at h
    dsimp [C]; omega
  obtain ⟨f,inj,hf,hadj⟩ := embed_regular_cycle hn G edge A C ε e
    (fun _ => sdiff_subset) sizes (by simpa [hm] using (fun _ : Fin n => hb)) hreg hgap
  refine ⟨f,inj,fun i => (mem_sdiff.mp (hf i)).1,fun i => ⟨hadj i,?_,?_⟩⟩
  · by_contra! h
    exact (mem_sdiff.mp (hf i)).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp (hf i)).1,h⟩))
  · by_contra! h
    apply (mem_sdiff.mp (hf (r i))).2
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨(mem_sdiff.mp (hf (r i))).1,?_⟩
    simpa only [Equiv.symm_apply_apply] using h

#print axioms embed_typical_cycle

/-- Every admissible length of the same parity as the scaffold is realized.
The input consists of the regular reduced walk and its disjoint marked
cluster pairs. The actual scaffold, path pools and paths are all constructed. -/
theorem exact_cycle_from_regular_walk {n m e : ℕ} (hn : 3 ≤ n)
    (col : V → V → Fin 3) (sym : ∀ x y, col x y = col y x)
    (edge : Fin n → Fin 3) (A : Fin n → Finset V) (marks : Finset (Fin n)) (ε : ℚ)
    (hm : ∀ i, (A i).card = m) (hsize : 64*(n+2*e+1)+2*e ≤ m)
    (hb : (m : ℚ)*ε ≤ (e:ℚ)+1) (he : ε ≤ 1)
    (hreg : ∀ i, (colourLayer col sym (edge i)).IsUniform ε (A i) (A (finRotate n i)))
    (hd : ∀ i, (1:ℚ)/8 ≤ (colourLayer col sym (edge i)).edgeDensity (A i) (A (finRotate n i))-ε)
    (hc : (univ.filter fun i => edge i ≠ edge (finRotate n i)).card ≤ 2)
    (had : ∀ i ∈ marks, Disjoint (A i) (A (finRotate n i)))
    (hdis : ∀ i ∈ marks, ∀ j ∈ marks, i≠j →
      Disjoint (A i ∪ A (finRotate n i)) (A j ∪ A (finRotate n j)))
    (target : ℕ) (hmin : n ≤ target)
    (hmax : target ≤ n + 2*marks.card*(m-(n+9*e+9))) (hpar : target%2 = n%2) :
    HasFewChangeCycle col target := by
  classical
  let r := finRotate n
  let G := colourLayer col sym
  obtain ⟨v,inj,hv,good⟩ := embed_typical_cycle (e := e) (d := n+e) hn G edge A ε hm hsize hb he
    (by have h : 8*(n+e) ≤ m := by omega
        exact_mod_cast (show (n:ℚ)+e ≤ (m:ℚ)/8 by
          have h' : (8:ℚ)*((n:ℚ)+e) ≤ m := by exact_mod_cast h
          linarith)) hreg hd
  have color (i) : col (v i) (v (r i)) = edge i := (good i).1.2
  have changes : CycleColorChanges col v ≤ 2 := by simpa only [CycleColorChanges,← color] using hc
  let F := univ.image v
  have fcard : F.card ≤ n := by simpa [Fintype.card_fin] using (card_image_le (s := univ) (f := v))
  have memF (i) : v i ∈ F := mem_image_of_mem _ (mem_univ _)
  let X i := A i \ F
  have sx (i) : m ≤ (X i).card+n := (hm i) ▸
    (card_le_card_sdiff_add_card (s := A i) (t := F)).trans (Nat.add_le_add_left fcard _)
  let pool i := if i ∈ marks then X i ∪ X (r i) else ∅
  let cap i := if i ∈ marks then m-(n+9*e+9) else 0
  apply few_change_cycle_of_replacements col v hn inj changes pool cap
  · intro i j
    dsimp [pool]
    split <;> simp [X,memF]
  · intro i j hij
    by_cases hi : i ∈ marks
    · by_cases hj : j ∈ marks
      · simp only [pool,ite_eq_left hi,ite_eq_left hj]
        exact (hdis i hi j hj hij).mono (union_subset_union sdiff_subset sdiff_subset)
          (union_subset_union sdiff_subset sdiff_subset)
      · simp [pool,hj]
    · simp [pool,hi]
  · intro i t ht
    cases t with
    | zero =>
      have ne : v i ≠ v (finRotate n i) := (good i).1.1
      exact ⟨[v i,v (finRotate n i)],rfl,by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,or_false,and_true,not_false_eq_true]; exact ne,by simp,by simp,by simp,
        by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl <;> simp⟩
    | succ k =>
      have hi : i ∈ marks := by by_contra h; simp [cap,h] at ht
      have hcap : k+1 ≤ m-(n+9*e+9) := by simpa [cap,hi] using ht
      have deg (j : Fin n) (x : V) (c : Fin 3)
          (h : n+e < (neighborsIn (G c).Adj x (A j)).card) :
          e < (neighborsIn (G c).Adj x (X j)).card := by
        have eq : neighborsIn (G c).Adj x (X j) = neighborsIn (G c).Adj x (A j) \ F := by
          ext; simp only [neighborsIn,X,mem_filter,mem_sdiff]; tauto
        rw [eq]
        have b := card_le_card_sdiff_add_card (s := neighborsIn (G c).Adj x (A j)) (t := F)
        omega
      have p := uniform_pair_odd_path_on_pools (X := X i) (Y := X (r i)) (b := e) (G (edge i)) (had i hi) (hv i) (hv (r i))
        (sdiff_subset (s := A i) (t := F)) (sdiff_subset (s := A (r i)) (t := F))
        (fun h => (mem_sdiff.mp h).2 (memF i)) (fun h => (mem_sdiff.mp h).2 (memF (r i)))
        (hreg i) (hd i) (by simpa only [hm] using hb) (by simpa only [hm] using hb)
        (deg (r i) (v i) _ (good i).2.1) (deg i (v (r i)) _ (good i).2.2)
        (k := k) (by have := sx i; omega) (by have := sx (r i); omega)
      have hlen : 2*k+3 = 2*(k+1)+1 := by omega
      rw [← hlen]
      exact p.mono (fun x y h => h.2.trans (color i).symm) (by simp only [pool,ite_eq_left hi]; rfl)
  · exact hmin
  · simpa [cap,sum_ite, Nat.mul_assoc] using hmax
  · exact hpar

#print axioms exact_cycle_from_regular_walk
end KiwiLean.Wave9_6
