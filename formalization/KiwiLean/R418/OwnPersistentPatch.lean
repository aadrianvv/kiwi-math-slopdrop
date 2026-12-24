import KiwiLean.R418.OrderWitness
import KiwiLean.R418.PersistentComponent
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Fin.Basic

/-! An actual non-totally-indiscernible sequence belongs to its own
persistent patch, including after deleting the named index. In the
quotient, a transversal indiscernible sequence therefore must be freely
reorderable. No BL singleton-cut theorem is needed for either fact. -/
namespace KiwiLean.R418
open Finset
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

private def pinnedWord {w : ℕ} (a b : Fin w ↪o ι) (t : ι) (lo : ∀ j, a j<t) (hi : ∀ j, t<b j)
    (u : Fin w) : Fin w ↪o ι := by
  let f (z : Fin w) := if z<u then a z else if z=u then t else b z
  have strict : StrictMono f := by
    intro i j hij
    by_cases h : i<u
    · by_cases s : j<u
      · simpa only [f,ite_eq_left h,ite_eq_left s] using a.strictMono hij
      · by_cases s' : j=u
        · simpa only [f,ite_eq_left h,ite_eq_right s,ite_eq_left s'] using lo i
        · simpa only [f,ite_eq_left h,ite_eq_right s,ite_eq_right s'] using (lo i).trans (hi j)
    · have h' : ¬ j<u := by omega
      have j' : j≠u := by omega
      by_cases i' : i=u
      · simpa only [f,ite_eq_right h,ite_eq_left i',ite_eq_right h',ite_eq_right j'] using hi j
      · simpa only [f,ite_eq_right h,ite_eq_right i',ite_eq_right h',ite_eq_right j'] using b.strictMono hij
  exact OrderEmbedding.ofStrictMono f strict

private theorem swap_skip {n : ℕ} (u j : Fin n) :
    Equiv.swap u.castSucc u.succ (u.succ.succAbove j) = u.castSucc.succAbove j := by
  rcases lt_trichotomy j u with h|h|h
  · rw [Fin.succAbove_succ_of_le _ _ h.le,Fin.succAbove_castSucc_of_lt _ _ h]
    apply Equiv.swap_apply_of_ne_of_ne <;> intro e <;>
      have t := congrArg Fin.val e <;> simp only [Fin.val_castSucc,Fin.val_succ] at t <;> omega
  · subst j; simp
  · rw [Fin.succAbove_succ_of_lt _ _ h,Fin.succAbove_castSucc_of_le _ _ h.le]
    apply Equiv.swap_apply_of_ne_of_ne <;> intro e <;>
      have t := congrArg Fin.val e <;> simp only [Fin.val_castSucc,Fin.val_succ] at t <;> omega

/-- The non-totality witness is taken on one finite subtuple of any
arity; no binary order relation is assumed. -/
def NotAnIndiscernibleSet (G : Subgroup (Equiv.Perm α)) (I : ι → α) : Prop :=
  ∃ (n : ℕ) (w : Fin n ↪o ι), ∃ σ : Equiv.Perm (Fin n), ¬MatchOrbit G ∅ (I∘w) ((I∘w)∘σ)

theorem sequence_in_own_persistent_patch [NoMinOrder ι] [NoMaxOrder ι] (I : ι → α)
    (ind : OrbitIndiscernibleOn G I Set.univ ∅) (nonTotal : NotAnIndiscernibleSet G I) (t : ι) :
    I t ∈ PersistentPatch G I := by
  classical
  obtain ⟨N,w,s,hs⟩ := nonTotal
  obtain ⟨n,u,test⟩ := robust_order_witness I Set.univ ∅ ind ⟨N,w,fun _ => Set.mem_univ _,s,hs⟩
  intro E good
  have hilo := (Set.Iio_infinite t).sdiff E.finite_toSet
  have hihi := (Set.Ioi_infinite t).sdiff E.finite_toSet
  obtain ⟨A,hA,hca⟩ := hilo.exists_subset_card_eq (n+1)
  obtain ⟨B,hB,hcb⟩ := hihi.exists_subset_card_eq (n+1)
  let a := A.orderEmbOfFin hca
  let b := B.orderEmbOfFin hcb
  have lo (j) : a j<t := (hA (A.orderEmbOfFin_mem hca j)).1
  have hi (j) : t<b j := (hB (B.orderEmbOfFin_mem hcb j)).1
  have hA' (j) : a j ∉ E := (hA (A.orderEmbOfFin_mem hca j)).2
  have hB' (j) : b j ∉ E := (hB (B.orderEmbOfFin_mem hcb j)).2
  let P := pinnedWord a b t lo hi
  have pval (v j : Fin (n+1)) : P v j = if j<v then a j else if j=v then t else b j := rfl
  have pin (v : Fin (n+1)) : P v v=t := by simp [pval]
  have afterDelete (v : Fin (n+1)) (j : Fin n) : P v (v.succAbove j) ∉ E := by
    rw [pval]
    by_cases h : v.succAbove j<v
    · simpa only [ite_eq_left h] using hA' (v.succAbove j)
    · simpa only [ite_eq_right h,ite_eq_right (v.succAbove_ne j)] using hB' (v.succAbove j)
  obtain ⟨g,hg,hfix,hmatch⟩ := good n (u.succ.succAboveOrderEmb.trans (P u.succ))
    (u.castSucc.succAboveOrderEmb.trans (P u.castSucc)) (afterDelete u.succ) (afterDelete u.castSucc)
  apply test (P u.succ) (P u.castSucc) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  refine ⟨g,hg,by simp,?_⟩
  intro j
  change g (I (P u.succ j)) = I (P u.castSucc (Equiv.swap u.castSucc u.succ j))
  by_cases same : j=u.succ
  · subst j; rw [pin,Equiv.swap_apply_right,pin]
    exact hfix _ (mem_singleton_self _)
  · obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq same
    rw [swap_skip]
    exact hmatch z

/-- The actual component partition, using all non-totally-indiscernible
sequences of the specified index order. Take ι=ℚ for the manuscript. -/
def genuineSequencePatches (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] : Set (Set α) :=
  SeqPatches G {I : ι ↪ α | OrbitIndiscernibleOn G I Set.univ ∅ ∧ NotAnIndiscernibleSet G I}

theorem freely_reorders_component_transversal [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (I : ι ↪ α) (ind : OrbitIndiscernibleOn G I Set.univ ∅)
    (transversal : ∀ i j, i ≠ j → ¬Relation.ReflTransGen (CommonPatch (genuineSequencePatches G ι)) (I i) (I j))
    (n : ℕ) (w : Fin n ↪o ι) (σ : Equiv.Perm (Fin n)) : MatchOrbit G ∅ (I∘w) ((I∘w)∘σ) := by
  by_contra fail
  have nonTotal : NotAnIndiscernibleSet G I := ⟨n,w,σ,fail⟩
  have actual : PersistentPatch G (I:ι→α) ∈ genuineSequencePatches G ι := ⟨I,⟨ind,nonTotal⟩,rfl⟩
  let x := Classical.choice (inferInstance : Nonempty ι)
  obtain ⟨y,hy⟩ := exists_lt x
  apply transversal y x hy.ne
  exact Relation.ReflTransGen.single ⟨_,actual,sequence_in_own_persistent_patch I ind nonTotal y,
    sequence_in_own_persistent_patch I ind nonTotal x⟩

#print axioms sequence_in_own_persistent_patch
#print axioms freely_reorders_component_transversal
end KiwiLean.R418
