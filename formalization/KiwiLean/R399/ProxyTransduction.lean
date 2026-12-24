import KiwiLean.R399.Proxies
import KiwiLean.R399.Saturation

/-!
# R399 §2: a fixed transduction that reads the next higher type

The input has four independent unary marks: A, the complete-test
proxies, the anticomplete-test proxies and the old-label proxies.
The binary relation points only from unmarked rows (outside the proxy
union) to proxies. Symmetrizing it therefore does not corrupt a test.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

variable {V : Type*}

namespace MarkedFO

def proxyMarks (A L R T : Finset V) : Fin 4 → Finset V
  | 0 => A
  | 1 => L
  | 2 => R
  | _ => T

/-- Only the integer depth occurs in this formula, never the input graph. -/
def proxyFormula (j : ℕ) : MarkedFO 4 2 :=
  conj (neg (disj (disj (mark 1 0) (mark 2 0)) (mark 3 0)))
    (disj (conj (mark 1 1) (fullTest (sameType j) 0 1))
      (disj (conj (mark 2 1) (antiTest (sameType j) 0 1))
        (conj (mark 3 1) (sameType j 0 1))))

theorem realize_proxyFormula (G : SimpleGraph V) (A L R T : Finset V) (j : ℕ) (x y : V) :
    realize G (proxyMarks A L R T) (pair x y) (proxyFormula j) ↔
      x ∉ L ∪ R ∪ T ∧ Proxies.query G.Adj (higherType G.Adj A j) L R T x y := by
  simp only [proxyFormula,realize,realize_fullTest,realize_antiTest,
    realize_sameType,pair_zero,pair_one,mem_union,Proxies.query]
  rfl

theorem proxy_read (G : SimpleGraph V) (A L R T : Finset V) (j : ℕ)
    {x y : V} (hx : x ∉ L ∪ R ∪ T) (hy : y ∈ L ∪ R ∪ T) :
    ((proxyFormula j).interpret G (proxyMarks A L R T)).Adj x y =
      Proxies.query G.Adj (higherType G.Adj A j) L R T x y := by
  have hn : x ≠ y := fun e => hx (e.symm ▸ hy)
  simp only [interpret,realize_proxyFormula,hx,hy,not_true_eq_false,not_false_eq_true,
    false_and,true_and,or_false]
  exact propext ⟨fun h => h.2,fun h => ⟨hn,h⟩⟩

end MarkedFO

variable [Fintype V]

/-- At most one label for each exceptional vertex, and one per ordinary
trace on the remaining vertices. -/
theorem card_labels_of_traces {B : Type*} (P : V → B) (row : V → V → Prop)
    (X : Finset V) {a : ℕ} (ht : TraceBound row a) (hn : X.Nonempty)
    (he : ∀ x ∉ X, ∀ y ∉ X, Agree row X x y → P x = P y) :
    (labels P).card ≤ (a+1)*X.card := by
  obtain ⟨U,_,hi,heq⟩ := exists_subset_injOn_image_eq_of_surjOn (f := P)
    (↑(univ : Finset V)) (labels P) (by unfold labels; rw [coe_image]; exact Set.surjOn_image _ _)
  have hc : (U \ X).card ≤ (univ.image (trace row X)).card := by
    refine card_le_card_of_injOn (trace row X) (fun x _ => mem_image_of_mem _ (mem_univ x)) ?_
    intro x hx y hy h
    obtain ⟨hx',hxX⟩ := mem_sdiff.mp hx
    obtain ⟨hy',hyX⟩ := mem_sdiff.mp hy
    exact hi hx' hy' (he x hxX y hyX ((agree_iff_trace row).mpr h))
  have hs : U ⊆ U \ X ∪ X := by
    intro x hx
    by_cases h : x ∈ X
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  rw [← heq,card_image_of_injOn hi,Nat.succ_mul]
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add_right
    (hc.trans (ht X hn)) _)

/-- The next type has linear growth in the number of old types.
All proxy marks are chosen only after fixing the graph and A. -/
theorem higherType_step_bound (G : SimpleGraph V) (A : Finset V) (hA : A.Nonempty)
    (j : ℕ) {a : ℕ} (ht : ∀ M, TraceBound ((MarkedFO.proxyFormula j).interpret G M).Adj a) :
    (labels (higherType G.Adj A (j+1))).card ≤
      (a+1)*3*(labels (higherType G.Adj A j)).card := by
  obtain ⟨L,R,T,h⟩ := Proxies.exists_proxies (higherType G.Adj A j)
  let X := L ∪ R ∪ T
  have hn : X.Nonempty := by
    obtain ⟨z,_⟩ := hA
    obtain ⟨t,ht,_⟩ := h.first z
    exact ⟨t,mem_union_left _ (mem_union_left _ ht)⟩
  rw [Nat.mul_assoc]
  refine (card_labels_of_traces _ _ X (ht (MarkedFO.proxyMarks A L R T)) hn ?_).trans
    (Nat.mul_le_mul_left _ h.size)
  intro x hx y hy he
  apply h.distinguish hx hy
  intro z hz
  have hh := he z hz
  rwa [MarkedFO.proxy_read G A L R T j hx hz,MarkedFO.proxy_read G A L R T j hy hz] at hh

end KiwiLean.R399
