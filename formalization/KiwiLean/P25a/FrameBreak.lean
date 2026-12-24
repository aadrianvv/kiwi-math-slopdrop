import KiwiLean.P25a.FramePlacement

/-! R407, PATCHES §4. In a carrier, a point strictly between the two
parts of an order-test frame breaks any sequence carrying those same
parts in order. The common lists can occur at arbitrary index gaps. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I J : ℚ ↪ α} {n : ℕ}

theorem frame_break (test : Test G J n) (p q : Fin (n+2) ↪o ℚ)
    (r : ℚ ↪o ℚ) (a : ℚ) (left : ∀ i, p i < a) (right : ∀ i, a < q i)
    (P' Q' : Fin (n+2) ↪o ℚ) (sep : ∀ i j, P' i < Q' j)
    (l : ∀ i, J (p i) = I (r (P' i))) (s : ∀ i, J (q i) = I (r (Q' i))) :
    ¬OrbitIndiscernibleOn G (I ∘ r) Set.univ {J a} := by
  classical
  intro good
  let x := p (Fin.last (n+1))
  let z := q 0
  let P := (Fin.castSuccOrderEmb (n := n+1)).trans p
  let Q := (Fin.succOrderEmb (n+1)).trans q
  have px (i : Fin (n+1)) : P i < x := p.strictMono (Fin.castSucc_lt_last i)
  have zq (i : Fin (n+1)) : z < Q i := q.strictMono (Fin.succ_pos i)
  have xa : x < a := left _
  have az : a < z := right _
  let x' := P' (Fin.last (n+1))
  let z' := Q' 0
  have xz : x' < z' := sep _ _
  let D := univ.image (J ∘ P) ∪ univ.image (J ∘ Q)
  have off : ∀ t ∈ D, ∃ u ∉ Set.Icc x' z', (I ∘ r) u = t := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨P' i.castSucc,fun k => (P'.strictMono (Fin.castSucc_lt_last i)).not_ge k.1,(l i.castSucc).symm⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨Q' i.succ,fun k => (Q'.strictMono (Fin.succ_pos i)).not_ge k.2,(s i.succ).symm⟩
  have ind := convex_gap_indiscernible good Set.ordConnected_Icc off
  let pt (t : ℚ) : Fin 1 ↪o ℚ := OrderEmbedding.ofStrictMono (fun _ => t)
    (fun _ _ lt => (lt.ne (Subsingleton.elim _ _)).elim)
  obtain ⟨g,hg,fg,d⟩ := ind 1 (pt x') (pt z') (fun _ => ⟨le_rfl,xz.le⟩)
    (fun _ => ⟨xz.le,le_rfl⟩)
  have e : g (J x) = J z := by
    rw [show J x = I (r x') from l _,show J z = I (r z') from s _]
    exact d 0
  exact test P Q x a a z xa az px (fun i => (px i).trans xa) (fun i => az.trans (zq i)) zq
    ⟨g,hg⟩ (fun i => fg _ (mem_union_right _ (mem_union_left _
      (mem_image_of_mem (J ∘ P) (mem_univ i)))))
    (fun i => fg _ (mem_union_right _ (mem_union_right _
      (mem_image_of_mem (J ∘ Q) (mem_univ i))))) e
    (fg _ (mem_union_left _ (mem_singleton_self _)))

theorem subrow_break (order : ∀ K, Carrier G K → Test G K n)
    (seq : Carrier G J) (p q : Fin (n+2) ↪o ℚ)
    (d r : ℚ ↪o ℚ) (left : ∀ i t, p i < d t) (right : ∀ i t, d t < q i)
    (P' Q' : Fin (n+2) ↪o ℚ) (sep : ∀ i j, P' i < Q' j)
    (g : G) (l : ∀ i, g.val (J (p i)) = I (r (P' i)))
    (s : ∀ i, g.val (J (q i)) = I (r (Q' i))) (t : ℚ) :
    ¬OrbitIndiscernibleOn G (I ∘ r) Set.univ {g.val (J (d t))} :=
  frame_break (order _ (seq.shift g)) p q r (d t) (fun i => left i t) (fun i => right i t) P' Q' sep l s

#print axioms frame_break
end KiwiLean.P25a
