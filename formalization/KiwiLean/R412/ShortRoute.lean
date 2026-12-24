import KiwiLean.R412.ShortForest

/-!
# R412: actual nonrepeating detours through the short forest

The support of an itinerary is tracked as a finite set of edge
names. Concatenation is allowed only on disjoint supports. A
connector therefore crosses each edge at most once, even in a
diagram originally containing loops and parallel edges.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Diagram

variable {V E : Type*} (H : Diagram V E)

inductive Visits : Finset E → V → V → Prop
  | stay (x : V) : Visits ∅ x x
  | forward (e : E) : Visits {e} (H.src e) (H.dst e)
  | backward (e : E) : Visits {e} (H.dst e) (H.src e)
  | join {S T : Finset E} {x y z : V} :
    Visits S x y → Visits T y z → Disjoint S T → Visits (S ∪ T) x z

variable {H} {S T : Finset E} {x y : V}

namespace Visits

theorem flip (h : H.Visits S x y) : H.Visits S y x := by
  induction h with
  | stay => exact .stay _
  | forward => exact .backward _
  | backward => exact .forward _
  | join _ _ hd ih ih' =>
    rw [union_comm]
    exact .join ih' ih hd.symm

theorem linked (h : H.Visits S x y) : H.Linked S x y := by
  induction h with
  | stay => exact .refl _
  | forward => exact .edge (mem_singleton_self _)
  | backward => exact (Linked.edge (mem_singleton_self _)).symm
  | join _ _ _ ih ih' =>
    exact (ih.mono subset_union_left).trans (ih'.mono subset_union_right)

theorem reaches (h : H.Visits S x y) : ∀ e ∈ S, H.Linked S x (H.src e) := by
  induction h with
  | stay => simp
  | forward e =>
    intro f hf
    rw [mem_singleton.mp hf]
  | backward e =>
    intro f hf
    rw [mem_singleton.mp hf]
    exact (Linked.edge (mem_singleton_self _)).symm
  | join a _ _ ih ih' =>
    intro f hf
    rcases mem_union.mp hf with h|h
    · exact (ih f h).mono subset_union_left
    exact (a.linked.mono subset_union_left).trans ((ih' f h).mono subset_union_right)

theorem bound {Y : Type*} [PseudoMetricSpace Y] (h : H.Visits S x y)
    (f : V → Y) (w : E → ℝ)
    (hw : ∀ e ∈ S, dist (f (H.src e)) (f (H.dst e)) ≤ w e) :
    dist (f x) (f y) ≤ ∑ e ∈ S, w e := by
  induction h with
  | stay => simp
  | forward e => simpa only [sum_singleton] using hw e (mem_singleton_self _)
  | backward e =>
    rw [dist_comm,sum_singleton]
    exact hw e (mem_singleton_self _)
  | @join S T a b c _ _ hd ih ih' =>
    rw [sum_union hd]
    exact (dist_triangle _ (f b) _).trans (add_le_add
      (ih (fun e he => hw e (mem_union_left _ he)))
      (ih' (fun e he => hw e (mem_union_right _ he))))

end Visits

theorem Linked.route (h : H.Linked S x y) : ∃ A ⊆ S, H.Visits A x y := by
  induction S using Finset.induction_on generalizing x y with
  | empty => exact ⟨∅,Subset.rfl,h.empty ▸ Visits.stay ..⟩
  | @insert e S he ih =>
    by_cases hn : H.Linked S x y
    · obtain ⟨A,hA,hp⟩ := ih hn
      exact ⟨A,hA.trans (subset_insert ..),hp⟩
    have go {a b : V} (hne : ¬ H.Linked S a b) (h₁ : H.Linked S a (H.src e))
        (h₂ : H.Linked S (H.dst e) b) : ∃ A ⊆ insert e S, H.Visits A a b := by
      obtain ⟨A,hA,hp⟩ := ih h₁
      obtain ⟨B,hB,hq⟩ := ih h₂
      have hd : Disjoint A B := disjoint_left.mpr fun f hf hg =>
        hne (((hp.reaches f hf).mono hA).trans ((hq.flip.reaches f hg).mono hB).symm)
      have ha : Disjoint A {e} := disjoint_singleton_right.mpr (fun h => he (hA h))
      have hb : Disjoint {e} B := disjoint_singleton_left.mpr (fun h => he (hB h))
      exact ⟨(A ∪ {e}) ∪ B,by grind,Visits.join (hp.join (.forward _) ha) hq
        (disjoint_union_left.mpr ⟨hd,hb⟩)⟩
    rcases h.split hn with hh|hh
    · exact go hn hh.1 hh.2
    obtain ⟨A,hA,hp⟩ := go (fun hh => hn hh.symm) hh.2.symm hh.1.symm
    exact ⟨A,hA,hp.flip⟩

theorem Cheap.detour {w : E → ℝ} {e : E} (h : H.Cheap w S e) (he : 0 ≤ w e) :
    ∃ A ⊆ S, H.Visits A (H.src e) (H.dst e) ∧ (∑ f ∈ A, w f) ≤ S.card*w e := by
  obtain ⟨A,hA,hp⟩ := Linked.route h
  have hs := hA.trans (filter_subset ..)
  refine ⟨A,hs,hp,(sum_le_sum (g := fun _ => w e)
    (fun f hf => (mem_filter.mp (hA hf)).2)).trans ?_⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hs) he

end Diagram
end KiwiLean.R412.Routing
