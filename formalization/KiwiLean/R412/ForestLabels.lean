import KiwiLean.R412.AverageStretch
import KiwiLean.R412.LengthLoad

/-!
# R412: labels from the induced anchor forests

Use one label per tree, anchor and vertex inside the anchor ball.
The descendant sets are computed in the induced forest rather than
the whole rooted tree. Suffixes of paths to a label stay in that
forest and prove the required connectedness.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Threshold

variable {X J I : Type*} {G T : SimpleGraph X} {x w a : X} {R : ℕ}

theorem ancestor_suffix (q : T.Walk x w) (t : T.Walk w a)
    (hp : (q.append t).IsPath) (hq : ∀ z ∈ q.support, G.dist a z ≤ R) :
    ∀ z ∈ q.support, ancestor G T a R z w := by
  intro z hz
  refine ⟨q.dropUntil z hz,t,?_,fun u hu => hq u (q.support_dropUntil_subset_support hz hu)⟩
  apply Walk.IsPath.of_append_right (p := q.takeUntil z hz)
  rwa [Walk.append_assoc,q.take_spec hz]

variable [Fintype X]

def descendants (G T : SimpleGraph X) (a : X) (R : ℕ) (w : X) :=
  univ.filter fun x => ancestor G T a R x w

theorem mem_descendants :
    x ∈ descendants G T a R w ↔ ancestor G T a R x w := by
  simp [descendants]

theorem self_descendant (ht : T.IsTree) (hw : G.dist a w ≤ R) :
    w ∈ descendants G T a R w := by
  obtain ⟨p,hp,_⟩ := ht.existsUnique_path w a
  exact mem_descendants.mpr ⟨.nil,p,by simpa,by simpa⟩

theorem descendants_joined (ht : T ≤ G) (a : X) (R : ℕ) (w : X) :
    Interpolation.Joined G (descendants G T a R w) := by
  intro x hx y hy
  obtain ⟨p,t,hp,hq⟩ := mem_descendants.mp hx
  obtain ⟨p',t',hp',hq'⟩ := mem_descendants.mp hy
  refine ⟨(p.append p'.reverse).mapLe ht,?_⟩
  rw [Walk.support_mapLe_eq_support]
  intro z hz
  apply mem_descendants.mpr
  rcases (p.mem_support_append_iff _).mp hz with h|h
  · exact ancestor_suffix p t hp hq _ h
  · rw [Walk.support_reverse,List.mem_reverse] at h
    exact ancestor_suffix p' t' hp' hq' _ h

variable [Fintype I] [Fintype J] {L : I → SimpleGraph X} {o : J → X} {W : ℝ}

def treeLabels (G : SimpleGraph X) (o : J → X) (L : I → SimpleGraph X) (R : ℕ) :
    Family (J × I × X) X where
  labels := univ.filter fun u => G.dist (o u.1) u.2.2 ≤ R
  mass _ := 1/Fintype.card I
  points u := descendants G (L u.2.1) (o u.1) R u.2.2
  nonnegative _ _ := by positivity

def labelVertex (u : J × I × X) := u.2.2

theorem TreeList.anchor (H : TreeList G L W) (o : J → X) (R : ℕ) :
    ∀ u ∈ (treeLabels G o L R).labels, labelVertex u ∈ (treeLabels G o L R).points u :=
  fun _ hu => self_descendant (H.tree _) (mem_filter.mp hu).2

theorem TreeList.joined (H : TreeList G L W) (o : J → X) (R : ℕ) :
    ∀ u ∈ (treeLabels G o L R).labels,
      Interpolation.Joined G ((treeLabels G o L R).points u) :=
  fun _ _ => descendants_joined (H.sub _) _ _ _

theorem tree_sum (G : SimpleGraph X) (o : J → X) (L : I → SimpleGraph X) (R : ℕ)
    (p : J × I × X → Prop) [DecidablePred p] :
    (∑ u ∈ (treeLabels G o L R).labels with p u, (treeLabels G o L R).mass u) =
    ∑ j, (∑ i, ((univ.filter fun w => G.dist (o j) w ≤ R ∧ p (j,i,w)).card : ℝ))
      / Fintype.card I := by
  simp only [treeLabels,filter_filter,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]

end KiwiLean.R412.Routing
