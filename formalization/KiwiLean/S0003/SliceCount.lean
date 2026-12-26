import KiwiLean.S0003.Hyperplanes

/-! Counting strict sign patterns in an open convex window via the
sections cut out by subsets of the planes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Arrangement

variable {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq α]
  (F : α → V →L[ℝ] ℝ) (a : α → ℝ)

lemma slice_flags {s : Finset α} {i : α} (e : i ∉ s) (h : Regular F a)
    {W : Set V} (o : IsOpen W) (c : Convex ℝ W) :
    flag (((W ∩ level F a s) ∩ {x | F i x < a i}).Nonempty) +
    flag (((W ∩ level F a s) ∩ {x | a i < F i x}).Nonempty) =
    flag ((W ∩ level F a s).Nonempty) + flag ((W ∩ level F a (insert i s)).Nonempty) := by
  have E : level F a (insert i s) = level F a s ∩ {x | F i x = a i} := by
    ext x; simp [level,and_comm]
  by_cases b : (W ∩ level F a (insert i s)).Nonempty
  · obtain ⟨u,v⟩ := crosses F a e h o b
    rw [flag_true b,flag_true u,flag_true v,flag_true (u.mono inter_subset_left)]
  rw [flag_false b]
  rw [E] at b
  have d : ¬ (((W ∩ level F a s) ∩ {x | F i x < a i}).Nonempty ∧
      ((W ∩ level F a s) ∩ {x | a i < F i x}).Nonempty) := by
    rintro ⟨⟨x,g,p⟩,⟨y,k,q⟩⟩
    obtain ⟨z,⟨w,j⟩,r⟩ := (c.inter (convex_level F a s)).isPreconnected.intermediate_value
      g k (F i).continuous.continuousOn ⟨le_of_lt p,le_of_lt q⟩
    exact b ⟨z,w,j,r⟩
  by_cases g : (W ∩ level F a s).Nonempty
  · rw [flag_true g]
    obtain ⟨x,w,j⟩ := g
    rcases lt_trichotomy (F i x) (a i) with p|p|p
    · have R : ((W ∩ level F a s) ∩ {x | F i x < a i}).Nonempty := ⟨x,⟨w,j⟩,p⟩
      rw [flag_true R,flag_false (fun q => d ⟨R,q⟩)]
    · exact (b ⟨x,w,j,p⟩).elim
    have R : ((W ∩ level F a s) ∩ {x | a i < F i x}).Nonempty := ⟨x,⟨w,j⟩,p⟩
    rw [flag_true R,flag_false (fun q => d ⟨q,R⟩),add_comm]
  rw [flag_false g,flag_false (fun q => g (q.mono inter_subset_left)),
    flag_false (fun q => g (q.mono inter_subset_left))]

def count (Q : Set V) (s : Finset α) :=
  ∑ t ∈ s.powerset, flag (Q ∩ chamber F a s t).Nonempty

lemma split_chamber {s : Finset α} {i : α} (e : i ∉ s) {t : Finset α} (b : t ⊆ s) :
    chamber F a (insert i s) t = chamber F a s t ∩ {x | F i x < a i} ∧
    chamber F a (insert i s) (insert i t) = chamber F a s t ∩ {x | a i < F i x} := by
  have H (u : Finset α) : chamber F a (insert i s) u =
      chamber F a s u ∩ side F a i u := by
    ext x; simp [chamber,and_comm]
  have K : chamber F a s (insert i t) = chamber F a s t := by
    apply iInter_congr
    intro j
    apply iInter_congr
    intro hj
    have D : j ≠ i := by rintro rfl;exact e hj
    simp [side,D]
  rw [H,H,K]
  simp [side,show i ∉ t from fun g => e (b g)]

lemma count_step (h : Regular F a) {Q : Set V} (o : IsOpen Q) (c : Convex ℝ Q)
    {s u : Finset α} {i : α} (e : i ∉ s) (d : i ∉ u) :
    count F a (Q ∩ level F a u) (insert i s) =
      count F a (Q ∩ level F a u) s + count F a (Q ∩ level F a (insert i u)) s := by
  unfold count
  rw [Finset.sum_powerset_insert e,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨A,B⟩ := split_chamber F a e (Finset.mem_powerset.mp ht)
  rw [A,B,←inter_assoc,←inter_assoc,inter_right_comm Q (level F a u),
    inter_right_comm Q (level F a (insert i u))]
  exact slice_flags F a d h (o.inter (chamber_open F a s t)) (c.inter (chamber_convex F a s t))

theorem section_formula (h : Regular F a) {Q : Set V} (o : IsOpen Q) (c : Convex ℝ Q)
    {s u : Finset α} (d : Disjoint s u) :
    count F a (Q ∩ level F a u) s =
      ∑ t ∈ s.powerset, flag (Q ∩ level F a (u ∪ t)).Nonempty := by
  induction s using Finset.induction_on generalizing u with
  | empty => simp [count,chamber]
  | @insert i s e ih =>
    obtain ⟨b,k⟩ := Finset.disjoint_insert_left.mp d
    rw [count_step F a h o c e b,ih k,ih (Finset.disjoint_insert_right.mpr ⟨e,k⟩),
      Finset.sum_powerset_insert e]
    simp only [Finset.insert_union,Finset.union_insert]

theorem count_formula (h : Regular F a) {Q : Set V} (o : IsOpen Q) (c : Convex ℝ Q)
    (s : Finset α) :
    count F a Q s = ∑ t ∈ s.powerset, flag (Q ∩ level F a t).Nonempty := by
  simpa [level] using section_formula F a h o c (s := s) (u := ∅) (by simp)

end Arrangement
end KiwiLean.S0003
