import KiwiLean.S0012.ScheduleFlow
import KiwiLean.S0012.CensoredKernel
import KiwiLean.S0012.GlobalRankTail

/-! On a simultaneous clean finite ball the actual invariant full-rank
transition and the ideal censored choice have exactly the same preferred
children. This is proved for every shortest-route tie and every child. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

namespace Schedule
variable (s : Schedule)

def cleanThrough (T : Tree) (n R : ℕ) : Prop :=
  ∀ v,Legal T v→v.length≤R→s.CensoredOK (below T v) n→s.FullOK (below T v) n

theorem cleanThrough_mono {T : Tree} {n L R : ℕ} (h : s.cleanThrough T n R) (hL : L≤R) :
    s.cleanThrough T n L := fun w hw hl => h w hw (hl.trans hL)

theorem cleanThrough_child {T : Tree} {n R : ℕ} (h : s.cleanThrough T n (R+1)) {i : ℕ} (hi : i<T []) :
    s.cleanThrough (below T [i]) n R := by
  intro v hv hlen
  simpa only [below_below,List.singleton_append] using h (i::v) ⟨hi,hv⟩ (Nat.succ_le_succ hlen)

theorem route_full_implies_censored (n : ℕ) (T : Tree) (v : Address)
    (h : s.route (fun Y=>s.FullOK Y n) n T v) : s.route (fun Y=>s.CensoredOK Y n) n T v := by
  induction v generalizing T with
  | nil=>exact h
  | cons i w ih=>exact ⟨h.1,h.2.1,(fun j hj _=>h.2.2.1 j hj),ih _ h.2.2.2⟩

theorem route_full_of_clean (n : ℕ) {T : Tree} (v : Address) (hcl : s.cleanThrough T n v.length)
    (h : s.route (fun Y=>s.CensoredOK Y n) n T v) : s.route (fun Y=>s.FullOK Y n) n T v := by
  induction v generalizing T with
  | nil=>exact h
  | cons i w ih=>
    have hroot : s.FullOK T n := by simpa only [below_nil] using hcl [] trivial (Nat.zero_le _) (by simpa only [below_nil] using h.2.2.1)
    exact ⟨h.1,h.2.1,hroot,ih (s.cleanThrough_child hcl h.1) h.2.2.2⟩

theorem eligible_eq_clean (n : ℕ) {T : Tree} (hcl : s.cleanThrough T n (s.depth n)) :
    s.eligible (fun Y=>s.FullOK Y n) n T ↔ s.eligible (fun Y=>s.CensoredOK Y n) n T := by
  constructor
  · rintro ⟨w,hw,h⟩;exact ⟨w,hw,s.route_full_implies_censored n T w h⟩
  · rintro ⟨w,hw,h⟩;exact ⟨w,hw,s.route_full_of_clean n w (s.cleanThrough_mono hcl hw) h⟩

theorem shortPlan_eq_clean (n : ℕ) {T : Tree} (hcl : s.cleanThrough T n (s.depth n)) (i : ℕ) :
    s.ShortChild n T i ↔ s.shortPlan (fun Y=>s.CensoredOK Y n) n T i := by
  constructor
  · rintro ⟨w,hw,h,hmin⟩;refine ⟨w,hw,s.route_full_implies_censored n _ _ h,?_⟩
    intro z hz
    by_cases hL : z.length≤s.depth n
    · exact hmin _ (s.route_full_of_clean n z (s.cleanThrough_mono hcl hL) hz)
    · omega
  · rintro ⟨w,hw,h,hmin⟩
    exact ⟨w,hw,s.route_full_of_clean n _ (s.cleanThrough_mono hcl hw) h,fun z hz=>hmin z (s.route_full_implies_censored n _ z hz)⟩

theorem ordinary_candidates_clean (n : ℕ) {T : Tree} (hcl : s.cleanThrough T n (s.depth n)) (h : T []≠s.marker n) :
    s.candidates n T=s.shortSet n T := by
  ext i;simp only [candidates,Finset.mem_filter,Finset.mem_range,ChildTest,h,ite_false,s.mem_shortSet,s.shortPlan_eq_clean n hcl i]

theorem star_candidates_clean (n : ℕ) {T : Tree} (hcl : s.cleanThrough T (n+1) (s.depth (n+1)+1))
    (h : T []=s.marker n) : s.candidates n T=s.censoredCandidates n T := by
  ext i
  simp only [candidates,Finset.mem_filter,Finset.mem_range,ChildTest,h,ite_true]
  have he (hi : i<s.marker n) := s.eligible_eq_clean (n+1)
    (s.cleanThrough_child (i:=i) hcl (show i<T [] by rw [h];exact hi))
  constructor
  · rintro ⟨hi,ha⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,(he hi).mp ha⟩
  · intro hm
    obtain ⟨hr,ha⟩:=Finset.mem_filter.mp hm
    have hi : i<s.marker n:=Finset.mem_range.mp hr
    exact ⟨hi,(he hi).mpr ha⟩

theorem ranked_of_ordinary (n : ℕ) {T : Tree} (hcl : s.cleanThrough T n (s.depth n))
    (h : T []≠s.marker n) (he : s.eligible (fun Y=>s.CensoredOK Y n) n T) : s.Ranked T n := by
  obtain ⟨w,hl,hr⟩:=(s.eligible_eq_clean n hcl).mpr he
  refine ⟨⟨w,hl,s.route_way hr⟩,?_⟩
  cases w with
  | nil=>exact False.elim (h hr)
  | cons i w=>exact hr.2.2.1

theorem star_censored_by_barrier (n : ℕ) {T : Tree} (h : T []=s.marker n)
    (hc : ∀ j,n<j→j<s.far n→s.cap j<s.marker n∧s.marker n≠s.marker j) : s.CensoredOK T n := by
  rintro j hj hfar ⟨w,_,hw⟩
  obtain ⟨hb,hd⟩:=hc j hj hfar
  cases w with
  | nil=>exact hd (h.symm.trans hw)
  | cons i w=>exact hb.not_ge (h ▸ hw.2.1)

theorem positiveSplit_dominates (n : ℕ) {C A : Finset ℕ} (hA : A.Nonempty) (i : ℕ) :
    (1-noise n)*unifSplit A i≤positiveSplit n C A i := by
  rw [positiveSplit,ite_eq_left hA];exact le_add_of_nonneg_right (mul_nonneg (noise_pos n).le (unifSplit_nonneg _ _))

theorem ordinary_transition_sandwich (n : ℕ) {T : Tree} (hcl : s.cleanThrough T n (s.depth n))
    (h : T []≠s.marker n) {i : ℕ} (hi : i∈s.shortSet n T) :
    (1-noise n)*unifSplit (s.shortSet n T) i≤s.transition T i := by
  obtain ⟨_,w,hl,hr,_⟩:=(s.mem_shortSet n T i).mp hi
  have hc:=s.ranked_of_ordinary n hcl h ⟨i::w,hl,hr⟩
  rw [transition,(s.rankCode_succ_iff T n).mpr hc]
  simp only [splitAt,stage,h,ite_false,s.ordinary_candidates_clean n hcl h]
  exact positiveSplit_dominates n ⟨i,hi⟩ i

theorem star_transition_sandwich (n : ℕ) {T : Tree} (hc : s.FullOK T n)
    (hcl : s.cleanThrough T (n+1) (s.depth (n+1)+1)) (h : T []=s.marker n)
    {i : ℕ} (hi : i∈s.censoredCandidates n T) :
    (1-noise (n+1))*unifSplit (s.censoredCandidates n T) i ≤ s.transition T i ∧
    s.transition T i≤((s.censoredCandidates n T).card:ℝ)⁻¹ := by
  have hh : s.Ranked T n:=⟨⟨[],Nat.zero_le _,h⟩,hc⟩
  have he:=s.star_candidates_clean n hcl h
  rw [transition,(s.rankCode_succ_iff T n).mpr hh]
  simp only [splitAt,stage,h,ite_true,he]
  have hsub : s.censoredCandidates n T ⊆ Finset.range (s.marker n) := by simpa only [he,h] using s.candidates_subset n T
  exact ⟨positiveSplit_dominates _ ⟨i,hi⟩ i,positiveSplit_le_inv _ _ _ hsub hi⟩

theorem actualFlow_append_cone (T : Tree) (u v : Address) :
    s.actualFlow T (addressCone (u++v))=s.actualFlow T (addressCone u)*s.actualFlow (below T u) (addressCone v) := by
  induction v using List.reverseRecOn with
  | nil=>simp
  | append_singleton v i ih=>
    rw [←List.append_assoc,s.actualFlow_append,ih,s.actualFlow_append,below_below,mul_assoc]

end Schedule

theorem cleanThrough_on_ball {s n : ℕ} {T : Tree} (h : T∈everyBallClean s) (hn : s≤n)
    (u : Address) (hu : Legal T u) (R : ℕ) (hR : u.length+R≤farRadius n) :
    polynomialSchedule.cleanThrough (below T u) n R := by
  intro v hv hvL hC j hj hvis
  by_cases hj' : j<polynomialSchedule.far n
  · exact hC j hj hj' hvis
  · have hh : n^4≤j := Nat.le_of_not_gt hj'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
    obtain ⟨w,hw,hway⟩:=hvis
    have H : below T (u++v) ∈ farSeen n := by
      refine Set.mem_iUnion.mpr ⟨k,w,hw,?_,?_⟩
      · simpa only [below_below] using way_legal hway
      · simpa only [below_below,polynomialSchedule] using way_end hway
    have B : T ∈ ballFar n := Set.mem_iUnion₂.mpr ⟨(u++v).length,Finset.mem_range.mpr (by simp only [List.length_append];omega),
      u++v,(mem_level T _ _).mpr ⟨rfl,(legal_append _ _ _).mpr ⟨hu,hv⟩⟩,H⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact h (Set.mem_iUnion.mpr ⟨l,B⟩)

#print axioms Schedule.star_transition_sandwich
#print axioms Schedule.ordinary_transition_sandwich
#print axioms cleanThrough_on_ball
end
end KiwiLean.S0012
