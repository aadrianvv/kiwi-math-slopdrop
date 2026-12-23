import KiwiLean.S0012.CensoredKernel
import KiwiLean.S0012.ConsistentSplitTransfer

/-! The terminal supports are prefix-free: within any fixed first child
all positive weight terminals lie at the *same* shortest-route depth in
that child. Every positive terminal is legal and lies within the depth
budget. No finiteness of the ambient Ulam address space is assumed. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem cone_append_subset (u v : Address) : addressCone (u++v) ⊆ addressCone u := by
  induction v using List.reverseRecOn with
  | nil=>simp
  | append_singleton v i ih=>rw [←List.append_assoc];exact (childCone_subset (u++v) i).trans ih

theorem common_head {x : BoundaryRay} {i j : ℕ} {u v : Address}
    (hu : x∈addressCone (i::u)) (hv : x∈addressCone (j::v)) : i=j := by
  have h1:=cone_append_subset [i] u hu
  have h2:=cone_append_subset [j] v hv
  change rayPrefix x.seq 1=[i] at h1
  change rayPrefix x.seq 1=[j] at h2
  exact List.singleton_inj.mp (h1.symm.trans h2)

namespace Schedule
variable (s : Schedule)

theorem terminalWeight_shape (n : ℕ) {w : Address} {T : Tree} (h : s.terminalWeight n w T ≠ 0) :
    Legal T w ∧ w.length=s.routeDistance (fun U=>s.CensoredOK U n) n T ∧ w.length≤s.depth n := by
  induction w generalizing T with
  | nil=>
    have hD : T []=s.marker n := by by_contra hn;exact h (by simp [terminalWeight,hn])
    refine ⟨trivial,((s.distance_eq_zero_iff (fun U=>s.CensoredOK U n) n ⟨[],hD⟩).mpr hD).symm,Nat.zero_le _⟩
  | cons i w ih=>
    have hD : T []≠s.marker n := by intro hh;exact h (by simp [terminalWeight,hh])
    rw [terminalWeight,ite_eq_right hD] at h
    obtain ⟨ha,hb⟩:=mul_ne_zero_iff.mp h
    have hi : i∈s.shortSet n T := by by_contra hh;exact ha (by simp [unifSplit,hh])
    obtain ⟨hi',hshort⟩:=(s.mem_shortSet n T i).mp hi
    obtain ⟨_,hs⟩:= s.shortPlan_decreases (fun U=>s.CensoredOK U n) n hshort
    obtain ⟨hleg,hlen,_⟩:=ih hb
    have he : (i::w).length=s.routeDistance (fun U=>s.CensoredOK U n) n T := by simpa only [List.length_cons,hlen] using hs
    obtain ⟨z,hz,hroute,_⟩:=hshort
    exact ⟨⟨hi',hleg⟩,he,he.trans_le ((s.distance_le _ n hroute).trans hz)⟩

theorem stageKernel_shape (J : ℕ→ℕ) (n : ℕ) {v : Address} {T : Tree} (h : s.stageKernel J n v T≠0) :
    ∃ i w,v=i::w ∧ s.stageOK J n T ∧ i∈s.censoredCandidates n T ∧ s.terminalWeight (n+1) w (below T [i])≠0 ∧
      Legal T v ∧ 0<v.length ∧ v.length≤s.depth (n+1)+1 ∧ T v=s.marker (n+1) := by
  cases v with
  | nil=>exact False.elim (h rfl)
  | cons i w=>
    have hs : s.stageOK J n T := by by_contra hh;exact h (by simp [stageKernel,hh])
    rw [stageKernel,ite_eq_left hs] at h
    obtain ⟨ha,hb⟩:=mul_ne_zero_iff.mp h
    have hi : i∈s.censoredCandidates n T := by by_contra hh;exact ha (by simp [unifSplit,hh])
    have hi' : i<T [] := hs.1 ▸ (Finset.mem_range.mp (Finset.mem_filter.mp (show i∈s.censoredCandidates n T from hi)).1)
    have S:=s.terminalWeight_shape (n+1) hb
    have hD : below T [i] w=s.marker (n+1) := by by_contra hh;exact hb (s.terminalWeight_off_marker _ _ _ hh)
    exact ⟨i,w,rfl,hs,hi,hb,⟨hi',S.1⟩,Nat.zero_lt_succ _,Nat.succ_le_succ S.2.2,hD⟩

theorem stage_disjoint (J : ℕ→ℕ) (n : ℕ) (T : Tree) {v w : Address}
    (hv : s.stageKernel J n v T≠0) (hw : s.stageKernel J n w T≠0) (hne : v≠w) :
    Disjoint (addressCone v) (addressCone w) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i,u,rfl,_,_,ha,_⟩:=s.stageKernel_shape J n hv
  obtain ⟨j,z,rfl,_,_,hb,_⟩:=s.stageKernel_shape J n hw
  obtain rfl:=common_head hx hy
  have he : u.length=z.length := (s.terminalWeight_shape _ ha).2.1.trans (s.terminalWeight_shape _ hb).2.1.symm
  change rayPrefix x.seq (i::u).length=i::u at hx
  change rayPrefix x.seq (i::z).length=i::z at hy
  simp only [List.length_cons,he] at hx hy
  exact hne (hx.symm.trans hy)

#print axioms terminalWeight_shape
#print axioms stage_disjoint
end Schedule
end
end KiwiLean.S0012
