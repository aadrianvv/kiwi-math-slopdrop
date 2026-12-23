import KiwiLean.S0012.TreeReindex
import KiwiLean.S0012.RoutePolicy

/-! True, noisy transitions are coordinate-free. In particular shortest
routes may tie: their first-child *set* is carried bijectively to the other
presentation and its cardinality, not its ordering, determines the mass. -/
namespace KiwiLean.S0012.Schedule
open Set
open scoped Classical
noncomputable section

variable (s : Schedule)

theorem ranked_iso {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) (n : ℕ) : s.Ranked T n ↔ s.Ranked U n :=
  and_congr (s.visible_iso n h) (s.fullOK_iso n h)

theorem rankCode_iso {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) : s.rankCode T=s.rankCode U := by
  cases ht : s.rankCode T with
  | succ n => exact ((s.rankCode_succ_iff U n).mpr ((s.ranked_iso h n).mp ((s.rankCode_succ_iff T n).mp ht))).symm
  | zero =>
    cases hu : s.rankCode U with
    | zero => rfl
    | succ n =>
      have hn := (s.rankCode_succ_iff T n).mpr ((s.ranked_iso h n).mpr ((s.rankCode_succ_iff U n).mp hu))
      omega

theorem eligible_iso {n : ℕ} {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) :
    s.eligible (fun V => s.FullOK V n) n T ↔ s.eligible (fun V => s.FullOK V n) n U := by
  have hw (w : Address) := s.route_iso n _ (fun h => s.fullOK_iso n h) h w
  constructor
  · rintro ⟨v,hv,hr⟩; exact ⟨rename φ v,by simpa using hv,(hw v).mp hr⟩
  · rintro ⟨v,hv,hr⟩; obtain ⟨w,rfl⟩:=rename_surjective φ v
    exact ⟨w,by simpa using hv,(hw w).mpr hr⟩

theorem shortChild_iso (n : ℕ) {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) (i : ℕ) :
    s.ShortChild n T i ↔ s.ShortChild n U (φ [] i) := by
  have hr (v : Address) := s.route_iso n _ (fun h => s.fullOK_iso n h) h v
  have he (v : Address) : (φ [] i :: rename (shiftReindex φ i) v).length = (i::v).length := by simp
  constructor
  · rintro ⟨v,hl,hv,hs⟩
    refine ⟨rename (shiftReindex φ i) v,(he v).trans_le hl,(hr (i::v)).mp hv,?_⟩
    intro u hu; obtain ⟨w,rfl⟩:=rename_surjective φ u
    simpa only [he,length_rename] using hs w ((hr w).mpr hu)
  · rintro ⟨v,hl,hv,hs⟩; obtain ⟨w,rfl⟩:=rename_surjective (shiftReindex φ i) v
    refine ⟨w,(he w).symm.trans_le hl,(hr (i::w)).mpr hv,?_⟩
    intro z hz; simpa only [he,length_rename] using hs (rename φ z) ((hr z).mp hz)

theorem candidate_iso {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) (n i : ℕ) :
    i ∈ s.candidates n T ↔ φ [] i ∈ s.candidates n U := by
  have he := (h [] trivial).2 i
  have hd := root_eq_of_iso h
  simp only [candidates,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hi,hc⟩; refine ⟨he.mp hi,?_⟩
    by_cases hm : T []=s.marker n
    · simpa only [ChildTest,hm,←hd,ite_true] using (s.eligible_iso (shiftReindex_iso h i hi)).mp (by simpa [ChildTest,hm] using hc)
    · simpa only [ChildTest,←hd,hm,ite_false] using (s.shortChild_iso n h i).mp (by simpa [ChildTest,hm] using hc)
  · rintro ⟨hi,hc⟩; refine ⟨he.mpr hi,?_⟩
    by_cases hm : T []=s.marker n
    · simpa only [ChildTest,hm,ite_true] using (s.eligible_iso (shiftReindex_iso h i (he.mpr hi))).mpr (by simpa [ChildTest,←hd,hm] using hc)
    · simpa only [ChildTest,hm,ite_false] using (s.shortChild_iso n h i).mpr (by simpa [ChildTest,←hd,hm] using hc)

theorem candidates_map {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) (n : ℕ) :
    (s.candidates n T).map (φ []).toEmbedding=s.candidates n U := by
  ext j; obtain ⟨i,rfl⟩ := (φ []).surjective j
  simpa only [Finset.mem_map_equiv,Equiv.symm_apply_apply] using s.candidate_iso h n i

private theorem uniform_map (e : ℕ≃ℕ) (A : Finset ℕ) (i : ℕ) : unifSplit (A.map e.toEmbedding) (e i)=unifSplit A i := by
  simp [unifSplit]

theorem transition_iso {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) (i : ℕ) :
    s.transition U (φ [] i)=s.transition T i := by
  have he := (h [] trivial).2
  have hd := root_eq_of_iso h
  have hc : (Finset.range (T [])).map (φ []).toEmbedding = Finset.range (U []) := by
    ext j; obtain ⟨a,rfl⟩ := (φ []).surjective j
    simpa [rename] using he a
  unfold transition
  rw [← s.rankCode_iso h]
  cases s.rankCode T with
  | zero => simp only [splitAt,←hc,uniform_map]
  | succ n =>
    have ht : s.stage n T=s.stage n U := by simp [stage,hd]
    change positiveSplit (s.stage n U) (Finset.range (U [])) (s.candidates n U) (φ [] i) = positiveSplit (s.stage n T) (Finset.range (T [])) (s.candidates n T) i
    rw [show s.candidates n U = _ from (s.candidates_map h n).symm]
    simp [positiveSplit,←ht,←hc,uniform_map]

#print axioms transition_iso
end
end KiwiLean.S0012.Schedule
