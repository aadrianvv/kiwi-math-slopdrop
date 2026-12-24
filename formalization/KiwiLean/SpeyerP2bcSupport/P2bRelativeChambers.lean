module

public import KiwiLean.SpeyerP2bcSupport.P2bTangentGerm
public import Mathlib.Analysis.Convex.Intrinsic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

inductive CutSign
  | neg | zero | pos
deriving DecidableEq

def CutSign.strict (L : V →L[ℝ] ℝ) (c : ℝ) : CutSign → Set V
  | .neg => {v | L v < c}
  | .zero => {v | L v = c}
  | .pos => {v | c < L v}

def CutSign.weak (L : V →L[ℝ] ℝ) (c : ℝ) : CutSign → Set V
  | .neg => {v | L v ≤ c}
  | .zero => {v | L v = c}
  | .pos => {v | c ≤ L v}

omit [FiniteDimensional ℝ V] in
theorem CutSign.strict_sub_weak (L : V →L[ℝ] ℝ) (c : ℝ) (s : CutSign) :
    s.strict L c ⊆ s.weak L c := by
  cases s
  · intro x h; exact (show L x<c from h).le
  · exact subset_rfl
  · intro x h; exact (show c<L x from h).le

omit [FiniteDimensional ℝ V] in
theorem CutSign.weak_closed (L : V →L[ℝ] ℝ) (c : ℝ) (s : CutSign) :
    IsClosed (s.weak L c) := by
  cases s
  · exact isClosed_le L.continuous continuous_const
  · exact isClosed_eq L.continuous continuous_const
  · exact isClosed_le continuous_const L.continuous

omit [FiniteDimensional ℝ V] in
theorem CutSign.segment_strict_weak (L : V →L[ℝ] ℝ) (c : ℝ) (s : CutSign)
    {x y : V} (hx : x∈s.strict L c) (hy : y∈s.weak L c) :
    openSegment ℝ x y ⊆ s.strict L c := by
  rintro z ⟨a,b,ha,hb,hab,rfl⟩
  have H : L (a • x+b • y)=a*L x+b*L y := by simp
  have hc : a*c+b*c=c := by rw [←add_mul,hab,one_mul]
  cases s
  · change L x<c at hx
    change L y≤c at hy
    change L (a•x+b•y)<c
    rw [H,←hc]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha) (mul_le_mul_of_nonneg_left hy hb.le)
  · change L x=c at hx
    change L y=c at hy
    change L (a•x+b•y)=c
    rw [H,hx,hy,hc]
  · change c<L x at hx
    change c≤L y at hy
    change c<L (a•x+b•y)
    rw [H,←hc]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha) (mul_le_mul_of_nonneg_left hy hb.le)

theorem closure_intrinsic_chamber (S : Set V) (hs : Convex ℝ S) (hc : IsClosed S)
    (L : V →L[ℝ] ℝ) (c : ℝ) (s : CutSign)
    (h : (intrinsicInterior ℝ S ∩ s.strict L c).Nonempty) :
    closure (intrinsicInterior ℝ S ∩ s.strict L c) = S ∩ s.weak L c := by
  obtain ⟨x,hx,hxs⟩ := h
  apply le_antisymm
  · exact closure_minimal (inter_subset_inter intrinsicInterior_subset (s.strict_sub_weak L c))
      (hc.inter (s.weak_closed L c))
  · rintro y ⟨hy,hys⟩
    have H : y ∈ intrinsicClosure ℝ S := by simpa [hc.closure_eq] using hy
    have hseg := hs.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx H
    exact (closure_mono (subset_inter hseg (s.segment_strict_weak L c hxs hys)))
      (segment_subset_closure_openSegment (right_mem_segment ℝ x y))

omit [FiniteDimensional ℝ V] in
theorem intrinsic_chamber_cross_of_contact (S : Set V)
    (L : V →L[ℝ] ℝ) (c : ℝ) {x y : V}
    (hx : x∈intrinsicInterior ℝ S) (hx0 : L x=c)
    (hy : y∈affineSpan ℝ S) (hy0 : L y≠c) :
    (intrinsicInterior ℝ S ∩ CutSign.neg.strict L c).Nonempty ∧
      (intrinsicInterior ℝ S ∩ CutSign.pos.strict L c).Nonempty := by
  obtain ⟨x',hx',rfl⟩ := mem_intrinsicInterior.mp hx
  let y' : affineSpan ℝ S := ⟨y,hy⟩
  let inst : Nonempty (affineSpan ℝ S) := ⟨x'⟩
  let d : (affineSpan ℝ S).direction := y' -ᵥ x'
  let f (t : ℝ) : affineSpan ℝ S := (t • d) +ᵥ x'
  have cf : Continuous f := by
    exact (AffineIsometryEquiv.vaddConst ℝ x').continuous.comp (continuous_id.smul continuous_const)
  have f0 : f 0=x' := by simp [f]
  have eg : ∀ᶠ t : ℝ in 𝓝 0, f t∈interior (Subtype.val ⁻¹' S) :=
    cf.continuousAt.eventually_mem (isOpen_interior.mem_nhds (f0.symm ▸ hx'))
  have ep : ∀ᶠ t : ℝ in 𝓝[>] 0, f t∈interior (Subtype.val ⁻¹' S) :=
    mem_nhdsWithin_of_mem_nhds eg
  have en : ∀ᶠ t : ℝ in 𝓝[<] 0, f t∈interior (Subtype.val ⁻¹' S) :=
    mem_nhdsWithin_of_mem_nhds eg
  have epos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  have eneg : ∀ᶠ t : ℝ in 𝓝[<] 0, t<0 := self_mem_nhdsWithin
  obtain ⟨p,hp,hpin⟩ := (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t ∧ f t∈interior (Subtype.val ⁻¹' S) from
    epos.and ep).exists
  obtain ⟨m,hm,hmin⟩ := (show ∀ᶠ t : ℝ in 𝓝[<] 0, t<0 ∧ f t∈interior (Subtype.val ⁻¹' S) from
    eneg.and en).exists
  have key (t : ℝ) : L (f t : V)=c+t*(L y-c) := by
    change L (t • (y-(x':V))+(x':V))=_
    rw [map_add,map_smul,smul_eq_mul,map_sub,hx0]
    ring
  have hp' : (f p : V)∈intrinsicInterior ℝ S := mem_intrinsicInterior.mpr ⟨f p,hpin,rfl⟩
  have hm' : (f m : V)∈intrinsicInterior ℝ S := mem_intrinsicInterior.mpr ⟨f m,hmin,rfl⟩
  rcases lt_or_gt_of_ne hy0 with h|h
  · have H := mul_neg_of_pos_of_neg hp (sub_neg.mpr h)
    have J := mul_pos_of_neg_of_neg hm (sub_neg.mpr h)
    exact ⟨⟨↑(f p),hp',by change L (f p : V)<c; rw [key]; linarith⟩,
      ⟨↑(f m),hm',by change c<L (f m : V); rw [key]; linarith⟩⟩
  · have H := mul_pos hp (sub_pos.mpr h)
    have J := mul_neg_of_neg_of_pos hm (sub_pos.mpr h)
    exact ⟨⟨↑(f m),hm',by change L (f m : V)<c; rw [key]; linarith⟩,
      ⟨↑(f p),hp',by change c<L (f p : V); rw [key]; linarith⟩⟩

theorem closure_intrinsic_eq_of_closed (S : Set V) (hs : Convex ℝ S) (hc : IsClosed S)
    (hne : S.Nonempty) : closure (intrinsicInterior ℝ S)=S := by
  have H := closure_intrinsic_chamber S hs hc (0 : V→L[ℝ]ℝ) 0 CutSign.zero
  have J : CutSign.zero.strict (0 : V→L[ℝ]ℝ) 0=univ := by ext x; simp [CutSign.strict]
  have K : CutSign.zero.weak (0 : V→L[ℝ]ℝ) 0=univ := by ext x; simp [CutSign.weak]
  rw [J,K,inter_univ,inter_univ] at H
  exact H (hne.intrinsicInterior hs)

set_option maxHeartbeats 800000 in
theorem one_cut_closed_indicator (S : Set V) (hs : Convex ℝ S) (hc : IsClosed S)
    (hne : S.Nonempty) (L : V →L[ℝ] ℝ) (c : ℝ)
    (Sg : CutSign→Set V) (hSg : ∀ s, Sg s=intrinsicInterior ℝ S ∩ s.strict L c) :
    (∃ s, (∀ t, t≠s→Sg t=∅) ∧ closure (Sg s)=S) ∨
    ((∀ s, (Sg s).Nonempty) ∧ ∀ x,
      indicator S x = indicator (closure (Sg .neg)) x + indicator (closure (Sg .pos)) x -
        indicator (closure (Sg .zero)) x) := by
  classical
  by_cases cross : (Sg .neg).Nonempty ∧ (Sg .pos).Nonempty
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := cross
    obtain ⟨ia,la⟩ : a∈intrinsicInterior ℝ S ∩ CutSign.neg.strict L c := hSg .neg ▸ ha
    obtain ⟨ib,lb⟩ : b∈intrinsicInterior ℝ S ∩ CutSign.pos.strict L c := hSg .pos ▸ hb
    change L a<c at la
    change c<L b at lb
    let t := (c-L a)/(L b-L a)
    have den : 0<L b-L a := by linarith
    have t0 : 0<t := div_pos (sub_pos.mpr la) den
    have t1 : t<1 := (div_lt_one den).mpr (by linarith)
    let w := (1-t) • a+t • b
    have w0 : L w=c := by
      dsimp [w,t]
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      field_simp [den.ne']
      ring
    have wx : w∈intrinsicInterior ℝ S := by
      apply hs.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        ia ?_ (show w∈openSegment ℝ a b from ⟨_,_,sub_pos.mpr t1,t0,by ring,rfl⟩)
      simpa [hc.closure_eq] using intrinsicInterior_subset ib
    have z : (Sg .zero).Nonempty := ⟨w,(hSg .zero).symm ▸ ⟨wx,w0⟩⟩
    have H (s : CutSign) : (Sg s).Nonempty := by
      cases s
      · exact ⟨a,ha⟩
      · exact z
      · exact ⟨b,hb⟩
    refine Or.inr ⟨H,fun x=>?_⟩
    have cl (s : CutSign) : closure (Sg s)=S∩s.weak L c := by
      have u := H s
      rw [hSg s] at u ⊢
      exact closure_intrinsic_chamber S hs hc L c s u
    rw [cl,cl,cl]
    by_cases h : x∈S
    · rcases lt_trichotomy (L x) c with k|k|k <;> norm_num
        [indicator,CutSign.weak,h,k,le_of_lt,not_le_of_gt,ne_of_lt,ne_of_gt]
    · simp [indicator,h]
  · have ni := hne.intrinsicInterior hs
    have noContact (x : V) (hx : x∈intrinsicInterior ℝ S) (hxc : L x=c) :
        ∀ y∈intrinsicInterior ℝ S, L y=c := by
      intro y hy
      by_contra hn
      have hh := intrinsic_chamber_cross_of_contact S L c hx hxc
        (subset_affineSpan ℝ _ (intrinsicInterior_subset hy)) hn
      exact cross ⟨(hSg .neg).symm ▸ hh.1,(hSg .pos).symm ▸ hh.2⟩
    obtain ⟨x,hx⟩ := ni
    have same {s : CutSign} (h : ∀ y∈intrinsicInterior ℝ S, y∈s.strict L c) :
        Sg s=intrinsicInterior ℝ S := by rw [hSg s]; exact inter_eq_left.mpr h
    have finish (s : CutSign) (h : ∀ y∈intrinsicInterior ℝ S, y∈s.strict L c) :
        (∀ t, t≠s→Sg t=∅) ∧ closure (Sg s)=S := by
      refine ⟨?_,by rw [same h,closure_intrinsic_eq_of_closed S hs hc hne]⟩
      intro t ht
      rw [hSg]
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hy,hyt⟩
      have hh := h y hy
      cases s <;> cases t <;> try exact ht rfl
      all_goals simp only [CutSign.strict,mem_ofPred_eq] at hh hyt
      all_goals linarith
    refine Or.inl ?_
    rcases lt_trichotomy (L x) c with a|a|a
    · refine ⟨.neg,finish _ (fun y hy=>?_ )⟩
      change L y<c
      by_contra hn
      rcases eq_or_lt_of_le (le_of_not_gt hn) with h|h
      · exact a.ne (noContact y hy h.symm x hx)
      · exact cross ⟨⟨x,(hSg .neg).symm ▸ ⟨hx,a⟩⟩,⟨y,(hSg .pos).symm ▸ ⟨hy,h⟩⟩⟩
    · exact ⟨.zero,finish _ (noContact x hx a)⟩
    · refine ⟨.pos,finish _ (fun y hy=>?_ )⟩
      change c<L y
      by_contra hn
      rcases eq_or_lt_of_le (le_of_not_gt hn) with h|h
      · exact a.ne (noContact y hy h x hx).symm
      · exact cross ⟨⟨y,(hSg .neg).symm ▸ ⟨hy,h⟩⟩,⟨x,(hSg .pos).symm ▸ ⟨hx,a⟩⟩⟩

#print axioms one_cut_closed_indicator
#print axioms intrinsic_chamber_cross_of_contact
#print axioms closure_intrinsic_chamber
end KiwiLean.Speyer.Structure.Penultimate
