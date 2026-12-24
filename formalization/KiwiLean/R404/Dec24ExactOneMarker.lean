import KiwiLean.R404.Dec24LiteralNolinOneArm
import KiwiLean.R404.Dec24NolinFourOrigin
/-! Nolin's free-root, free-outer-marker one-arm event at radius n+1
is *exactly* the all-black axial root-cluster arm at radius n after
restoring the independent origin color. This is a finite identity for
every homogeneous bias, not just an asymptotic comparison at p_c. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set MeasureTheory Function
private theorem next_axis (i:ℤ):∃ j:ℤ, |j-i|=1 ∧ j.natAbs=i.natAbs+1:=by
  cases i with
  | ofNat n =>
    refine ⟨Int.ofNat (n+1),?_,rfl⟩
    rw [show Int.ofNat (n+1)-Int.ofNat n=1 by change ((n+1:ℕ):ℤ)-(n:ℤ)=1; push_cast; ring];decide
  | negSucc n =>
    refine ⟨Int.negSucc (n+1),?_,rfl⟩
    rw [show Int.negSucc (n+1)-Int.negSucc n= -1 by omega];decide
private theorem next_level (x:Site):∃ y,adjacent x y ∧ latticeDist 0 y=latticeDist 0 x+1 := by
  rcases x with ⟨i,j⟩
  rcases le_total j.natAbs i.natAbs with h|h
  · obtain ⟨k,step,level⟩:=next_axis i
    refine ⟨(k,j),Or.inl ⟨step,rfl⟩,?_⟩
    simp only [latticeDist,sub_zero,siteRadius,level,max_eq_left h,max_eq_left (h.trans (Nat.le_succ _))]
  · obtain ⟨k,step,level⟩:=next_axis j
    refine ⟨(i,k),Or.inr (Or.inl ⟨rfl,step⟩),?_⟩
    simp only [latticeDist,sub_zero,siteRadius,level,max_eq_right h,max_eq_right (h.trans (Nat.le_succ _))]

theorem colored_iff_marker_with_origin {n:ℕ}(hn:0<n):
    fullPlaneArm 0 n={ω:Config|ω 0=true}∩oneMarker (n+1) := by
  apply Subset.antisymm _ marker_with_root
  rintro ω ⟨x,far,w⟩
  obtain ⟨y,e,level⟩:=next_level x
  let V:=openSites ω∪{y}
  have extended:Walk V 0 y:=(w.mono (show openSites ω⊆V from subset_union_left)).tail e (Or.inr rfl)
  have last:n+1≤latticeDist 0 y:=by omega
  obtain ⟨P⟩:=clip_axial (c:=0) (r:=0) (t:=n+1) (by omega) extended (by simp [latticeDist,siteRadius]) last
  have zero:P.enter=0:=by
    by_contra hp
    have H:=latticeDist_pos_of_ne (Ne.symm hp)
    have eq : latticeDist 0 P.enter=0 := P.entryLevel
    exact (not_lt_of_ge (le_of_eq eq)) H
  refine ⟨w.1,P.first,P.last,P.leave,(by simpa only [zero] using P.entryStep),P.exitStep,P.exitLevel,P.traverse.mono ?_⟩
  intro z hz
  refine ⟨?_,hz.2⟩
  rcases hz.1 with f|s
  · exact f
  · have eq:z=y:=s
    exact ((eq ▸ hz.2.2).not_ge last).elim

theorem marker_reads_punctured (n:ℕ):ReadsColors (axialInterior 0 0 n) (oneMarker n) := by
  intro ω ν he
  have eq:openSites ω∩axialInterior 0 0 n=openSites ν∩axialInterior 0 0 n:=by
    ext x;constructor
    · rintro ⟨h,inX⟩
      exact ⟨(he inX).symm.trans h,inX⟩
    · rintro ⟨h,inX⟩
      exact ⟨(he inX).trans h,inX⟩
  simp only [oneMarker,mem_ofPred_eq,eq]

theorem exact_origin_factor (p:Set.Icc (0:ℝ) 1) {n:ℕ} (hn:0<n):
    (siteLaw p).real (fullPlaneArm 0 n)=(p:ℝ)*(siteLaw p).real (oneMarker (n+1)):=by
  let S:=axialInterior 0 0 (n+1)
  let A:= {ω:Config|ω 0=true}
  let T (b:Bool):Set Site:=if b then S else {0}
  let F (b:Bool):Set Config:=if b then oneMarker (n+1) else A
  have punct:S.Finite:=(finite_boxAround 0 (n+1)).subset fun _ h=>h.2.le
  have dis:Disjoint ({0}:Set Site) S:=by
    apply Set.disjoint_left.mpr
    intro x h hx
    have eq:x=0:=h
    have pos:=hx.1
    rw [eq] at pos
    simp [latticeDist,siteRadius] at pos
  have read:ReadsColors {0} A:=by
    intro ω ν he
    change ω 0=true ↔ ν 0=true
    rw [he (show (0:Site)∈({0}:Set Site) from mem_singleton _)]
  have fi (b:Bool):(T b).Finite:=by cases b; exacts [finite_singleton _,punct]
  have rd (b:Bool):ReadsColors (T b) (F b):=by cases b; exacts [read,marker_reads_punctured _]
  have di:Pairwise (Disjoint on T):=by
    intro a b h
    cases a <;> cases b
    · exact (h rfl).elim
    · exact dis
    · exact dis.symm
    · exact (h rfl).elim
  have h:=siteLaw_iInter_eq_prod_of_disjoint_support p T di fi F rd
  have sets:(⋂ b,F b)=A∩oneMarker (n+1):=by ext w;simp [F,Bool.forall_bool]
  rw [sets] at h
  rw [colored_iff_marker_with_origin hn,←open_site_mass p 0]
  simpa [F,A,mul_comm] using h

/-- The extra factor is exactly p/(1/2), on the same integer layer for
both measures, rather than a surrogate disk or a clipping hypothesis. -/
theorem marker_comparison_to_same_layer {n:ℕ}(hn:0<n){p:Set.Icc (0:ℝ) 1}{a B:ℝ}
    (cmp:a*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker (n+1))≤(siteLaw p).real (oneMarker (n+1)) ∧
     (siteLaw p).real (oneMarker (n+1))≤B*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker (n+1))) :
    2*(p:ℝ)*a*(siteLaw KiwiLean.R398.Arm.critical).real (fullPlaneArm 0 n) ≤ (siteLaw p).real (fullPlaneArm 0 n) ∧
    (siteLaw p).real (fullPlaneArm 0 n) ≤ 2*(p:ℝ)*B*(siteLaw KiwiLean.R398.Arm.critical).real (fullPlaneArm 0 n) := by
  rw [exact_origin_factor p hn,exact_origin_factor KiwiLean.R398.Arm.critical hn]
  change 2*(p:ℝ)*a*((1/2:ℝ)*_)≤_ ∧ _≤2*(p:ℝ)*B*((1/2:ℝ)*_)
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left cmp.1 p.2.1,mul_le_mul_of_nonneg_left cmp.2 p.2.1]

theorem measurable_fourOriginWord (free:Bool)(n:ℕ):MeasurableSet (fourOriginWord free n) := by
  apply ReadsColors.measurableSet (S:=boxAround 0 n) _ (finite_boxAround 0 n)
  intro ω ν eq
  have transfer {f g:Config}(H:EqOn f g (boxAround 0 n)):
      f∈fourOriginWord free n → g∈fourOriginWord free n:=by
    rintro ⟨dir,first,V,last,out,ord,ds,inj,col,paths⟩
    refine ⟨dir,first,V,last,out,ord,ds,inj,?_,paths⟩
    intro i z hz
    obtain ⟨nz,low,cc⟩:=col i z hz
    have inner:z∈boxAround 0 n:=by simpa only [boxAround,latticeDist,sub_zero,mem_ofPred_eq] using low.le
    exact ⟨nz,low,(H inner).symm.trans cc⟩
  exact ⟨transfer eq,transfer eq.symm⟩
#print axioms exact_origin_factor
#print axioms marker_comparison_to_same_layer
#print axioms measurable_fourOriginWord
end KiwiLean.R404.Triangular.OrdinaryArms
