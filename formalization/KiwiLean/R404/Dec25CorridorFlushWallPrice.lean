import KiwiLean.R404.Dec25CorridorCalibratedSide
import KiwiLean.R404.Dec25CorridorSkinnyBank

/-! A flat segment in a rectangular leaf need not have clearance on
its outward side, even at any fixed mesh. Either the full three-arm
comparison fits, or the real domain wall itself traps every missed-bank
arm into one of two endpoint boxes. The two estimates share one choice
of scales and do not assume any lower bound on edge separation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory Shore KiwiLean.R398.Arm
open KiwiLean.R398 (flipColors)
open scoped Classical

theorem flush_side_budget {β:ℝ}(bp:0 < β):
    ∃ M:ℕ,1≤M ∧ ∀{ε:ℝ},0 < ε→∃K n:ℕ,1≤K ∧ 1≤n ∧
    ∀ {l h k:ℤ}{r t H N:ℕ}(D P:Set Site), h<l+((N*r:ℕ):ℤ) →
      n≤r → K*(r+1)<t → 20≤t+2+r → M*(t+2+r)≤H →
      ((∀z:Site,l≤z.1→z.1≤h→k≤z.2→z.2≤k+((t:ℤ)+2)→z∈D) ∨
       (∀z∈D,l≤z.1→z.1≤h→z.2≤k+((t:ℤ)+2))) →
      (∀a∈P,∀x:ℤ,l≤x→x≤h→a∉boxAround (x,k) (t+2)) →
      (∀a∈P,a∉boxAround (l,k) H ∧ a∉boxAround (h,k) H) →
      (siteLaw critical).real {u | ∃ b:Bool,
        ¬(across (D∩{z|u z=b}) P (aboveStrip l h k r) ↔
          across (D∩{z|u z=b}) P (flatSide l h k))}
        ≤ (N:ℝ)*(ε*(r+1:ℕ)/t)+2*β :=by
  obtain ⟨M,mp,old⟩:=calibrated_side_budget bp
  obtain ⟨M',_,vert⟩:=critical_boxArm_small (β/2) (by linarith)
  refine ⟨max M M',mp.trans (le_max_left ..),fun {ε} ep=>?_⟩
  obtain ⟨K,n,kp,np,side⟩:=old ep
  refine ⟨K,n,kp,np,fun {l h k r t H N} D P len nr big twenty scale test far ends=>?_⟩
  rcases test with fit|roof
  · exact side D P len nr big twenty ((Nat.mul_le_mul_right _ (le_max_left M M')).trans scale) fit far ends
  let C:=sideEnds l h k
  let E:=fun c=>BoxArm c (t+2+r) H ∪ BoxArmBlack c (t+2+r) H
  have one(c:Site):(siteLaw critical).real (E c)≤β:=by
    have p:=vert c (t+2+r) H twenty ((Nat.mul_le_mul_right _ (le_max_right M M')).trans scale)
    have q:(siteLaw critical).real (BoxArmBlack c (t+2+r) H)≤β/2:=(flip_le _).trans p
    have j:=measureReal_union_le (μ:=siteLaw critical) (BoxArm c (t+2+r) H) (BoxArmBlack c (t+2+r) H)
    dsimp only [E]
    linarith
  have sub:{u:Config|∃b:Bool,¬(across (D∩{z|u z=b}) P (aboveStrip l h k r) ↔
        across (D∩{z|u z=b}) P (flatSide l h k))} ⊆ ⋃c∈C,E c:=by
    rintro u ⟨b,miss⟩
    have back:across (D∩{z|u z=b}) P (flatSide l h k)→across (D∩{z|u z=b}) P (aboveStrip l h k r):=by
      rintro ⟨a,ma,v,mv,w⟩;exact ⟨a,ma,v,segment_in_strip _ _ _ _ mv,w⟩
    have bad:across (D∩{z|u z=b}) P (aboveStrip l h k r) ∧ ¬across (D∩{z|u z=b}) P (flatSide l h k):=by tauto
    rcases skinny_segment_read roof far bad.1 with hit|⟨c,hc,x,hx,a,pa,w⟩
    · exact (bad.2 hit).elim
    refine mem_iUnion₂.mpr ⟨c,hc,?_⟩
    have endc:c=(l,k) ∨ c=(h,k):=by simpa only [sideEnds,Finset.mem_insert,Finset.mem_singleton] using hc
    have away:a∉boxAround c H:=endc.elim (fun h=>h ▸ (ends a pa).1) (fun h=>h ▸ (ends a pa).2)
    cases b
    · exact .inr ⟨x,hx,a,away,w.mono (by intro z hz;change u z=false at hz;change (!u z)=true;rw [hz];rfl)⟩
    exact .inl ⟨x,hx,a,away,w⟩
  have allheads: (siteLaw critical).real (⋃c∈C,E c) ≤ 2*β:=by
    apply (measureReal_biUnion_finset_le C E).trans
    calc ∑c∈C,(siteLaw critical).real (E c) ≤ ∑ _c∈C,β :=Finset.sum_le_sum (fun c _=>one c)
      _ = (C.card:ℝ)*β:=by simp
      _ ≤ 2*β:=mul_le_mul_of_nonneg_right (by exact_mod_cast side_ends_count l h k) bp.le
  exact ((measureReal_mono sub (measure_ne_top _ _)).trans allheads).trans (le_add_of_nonneg_left (by positivity))

#print axioms flush_side_budget
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


