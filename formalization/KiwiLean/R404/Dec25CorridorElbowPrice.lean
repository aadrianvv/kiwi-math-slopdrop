import KiwiLean.R404.Dec25CorridorElbowRails
import KiwiLean.R404.Dec25CorridorSeamObstruction

/-! A costed L-to-rectangles reduction. Counts only the original boundary
levels, two rows of ordinary stochastic relay gates and a single reflex
corner. No additional cluster limit on L-shaped domains, independence
of the sources, or probability premise about an individual gate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set Corridor ArmMenger MeasureTheory KiwiLean.R398.Arm
open scoped Classical BigOperators

private theorem corner_count (T:Bool→Finset ℤ)(c:Site)(q:Quadrant)(s:ℕ):
    Fintype.card (ElbowTip T c q s)≤(T false).card+(T true).card+3:=by
  let E:=elbowExtra T c q s
  change Fintype.card (Option (Σb:Bool,{y:ℤ//y∈E (!b)}))≤_
  rw [Fintype.card_option,Fintype.card_sigma,Fintype.sum_bool]
  simp only [Bool.not_true,Bool.not_false,Fintype.card_coe]
  have h0:(E false).card≤(T false).card+1:=Finset.card_insert_le _ _
  have h1:(E true).card≤(T true).card+1:=Finset.card_insert_le _ _
  omega

theorem latched_elbow_price {K:ℝ}(kp:0≤K)
    (shell: ∀c:Site,∀r h:ℕ,1≤r → r≤h → (siteLaw critical).real {u | shellArms 2 u c r h}≤K*((r:ℝ)/h)^(5/4:ℝ)):
    ∃ C ξ:ℝ,0<C ∧ 0<ξ ∧ ∀ {J:Type}
    (U:Rect)(c:Site)(q:Quadrant)(T:Bool→Finset ℤ)(base:Bool→ℤ)
    (r h s a H n:ℕ),0<s → r+2≤h → 0<r → 20≤a → a≤H → r+(r+(h+1)+2)≤a → s+1≤a →
    ∀(P Q:J→Set Site)(b:J→Bool),
    FixedBy (T false) (T true) (elbowBaseDomain U c q) →
    (∀j,FixedBy (T false) (T true) (P j)) → (∀j,FixedBy (T false) (T true) (Q j)) →
    (∀v,offLevels (T v) (elbowLevels c q s v) (r+(h+1)+2)) →
    (∀v z,z∈U.sites→base v≤axisCoord (!v) z ∧ axisCoord (!v) z<base v+((n*r:ℕ):ℤ)) →
    (∀j,∀z∈P j,∀v∈Q j,2*H<latticeDist z v) →
    (siteLaw critical).real {u | ∃j,
      let I:=CrossI (elbowLevels c q s) base r (r+(h+1)+2) n (elbowExtra T c q s) (elbowBaseDomain U c q)
      ¬(across (elbowBaseDomain U c q ∩ openSites (sameColour (b j) u)) (P j) (Q j) ↔
        read (fun v=>(elbowRect U c q v).sites∩openSites (sameColour (b j) u)) (P j) (Q j)
        (fun i:I=>boxAround (crossCenter (elbowLevels c q s) base r i.val) r) (fun i=>i.val.1))} ≤
      (2*n:ℕ)*(K*((((r+2:ℕ):ℝ))/h)^(5/4:ℝ))+
      ((T false).card+(T true).card+3:ℕ)*(C*((a:ℝ)/H)^ξ):=by
  obtain ⟨ξ,C,xp,cp,arm⟩:=critical_boxArm_power
  refine ⟨C,ξ,cp,xp,?_⟩
  intro J U c q T base r h s a H n sp rh rp ap aH ra sa P Q b d p q' normal span far
  let w:=r+(h+1)+2
  let E:=elbowExtra T c q s
  let D:=elbowBaseDomain U c q
  let I:=CrossI (elbowLevels c q s) base r w n E D
  let V:=ElbowTip T c q s
  let pts(i:I):=crossCenter (elbowLevels c q s) base r i.val
  let tips:=elbowTipSite T c q s
  let _ : Fintype I := inferInstanceAs (Fintype (CrossI (elbowLevels c q s) base r w n E D))
  let _ : Fintype V := inferInstanceAs (Fintype (ElbowTip T c q s))
  let G:=fun i:I=>{u:Config|shellArms 2 u (pts i) (r+2) h}
  let A:=fun i:V=>BoxArm (tips i) a H∪BoxArmBlack (tips i) a H
  have sub:∀v,T v⊆E v:=fun _ _ h=>Finset.mem_insert_of_mem h
  have buf:∀i:I,boxAround (pts i) (h+1)⊆D:=by
    intro i z hz
    exact cross_buffer sub d normal i ((show latticeDist _ z≤h+1 from hz).trans (show h+1≤w by dsimp [w];omega))
  apply (measureReal_mono (s₂:=(⋃i,G i)∪⋃i,A i) ?_).trans
  · apply (measureReal_union_le ..).trans
    apply add_le_add
    · apply (measureReal_iUnion_fintype_le ..).trans
      calc _ ≤ ∑_i:I,K*((((r+2:ℕ):ℝ))/h)^(5/4:ℝ) := Finset.sum_le_sum (fun i _=>shell (pts i) _ _ (by omega) rh)
           _ ≤ _ :=by
             rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
             apply mul_le_mul_of_nonneg_right _ (by positivity)
             exact_mod_cast (show Fintype.card I≤2*n by
               simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using
                 (Fintype.card_le_of_injective (fun i:I=>i.val) Subtype.val_injective))
    · apply (measureReal_iUnion_fintype_le ..).trans
      calc _ ≤ ∑_i:V,C*((a:ℝ)/H)^ξ := Finset.sum_le_sum (fun i _=>arm (tips i) a H ap aH)
           _ ≤ _ :=by
             rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
             apply mul_le_mul_of_nonneg_right _ (by positivity)
             exact_mod_cast corner_count T c q s
  rintro u ⟨j,no⟩
  by_contra outside
  have inside:∀i:I,¬shellArms 2 u (pts i) (r+2) h:=fun i yes=>outside (.inl (mem_iUnion.mpr ⟨i,yes⟩))
  have clear:CornerClear (openSites (sameColour (b j) u)) (fun v:V=>boxAround (tips v) a) (fun v=>boxAround (tips v) H):=by
    intro i hit
    have old:u∈A i:=by
      cases hb:b j <;> rw [hb] at hit
      · exact .inr hit
      · exact .inl hit
    exact outside (.inr (mem_iUnion.mpr ⟨i,old⟩))
  have glue:=physical_gate_relay u (b j) pts r h rh buf inside
  rw [←sameColour_sites u (b j)] at glue
  exact no (elbow_level_read U c q T base r (h+1) s a H n sp (by omega) ra sa _ _ _
    d (p j) (q' j) normal span rp clear (far j) glue)

#print axioms latched_elbow_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

