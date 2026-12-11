import KiwiLean.ClumsyPacking.AuditA4CombineCharges

namespace KiwiLean.AuditA4
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] {k N : ℕ} [NeZero N]
variable (C : ι → Shape k) (F : Finset (ι×Torus N))

def capacityRate (k : ℕ) : ℝ := if Even k then evenRate k else oddRate k

theorem torus_density_lower (hk : 0<k) (hN : 8*(k:ℤ)+4<(N:ℤ))
    (hPack : isPacking (fun i => reducedCells N (C i)) F)
    (hMax : ∀ i,maximalAt (fun i => reducedCells N (C i)) F i) :
    1 ≤ ((F.biUnion (translateTile (fun i => reducedCells N (C i)))).card:ℝ) /
      Fintype.card (Torus N) * capacityRate k := by
  classical
  let w := placementWeight F
  let a (i : ι) := (C i).cells.card
  let h (i : ι) := hCount (C i)
  let v (i : ι) := vCount (C i)
  let P := weighted w (fun _ => 1)
  let d := weighted w (fun i => a i)
  let H := weighted w (fun i => h i)
  let V := weighted w (fun i => v i)
  let E (i : ι) := torusSurplus C F i
  let D (i : ι) := weighted w (fun j => shapeDeficit (N:=N) C j i)
  have hBox : 2*((k:ℤ)-1)<(N:ℤ) := by linarith
  have hN₂ : 2<(N:ℤ) := by omega
  have hBig : 2*(2*((k:ℤ)-1)+1)<(N:ℤ) := by linarith
  have hw (i : ι) : 0≤w i := by unfold w placementWeight; positivity
  have hA (i : ι) : a i≤k := (C i).card_le
  have hT (i : ι) : h i+v i+1=a i := direction_sum (C i)
  have hF : F.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨t,ht⟩ := hMax i 0
    exact ⟨t,(Finset.mem_filter.mp ht).1⟩
  have hP : 0<P := by
    have HW := weighted_type_sum F (fun _ => 1)
    simp only [Nat.cast_one] at HW
    change 0<weighted (placementWeight F) (fun _ => 1)
    rw [HW]
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one]
    exact div_pos (by exact_mod_cast Finset.card_pos.mpr hF) (by positivity)
  have he (i : ι) : 0≤E i := by unfold E torusSurplus; positivity
  have hδ (i : ι) : 0≤D i := Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (Nat.cast_nonneg _))
  have eqBudget (i : ι) : 1+E i+D i=d*a i-H*h i-V*v i :=
    torus_deficit_budget C F hN₂ hBox i (hMax i)
  have hTest (i : ι) : 1≤d*a i-H*h i-V*v i := by linarith [eqBudget i,he i,hδ i]
  have hOcc :
      ((F.biUnion (translateTile (fun i => reducedCells N (C i)))).card:ℝ) /
        Fintype.card (Torus N)=d := by
    symm
    rw [show d=weighted (placementWeight F) (fun i => (C i).cells.card) from rfl,weighted_type_sum,
      occupied_card _ F hPack]
    congr 2
    exact Finset.sum_congr rfl fun t _ => by
      unfold reducedCells
      symm
      apply Finset.card_image_of_injOn
      intro p hp q hq h
      exact eq_of_reduce_eq_inBox hBox (shape_inBox (C t.1) ⟨p,hp⟩) (shape_inBox (C t.1) ⟨q,hq⟩) h
  rw [hOcc]
  by_cases hkE : Even k
  · rw [capacityRate,ite_eq_left hkE]
    by_contra! hSmall
    have hk₂ : 2≤k := by obtain ⟨x,hx⟩ := hkE; omega
    obtain ⟨hFull,_⟩ := scalar_forest_implies_all_full hk₂ w a h v hw hA hT hP hTest hSmall
    have hT' (i : ι) : h i+v i+1=k := (hT i).trans (hFull i)
    obtain ⟨b,c,hU,hsign⟩ := even_select_direction hkE w h v hw hT' hP
    let x (i : ι) : ℕ := if b then h i else v i
    let y (i : ι) : ℕ := if b then v i else h i
    let X := weighted w (fun i => x i)
    let Y := weighted w (fun i => y i)
    let u : ℝ := (x c:ℝ)-y c
    let m : ℝ := (X-Y)/P
    have hU' : 1≤u := by cases b <;> simpa [u,x,y] using hU
    have hYle : Y≤X := by cases b <;> simpa [Y,X,x,y] using hsign
    have hM : 0≤m := div_nonneg (sub_nonneg.mpr hYle) hP.le
    have hdm : X-Y=P*m := by unfold m; field_simp
    have hS : X+Y=P*((k:ℝ)-1) := by
      rw [←weighted_add,←weighted_const]
      apply congrArg (weighted w)
      funext i
      have hh := hT' i
      have Hxy : x i+y i+1=k := by cases b <;> simp [x,y] <;> omega
      exact eq_sub_iff_add_eq.mpr (by exact_mod_cast Hxy)
    have hC : (x c:ℝ)+y c=(k:ℝ)-1 := by
      exact eq_sub_iff_add_eq.mpr (by have hh := hT' c; cases b <;> simp [x,y] <;> exact_mod_cast (by omega : _))
    have hd : d=P*k := by
      change weighted w (fun i => a i)=_
      simp_rw [hFull]
      exact weighted_const w k
    have hEq : 1+E c+D c=P*((k:ℝ)^2-(((k:ℝ)-1)^2+m*u)/2) := by
      have hh := eqBudget c
      rw [hFull c,hd] at hh
      have z' : 1+E c+D c=P*k*k-X*x c-Y*y c := by
        cases b <;> simp [X,Y,x,y] <;> linarith
      have hX : X=P*((k:ℝ)-1+m)/2 := by nlinarith
      have hY : Y=P*((k:ℝ)-1-m)/2 := by nlinarith
      have hx : (x c:ℝ)=((k:ℝ)-1+u)/2 := by dsimp [u]; linarith
      have hy : (y c:ℝ)=((k:ℝ)-1-u)/2 := by dsimp [u]; linarith
      calc
        _ = _ := z'
        _ = _ := by rw [hX,hY,hx,hy]; ring
    have cap : 1≤P*evenCapacity k := by
      by_cases hDef : 0<shapeDeficit (N:=N) C c c
      · exact even_defect_finish hP.le (mul_nonneg hM (by linarith))
          (defect_surplus C F c hN₂ hBox hPack hMax hDef) hEq
      · have hSat : hCount (C c)^2+vCount (C c)^2+
              (diff (reducedCells N (C c)) (reducedCells N (C c))).card=(C c).cells.card^2 := by
          have HD := shape_forest_difference (C c) (C c) hN₂ hBox
          unfold shapeDeficit at hDef
          rw [pow_two,pow_two,pow_two]
          omega
        have hcnt : axisCount b (C c)=x c := by cases b <;> rfl
        have hxpos : 0<x c := by
          have hcast : 0<(x c:ℝ) := by dsimp [u] at hU'; linarith [Nat.cast_nonneg (α:=ℝ) (y c)]
          exact_mod_cast hcast
        have Hrun := direction_run_of_saturation (C c) b hN₂ hBox hBig hSat
          (by change 0<axisCount b (C c); rw [hcnt]; exact hxpos)
        obtain ⟨r,hr⟩ := Hrun
        have hℓ : axisCount b (C c)≤k := by
          rw [hcnt]
          have htc := hT' c
          cases b <;> simp [x] <;> omega
        have hc := weighted_run_surplus C F c b r hN hℓ hr hMax
        have hx' (i : ι) : axisCount b (C i)=x i := by cases b <;> rfl
        simp_rw [hx'] at hc
        change P*(x c:ℝ)-X≤E c at hc
        have HM : P*(u-m)/2=P*(x c:ℝ)-X := by dsimp [u]; nlinarith [show P*((x c:ℝ)+y c)=_ by rw [hC]]
        exact even_run_finish hP.le hM hU' (hδ c) (HM ▸ hc) hEq
    have Hcap : d*evenRate k=P*evenCapacity k := by
      rw [hd]; unfold evenRate evenCapacity
      field_simp
    linarith
  · rw [capacityRate,ite_eq_right hkE]
    have hd : P≤d := weighted_mono w hw (fun i => by have J := hT i; exact_mod_cast (show 1≤a i by omega))
    have hd0 : 0<d := hP.trans_le hd
    have hSum : H+V=d-P := weighted_tree_identity w _ _ _
      (fun i => eq_sub_iff_add_eq.mpr (by exact_mod_cast hT i))
    have hsk : d/P≤k := by
      refine (div_le_iff₀ hP).mpr ?_
      change d≤(k:ℝ)*P
      rw [mul_comm (k:ℝ),←weighted_const]
      exact weighted_mono w hw (fun i => by exact_mod_cast hA i)
    exact odd_lower_bound d hd0.le (div_pos hd0 hP) hsk
      (normalize_forest_budget hP hd0 hSum (weighted_forest_bound w _ _ _ hw hTest))

#print axioms torus_density_lower
end
end KiwiLean.AuditA4
