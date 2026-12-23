import KiwiLean.R404.Dec23PhysicalFourBoxBudget
import KiwiLean.R404.Dec23FourArmFisherBootstrap
import KiwiLean.R404.Dec23OrdinaryStripGeometry
import KiwiLean.R404.Dec23PhysicalDyadicShells

/-! The full finite-scale Fisher input at one fixed *fraction* of the
observation scale follows from a single four-arm upper bound. That
fraction may depend on the compact near-critical parameter budget, not
on the observation radius, tested size, dyadic level or derivative. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

def FourBoxWindow (p:ℝ→Icc (0:ℝ) 1) (Λ b K:ℝ) : Prop :=
  ∀ᶠ R:ℝ in atTop, |(p R:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) ∧
    ∀u:Icc (0:ℝ) 1,(u:ℝ)∈paramSpan (p R) → FourPower u (b*R) K

private theorem reflected_near {p:Icc (0:ℝ) 1} {x:ℝ} (h:|(p:ℝ)-(critical:ℝ)|≤x):
    |(unitInterval.symm p:ℝ)-1/2|≤x := (reflected_radius p).le.trans h

theorem fisher_at_fraction_from_four_boxes {c η Λ b₀ K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Λ0:0≤Λ) (b₀p:0<b₀) (K1:1≤K) {p:ℝ→Icc (0:ℝ) 1} (input:FourBoxWindow p Λ b₀ K):
    ∃ δ:ℝ,0<δ ∧ FisherGeometry (fun T => p (T/δ)) := by
  obtain ⟨M,D,env⟩:=criticalEnvelope_of_disk hc hη disk
  let V:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D V)
  have V1:1≤V:=K1.trans (tripleCoeff_ge K1 M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans V1).trans (completeCoeff_ge _ _ _))
  obtain ⟨b,bp,bb,pay⟩:=finite_radius_budget B0 Λ0 b₀p (lt_min zero_lt_one (show 0<c/4 by positivity))
  obtain ⟨d,k,U,d2,kp,Up,arms⟩:=near_box_arms_all_integer_scales hc (disk.limit hη) env K1
  have dp:0<d:=by linarith
  let δ:=b/d
  have δp:0<δ:=div_pos bp dp
  obtain ⟨a,q,ap,qp,_,strip⟩:=record_stripWindow_scale Λ0 V1 bp
  let J:=max 100 ⌈3*δ/a⌉₊
  let v:ℝ:=min q 1
  let A:=v^(2*J+1)
  have A0:0<A:=pow_pos (lt_min qp zero_lt_one) _
  have A1:A≤1:=pow_le_one₀ (lt_min qp zero_lt_one).le (min_le_right _ _)
  have Jbig:100≤J:=le_max_left _ _
  have Ja:3*δ≤(J:ℝ)*a:= (div_le_iff₀ ap).mp ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 100 ⌈3*δ/a⌉₊)))
  have decay:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  have posScale:∀ᶠ R:ℝ in atTop, 2≤a*R:=
    ((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually (eventually_ge_atTop _)
  have usable:∀ᶠ R:ℝ in atTop,(1/4:ℝ)≤(p R:ℝ) ∧ (1/4:ℝ)≤1-(p R:ℝ) ∧
      ∀s:ℕ,0<s→((4*s:ℕ):ℝ)≤δ*R→FisherPublishedInputs s 80 (p R) U k (A^4) A (A^4) (A^4) A := by
    filter_upwards [input,posScale,eventually_gt_atTop (0:ℝ),decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))]
      with R cond height Rp tiny
    have near:=cond.1
    have cost:|(p R:ℝ)-(critical:ℝ)|*(B*(b*R)^(3/4:ℝ))≤min 1 (c/4):=by
      calc _ ≤ (Λ*R^(-(3/4:ℝ)))*(B*(b*R)^(3/4:ℝ)):=mul_le_mul_of_nonneg_right near (mul_nonneg B0 (Real.rpow_nonneg (mul_pos bp Rp).le _))
           _ = Λ*B*b^(3/4:ℝ):=by rw [Real.mul_rpow bp.le Rp.le,Real.rpow_neg Rp.le]; field_simp [(Real.rpow_pos_of_pos Rp (3/4:ℝ)).ne']
           _ ≤ _ := pay
    have ready:FourReady (p R) (b*R) K M D:=⟨near.trans tiny.le,cost.trans (min_le_left _ _),fun u hu=>(cond.2 u hu).mono (mul_le_mul_of_nonneg_right bb Rp.le)⟩
    have span (q':Icc (0:ℝ) 1) (cl:|(q':ℝ)-(critical:ℝ)|≤|(p R:ℝ)-(critical:ℝ)|):
        ∀u:Icc (0:ℝ) 1,(u:ℝ)∈Ioo (min (q':ℝ) (1/2)) (max (q':ℝ) (1/2))→RectArmPower u ⌊b*R⌋₊ V:=by
      intro u hu
      refine ready.rectangle env K1 cl ?_ ?_
      simpa only [paramSpan,show (critical:ℝ)=1/2 from rfl,min_comm (q':ℝ),max_comm (q':ℝ)] using hu
      exact (Nat.floor_le (mul_pos bp Rp).le).trans (by linarith only [mul_pos bp Rp])
    let m:=⌊a*R⌋₊
    have m1:1≤m:=Nat.le_floor (by linarith)
    have red:=strip_clip (strip (by linarith only [height]) near (span (p R) le_rfl))
    have black:=strip_clip (strip (by linarith only [height]) (reflected_near near) (span (unitInterval.symm (p R)) (reflected_radius _).le))
    have hi:=abs_le.mp ready.range
    have ce:(critical:ℝ)=1/2:=rfl
    refine ⟨by linarith only [hi.1,ce],by linarith only [hi.2,ce],?_⟩
    intro s hs size
    have Lroom (L:ℕ) (lvl:L≤4*s):d*(L:ℝ)≤b*R:=by
      have Lhs:(L:ℝ)≤δ*R:=(by exact_mod_cast lvl : (L:ℝ)≤((4*s:ℕ):ℝ)).trans size
      calc _ ≤ d*(δ*R):=mul_le_mul_of_nonneg_left Lhs dp.le
           _ = b*R:=by unfold δ; field_simp
    have cmp:=arms ready (cost.trans (min_le_right _ _))
    apply fisher_from_true_strips (fun L hL lvl=>(cmp L hL (Lroom L lvl)).2) (fun L hL lvl=>(cmp L hL (Lroom L lvl)).1) red black hs m1 Jbig (by decide)
    have aHalf:a*R/2≤(m:ℝ):=by linarith only [Nat.lt_floor_add_one (a*R),height]
    have w := mul_le_mul_of_nonneg_right Ja Rp.le
    have v := mul_le_mul_of_nonneg_left aHalf (Nat.cast_nonneg J)
    have s6:(6*(s:ℝ))≤(J:ℝ)*(m:ℝ):=by push_cast at size; linarith only [size,w,v]
    exact_mod_cast s6
  refine ⟨δ,δp,U,k,A^4,A,A^4,A^4,A,1/4,Up.le,kp,by positivity,A0,A1,by positivity,by positivity,A0,by norm_num,?_⟩
  have time:Tendsto (fun T:ℝ=>T/δ) atTop atTop:=by
    simpa only [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr δp)
  filter_upwards [time.eventually usable] with T ht
  refine ⟨ht.1,ht.2.1,fun s hs size=>ht.2.2 s hs ?_⟩
  have eq:δ*(T/δ)=T:=by field_simp [δp.ne']
  rwa [eq]

#print axioms fisher_at_fraction_from_four_boxes
end KiwiLean.R404.Triangular
