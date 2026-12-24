import KiwiLean.R404.Dec24PlanarSquareMaximum
/-! An elementary, quantitative filling lemma. The boundary of an embedded
square about any strictly interior image point has no continuous logarithm;
outside the compact image it has one. This yields stability of the *whole
filled square* from boundary closeness, without full-interior metric convergence. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set Topology GPSQuad unitInterval
open scoped unitInterval
abbrev Frame := {z : StdSquare // z∈frame}
def opposite (p : StdSquare) : StdSquare := (σ p.1,σ p.2)
theorem frame_opp {p:StdSquare} (h:p∈frame) : opposite p∈frame := by
  rcases h with a|a|a|a
  · exact Or.inr (Or.inl (by change 1-(p.1:ℝ)=1;rw [a];ring))
  · exact Or.inl (by change 1-(p.1:ℝ)=0;rw [a];ring)
  · exact Or.inr (Or.inr (Or.inr (by change 1-(p.2:ℝ)=1;rw [a];ring)))
  · exact Or.inr (Or.inr (Or.inl (by change 1-(p.2:ℝ)=0;rw [a];ring)))
def ant (p:Frame) : Frame := ⟨opposite p.val,frame_opp p.2⟩
theorem ant_cont : Continuous ant := by
  apply Continuous.subtype_mk
  exact (symmHomeomorph.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (symmHomeomorph.continuous.comp (continuous_snd.comp continuous_subtype_val))
theorem ant_ant (p:Frame) : ant (ant p)=p := by
  apply Subtype.ext;exact Prod.ext (symm_symm _) (symm_symm _)
theorem ant_ne (p:Frame) : opposite p.val ≠ p.val := by
  intro eq
  have x := congrArg (fun w:StdSquare=>(w.1:ℝ)) eq
  have y := congrArg (fun w:StdSquare=>(w.2:ℝ)) eq
  change 1-(p.val.1:ℝ)=p.val.1 at x
  change 1-(p.val.2:ℝ)=p.val.2 at y
  rcases p.2 with m|m|m|m <;> linarith

def bend (t : I) : Frame := ⟨(⟨min (2*(t:ℝ)) 1,le_min (mul_nonneg (by norm_num) t.2.1) zero_le_one,min_le_right _ _⟩,
  ⟨max (2*(t:ℝ)-1) 0,le_max_right _ _,max_le (by linarith only [t.2.2]) zero_le_one⟩),by
    rcases le_total (2*(t:ℝ)) 1 with h|h
    · exact Or.inr (Or.inr (Or.inl (max_eq_right (sub_nonpos.mpr h))))
    · exact Or.inr (Or.inl (min_eq_right h))⟩
theorem bend_cont : Continuous bend := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop
theorem bend_ends : ant (bend 0)=bend 1 := by
  apply Subtype.ext;apply Prod.ext <;> apply Subtype.ext <;> norm_num [ant,opposite,bend]
theorem frame_antipodal (f:C(Frame,ℝ)) : ∃ p,f p=f (ant p) := by
  let g := f.continuous.comp bend_cont
  let k := f.continuous.comp (ant_cont.comp bend_cont)
  have last : ant (bend 1)=bend 0 := by rw [←bend_ends,ant_ant]
  rcases le_total (f (bend 0)) (f (bend 1)) with c|c
  · obtain ⟨t,h⟩ := intermediate_value_univ₂ (a:=0) (b:=1) g k
      (show f (bend 0)≤f (ant (bend 0)) by rw [bend_ends];exact c)
      (show f (ant (bend 1))≤f (bend 1) by rw [last];exact c)
    exact ⟨bend t,h⟩
  · obtain ⟨t,h⟩ := intermediate_value_univ₂ (a:=1) (b:=0) g k
      (show f (bend 1)≤f (ant (bend 1)) by rw [last];exact c)
      (show f (ant (bend 0))≤f (bend 0) by rw [bend_ends];exact c)
    exact ⟨bend t,h⟩

def HasLog {A:Type*} [TopologicalSpace A] (f:A→ℂ) : Prop := ∃ L:C(A,ℂ),∀ u,(L u).exp=f u
theorem log_transport {A:Type*} [TopologicalSpace A] (H:C(I×A,ℂ)) (nz : ∀ a,H a≠0)
    (start : HasLog (fun z=>H (0,z))) : HasLog (fun z=>H (1,z)) := by
  obtain ⟨k,hk⟩ := start
  let m : C(I×A,{w:ℂ // w≠0}) := ⟨fun p=>⟨H p,nz p⟩,H.continuous.subtype_mk _⟩
  have ini (z:A) : m (0,z)=⟨Complex.exp (k z),Complex.exp_ne_zero _⟩ := Subtype.ext (hk z).symm
  let L := Complex.isCoveringMap_exp.liftHomotopy m k ini
  refine ⟨⟨fun z=>L (1,z), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  intro z
  exact congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts m k ini) (1,z))

theorem odd_no_log (f:Frame→ℂ) (nz : ∀ u,f u≠0) (odd : ∀ u, f (ant u)= -f u) : ¬ HasLog f := by
  rintro ⟨L,hL⟩
  obtain ⟨u,im⟩ := frame_antipodal ⟨fun v=>(L v).im,Complex.continuous_im.comp L.continuous⟩
  have re : (L u).re = (L (ant u)).re := by
    apply Real.exp_injective
    rw [←Complex.norm_exp,←Complex.norm_exp,hL,hL,odd,norm_neg]
  have e := congrArg Complex.exp (Complex.ext re im)
  rw [hL,hL,odd] at e
  exact nz _ (CharZero.eq_neg_self_iff.mp e)

def lerp (x y:StdSquare) (t:I) : StdSquare := (Icc.convexComb x.1 y.1 t,Icc.convexComb x.2 y.2 t)
theorem lerp_cont {A:Type*} [TopologicalSpace A] {x y:A→StdSquare}{t:A→I}
    (cx:Continuous x)(cy:Continuous y)(ct:Continuous t) : Continuous (fun u=>lerp (x u) (y u) (t u)) := by
  apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> change Continuous (fun u=> (1-(t u:ℝ))*_+ (t u:ℝ)*_) <;> fun_prop
@[simp] theorem lerp_z (x y:StdSquare) : lerp x y 0=x := Prod.ext (Icc.convexComb_zero _ _) (Icc.convexComb_zero _ _)
@[simp] theorem lerp_o (x y:StdSquare) : lerp x y 1=y := Prod.ext (Icc.convexComb_one _ _) (Icc.convexComb_one _ _)
theorem lerp_interior (x y:StdSquare)(i:x∉frame){t:I}(lt:(t:ℝ)<1) : lerp x y t∉frame := by
  change ¬(_ = 0 ∨ _ = 1 ∨ _ = 0 ∨ _ = 1) at i
  simp only [not_or] at i
  have strict (a b:I)(a₀:(a:ℝ)≠0)(a₁:(a:ℝ)≠1) : 0<(Icc.convexComb a b t:ℝ) ∧ (Icc.convexComb a b t:ℝ)<1 := by
    have low := mul_pos (sub_pos.mpr lt) (lt_of_le_of_ne a.2.1 a₀.symm)
    have high := mul_pos (sub_pos.mpr lt) (sub_pos.mpr (lt_of_le_of_ne a.2.2 a₁))
    have rem := mul_nonneg t.2.1 b.2.1
    have endR := mul_nonneg t.2.1 (sub_nonneg.mpr b.2.2)
    rw [Icc.coe_convexComb]
    exact ⟨by linarith, by linarith⟩
  have f:=strict x.1 y.1 i.1 i.2.1
  have s:=strict x.2 y.2 i.2.2.1 i.2.2.2
  exact fun h => h.elim f.1.ne' fun h=>h.elim f.2.ne fun h=>h.elim s.1.ne' s.2.ne

/-- A point in the embedded interior has nontrivial boundary index. -/
theorem inside_no_log (f:C(StdSquare,ℂ))(inj:Function.Injective f) (x:StdSquare)(hx:x∉frame) :
    ¬HasLog (fun u:Frame=>f x - f u.val) := by
  intro start
  let H : C(I×Frame,ℂ) := ⟨fun p=>f (lerp x (ant p.2).val p.1)-f p.2.val,
    (f.continuous.comp (lerp_cont continuous_const (continuous_subtype_val.comp (ant_cont.comp continuous_snd)) continuous_fst)).sub
      (f.continuous.comp (continuous_subtype_val.comp continuous_snd))⟩
  have nz (p:I×Frame) : H p≠0 := by
    intro z
    have e := inj (sub_eq_zero.mp z)
    by_cases c:(p.1:ℝ)=1
    · have eq : p.1=1 := Subtype.ext c
      exact ant_ne p.2 (by simpa only [eq,lerp_o,ant] using e)
    · exact (lerp_interior _ _ hx (lt_of_le_of_ne p.1.2.2 c)) (e.symm ▸ p.2.2)
  have a : HasLog (fun u=>H (0,u)) := by simpa only [H,ContinuousMap.coe_mk,lerp_z] using start
  apply odd_no_log (fun u=>H (1,u)) (fun u=>nz (1,u)) _ (log_transport H nz a)
  intro u
  simp [H,ant_ant]

/-- At every exterior point, contracting the parametrized disk produces
a continuous logarithm without choosing an argument on a disconnected complement. -/
theorem outside_has_log (f:C(StdSquare,ℂ))(y:ℂ)(outside:y∉range f) :
    HasLog (fun u:Frame=>y-f u.val) := by
  let o : StdSquare := (0,0)
  let H : C(I×Frame,ℂ) := ⟨fun p=>y-f (lerp o p.2.val p.1),
    continuous_const.sub (f.continuous.comp (lerp_cont continuous_const (continuous_subtype_val.comp continuous_snd) continuous_fst))⟩
  have nz (p:I×Frame) : H p≠0 := fun eq=>outside ⟨_,(sub_eq_zero.mp eq).symm⟩
  have init : HasLog (fun u=>H (0,u)) := by
    refine ⟨ContinuousMap.const _ (y-f o).log,fun u=>?_⟩
    simpa only [H,ContinuousMap.coe_mk,ContinuousMap.const_apply,lerp_z] using
      Complex.exp_log (show y-f o≠0 from fun eq=>outside ⟨o,(sub_eq_zero.mp eq).symm⟩)
  simpa only [H,ContinuousMap.coe_mk,lerp_o] using log_transport H nz init
#print axioms inside_no_log
#print axioms outside_has_log
end KiwiLean.R404.GPSBoundary
