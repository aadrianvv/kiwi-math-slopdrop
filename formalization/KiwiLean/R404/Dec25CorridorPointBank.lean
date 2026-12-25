import KiwiLean.R404.Dec25CorridorSeparationFromLimits
import KiwiLean.R404.Dec25CorridorNarrowSection

/-! A terminal collapsing to one physical point cannot leave a
macroscopic crossing, even if the precise clipped terminal disappears
on infinitely many meshes. This argument costs one ordinary one-arm
event of either colour; there is no condition on the room. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R398.Arm KiwiLean.R404.GPSRoom
open scoped ENNReal Classical Topology

theorem point_bank_budget {ε:ℝ}(p:0<ε):
    ∃M:ℕ,1≤M ∧ ∀(D P Q:Set Site)(c:Site)(a b:ℕ),20≤a → M*a≤b →
      P⊆boxAround c a → (P.Nonempty → ∀x∈Q,x∉boxAround c b) →
      (siteLaw critical).real (⋃e:Bool,colourCross D P Q e)≤ε:=by
  obtain ⟨k,kp,o⟩:=critical_boxArm_small (ε/2) (by linarith)
  obtain ⟨l,_,d⟩:=critical_boxArmBlack_small (ε/2) (by linarith)
  refine ⟨max k l,kp.trans (le_max_left ..),fun D P Q c a b ap sep inside outside=>?_⟩
  apply (measureReal_mono (s₂:=BoxArm c a b∪BoxArmBlack c a b) _).trans
  · apply (measureReal_union_le ..).trans
    have h:=o c a b ap ((Nat.mul_le_mul_right a (le_max_left k l)).trans sep)
    have f:=d c a b ap ((Nat.mul_le_mul_right a (le_max_right k l)).trans sep)
    linarith
  rintro u hit
  obtain ⟨e,x,xt,y,yt,path⟩:=mem_iUnion.mp hit
  have far:=outside ⟨x,xt⟩ y yt
  cases e
  · exact .inr ⟨x,inside xt,y,far,path.mono (fun _ hz=>by change (!u _)=true;rw [show u _=false from hz.2];rfl)⟩
  exact .inl ⟨x,inside xt,y,far,path.mono (fun _ hz=>hz.2)⟩

theorem point_bank_price (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (D:ℕ→Set Site)(P Q:ℕ→Rect)(z b c:ℝ×ℝ){g:ℝ}(gp:0<g)
    (p:PortLimit R P z z)(q:PortLimit R Q b c)(gap:AxisGap z z b c g):
    Tendsto (fun n=>(siteLaw critical).real (⋃e:Bool,colourCross (D n) (P n).sites (Q n).sites e))
      atTop (𝓝 0):=by
  apply tendsto_order.mpr
  refine ⟨fun _ h=>Filter.Eventually.of_forall fun _=>h.trans_le measureReal_nonneg,?_⟩
  intro ε ep
  obtain ⟨M,_,cost⟩:=point_bank_budget (show 0<ε/2 by linarith)
  obtain ⟨_,dist⟩:=separated_port_limits R rp P Q z z b c p q gp gap
  let t:=g/4
  let d:=t/(M+1:ℝ)
  have tp:0<t:=by dsimp only [t];linarith
  have hn:0<(M+1:ℝ):=by positivity
  have dp:0<d:=div_pos tp hn
  have md:(M:ℝ)*d<t:=by
    have e:d*(M+1:ℝ)=t:=div_mul_cancel₀ _ hn.ne'
    nlinarith
  let a:=fun n=>cellsAt (R n) d
  let h:=fun n=>cellsAt (R n) t
  have aa:=cellsAt_scaled R rp inf dp.le
  have bb:=cellsAt_scaled R rp inf tp.le
  filter_upwards [dist,(p.xh.sub p.xl).eventually_lt aa (by simpa only [sub_self] using dp),
    (p.yh.sub p.yl).eventually_lt aa (by simpa only [sub_self] using dp),
    (scaled_constant R inf 20).eventually_lt aa dp,(aa.const_mul (M:ℝ)).eventually_lt bb md,
    bb.eventually_lt_const (show t<g/2 by dsimp only [t];linarith)] with n distances wx wy large scales room
  have wx':(P n).xhi-(P n).xlo≤(a n:ℤ):=by
    rw [←sub_div] at wx
    exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp wx).le
  have wy':(P n).yhi-(P n).ylo≤(a n:ℤ):=by
    rw [←sub_div] at wy
    exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp wy).le
  have plenty:20≤a n:=by exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp large).le
  have sc:(M:ℝ)*((a n:ℝ)/R n)<(h n:ℝ)/R n:=scales
  rw [←mul_div_assoc] at sc
  have small:M*a n≤h n:=by exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp sc).le
  let v:Site:=((P n).xlo,(P n).ylo)
  apply (cost (D n) (P n).sites (Q n).sites v (a n) (h n) plenty small _ _).trans_lt (half_lt_self ep)
  · rintro w ⟨l,r,j,k⟩;rw [boxAround_eq_prod]
    change (_≤w.1 ∧ w.1≤_) ∧ (_≤w.2 ∧ w.2≤_)
    dsimp only [v,Prod.fst,Prod.snd];omega
  rintro ⟨w,l,r,j,k⟩ y hy hit
  have v0:v∈(P n).sites:=⟨le_rfl,l.trans r,le_rfl,j.trans k⟩
  have far:=distances.2.2 v v0 y hy
  have le:(latticeDist v y:ℝ)/R n≤(h n:ℝ)/R n:=
    div_le_div_of_nonneg_right (by exact_mod_cast (show latticeDist v y≤h n from hit)) (rp n).le
  exact (not_lt_of_ge le) (room.trans far)

theorem cauchy_of_crossing_mass_zero {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (D P Q:ℕ→Set Site)(b:Bool)(vanish:Tendsto (fun n=>(siteLaw critical).real
      (⋃e:Bool,colourCross (D n) (P n) (Q n) e)) atTop (𝓝 0)):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n) (P n) (Q n) b):=by
  apply eventCauchy_of_read_limit μ _ ∅
  simp only [errors,sdiff_empty,empty_sdiff,union_empty]
  apply squeeze_zero (fun _=>measureReal_nonneg) _ vanish
  intro n
  rw [(mp n).measureReal_preimage (measurable_colourCross ..).nullMeasurableSet]
  exact measureReal_mono (subset_iUnion (fun e=>colourCross (D n) (P n) (Q n) e) b)

#print axioms point_bank_price
#print axioms cauchy_of_crossing_mass_zero
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
