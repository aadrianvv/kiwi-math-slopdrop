import KiwiLean.R404.Dec25CorridorFourRoads
import KiwiLean.R398.Dec23CriticalStripWindows

/-! No macroscopic arm exponent: independent rectangles of one fixed
aspect force a positive density of microscopic radial road systems
uniformly on the real-mesh cofinal filter. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory Filter Clock KiwiLean.R398.Arm
open scoped Classical Topology

private theorem shorten_road {a b:ℤ}{w W h:ℕ}(wp:0<w)(wide:w≤W):
    horizontalRect a b W h ⊆ horizontalRect a b w h:=by
  rintro ω ⟨l,r,el,er,p⟩
  obtain ⟨u,v,hu,hv,walk⟩:=p.crosses_coordinate_slab (by omega : a<a+(w:ℤ)) el.le (by omega : a+(w:ℤ)≤r.1)
  refine ⟨u,v,hu,hv,walk.mono ?_⟩
  intro x hz
  exact ⟨hz.1.1,hz.2,hz.1.2.2⟩

theorem fixed_road_scale {ρ η:ℝ}(ip:0 < η)(thin:2*η < ρ):
    ∃ c:ℝ,0<c ∧ c≤1 ∧ ∀ᶠ R:ℝ in atTop,
      let a:=2*⌊η*R/16⌋₊
      let h:=⌊η*R/16⌋₊
      let s:=⌊η*R⌋₊
      let t:=⌈2*ρ*R⌉₊-a
      h<a ∧ a≤s ∧ h+100<s+1 ∧ s+1<a+t ∧ 2*(ρ*R)≤(a:ℝ)+t ∧
        2*((s:ℝ)+2)<ρ*R ∧ a+t≤⌊3*ρ*R⌋₊ ∧ c≤(siteLaw critical).real (⋂i:Fin 4,rayEvent a t h i):=by
  have pos:0<ρ:=by linarith
  obtain ⟨M,large⟩:=exists_nat_gt (32*(ρ+1)/η)
  have Mg:32*(ρ+1)<(M:ℝ)*η:=(div_lt_iff₀ ip).mp large
  have Mp:0<M:=by
    by_contra! h
    have eq:M=0:=by omega
    rw [eq] at Mg
    norm_num at Mg
    linarith
  obtain ⟨c,cp,price⟩:=critical_fixed_aspect M Mp
  refine ⟨min 1 (c^4),lt_min zero_lt_one (pow_pos cp 4),min_le_left ..,?_⟩
  have ii:Tendsto (fun R:ℝ=>η*R) atTop atTop:=(tendsto_const_mul_atTop_of_pos ip).mpr tendsto_id
  have sep:Tendsto (fun R:ℝ=>(ρ-2*η)*R) atTop atTop:=(tendsto_const_mul_atTop_of_pos (sub_pos.mpr thin)).mpr tendsto_id
  filter_upwards [ii.eventually (eventually_ge_atTop (400:ℝ)),sep.eventually (eventually_gt_atTop (6:ℝ)),
    eventually_ge_atTop (1:ℝ)] with R big gap NR
  let h:=⌊η*R/16⌋₊
  let a:=2*h
  let s:=⌊η*R⌋₊
  let L:=⌈2*ρ*R⌉₊
  let t:=L-a
  have hu:(h:ℝ)≤η*R/16:=Nat.floor_le (by positivity)
  have hl:=Nat.lt_floor_add_one (η*R/16)
  change η*R/16<(h:ℝ)+1 at hl
  have su:(s:ℝ)≤η*R:=Nat.floor_le (by positivity)
  have sl:=Nat.lt_floor_add_one (η*R)
  change η*R<(s:ℝ)+1 at sl
  have Lu: (L:ℝ)<2*ρ*R+1:=Nat.ceil_lt_add_one (by positivity)
  have Ll:2*ρ*R≤(L:ℝ):=Nat.le_ceil _
  have gap':6<ρ*R-2*(η*R):=by nlinarith only [gap]
  have low:16≤h:=by exact_mod_cast (show (16:ℝ)≤h by linarith only [big,hl])
  have As:(a:ℝ) = 2*(h:ℝ):=by simp [a]
  have asmall:a≤s:=by exact_mod_cast (show (a:ℝ)≤s by linarith only [As,hu,sl,big])
  have corn:h+100<s+1:=by exact_mod_cast (show (h:ℝ)+100<(s:ℝ)+1 by linarith only [hu,sl,big])
  have far:s+1<L:=by exact_mod_cast (show (s:ℝ)+1<L by linarith only [Ll,su,gap',big])
  have budget:a+t=L:=by dsimp only [t];omega
  have br:(a:ℝ)+t=L:=by exact_mod_cast budget
  have upper:L≤⌊3*ρ*R⌋₊:=by apply Nat.le_floor; linarith only [Lu,gap',big]
  have scaled:((32*(ρ+1))*R)≤((M:ℝ)*η)*R:=mul_le_mul_of_nonneg_right Mg.le (by linarith)
  have height:η*R/16≤2*(h:ℝ):=by linarith only [hl,big]
  have paid:(L:ℝ)≤M*((2*h:ℕ):ℝ):=by
    push_cast
    nlinarith only [Lu,NR,scaled,mul_le_mul_of_nonneg_left height (Nat.cast_nonneg M)]
  have wd:t≤M*(2*h):=by have := (Nat.cast_le (α:=ℝ)).mp (show (L:ℝ)≤((M*(2*h):ℕ):ℝ) by push_cast at paid ⊢;exact paid);omega
  have ha:h<a:=(show h<2*h by omega)
  refine ⟨ha,asmall,corn,by omega,by linarith only [Ll,br],
    by linarith only [gap',su],by omega,?_⟩
  rw [four_roads_probability ha]
  apply (min_le_right ..).trans
  exact pow_le_pow_left₀ cp.le ((price (2*h) (by omega) a (-(h:ℤ))).trans
    (measureReal_mono (shorten_road (by omega) wd))) _

#print axioms fixed_road_scale
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

