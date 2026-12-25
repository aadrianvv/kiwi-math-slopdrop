import KiwiLean.R404.Dec25CorridorOuterShoulders
import Mathlib.Topology.Order.LeftRightNhds

/-! Exactly the order of the annular cutoff quantifiers used by the
ranked problem. A single outer radius is chosen first, respecting all
macroscopic centers. Then co-countably many inner radii still approach
zero. Rounding the mark scale inside the true two-grid experiment does
not change the required strict disjointness of all physical supports. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Filter Set
open scoped Topology Classical

theorem calibrated_ring_radii {k:ℕ}(y:Fin k→ℝ×ℝ)(inj:Function.Injective y)
    {e γ:ℝ}(ep:0<e)(gp:0<γ)(B:Set ℝ)(bc:B.Countable)
    (E:ℝ→Set ℝ)(ec:∀ρ∉B,(E ρ).Countable):
    ∃ρ:ℝ,0<ρ ∧ 4*ρ<e ∧ Pairwise (fun i j=>7*ρ<γ*dist (y i) (y j)) ∧ ρ∉B ∧
       ∃ᶠ η in 𝓝[>] (0:ℝ),0<η ∧ η<ρ/4 ∧ η∉E ρ:=by
  let I:Type:={p:Fin k×Fin k // p.1≠p.2}
  let v:I→ℝ:=fun p=>γ*dist (y p.val.1) (y p.val.2)/7
  have pos(i:I):0<v i:=div_pos (mul_pos gp (dist_pos.mpr (fun z=>i.property (inj z)))) (by norm_num)
  obtain ⟨a,ap,margin⟩:=finite_gap v pos
  have kp:0<min a (e/4):=lt_min ap (div_pos ep (by norm_num))
  obtain ⟨ρ,hw,good⟩:=(bc.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr kp)
  obtain ⟨l,u⟩:=lt_min_iff.mp good.2
  refine ⟨ρ,good.1,by linarith,?_,hw,?_⟩
  · intro i j ne
    have d:=margin ⟨(i,j),ne⟩
    change 3*a < γ*dist (y i) (y j)/7 at d
    linarith only [l,ap,d]
  intro avoid
  obtain ⟨b,bp,ex⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp avoid
  have cut:0<min b (ρ/4):=lt_min bp (div_pos good.1 (by norm_num))
  obtain ⟨η,nE,ok⟩:=((ec ρ hw).dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr cut)
  exact ex ⟨ok.1,ok.2.trans_le (min_le_left ..)⟩ ⟨ok.1,ok.2.trans_le (min_le_right ..),nE⟩

theorem rounded_support_spacing {k:ℕ}(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    {γ ρ:ℝ}(gp:0<γ)(op:0<ρ)(y:Fin k→ℝ×ℝ)(spread:Pairwise (fun i j=>7*ρ<γ*dist (y i) (y j))):
    ∀ᶠ n in atTop,
      let A:=Finset.univ.image (fun i=>latticeFloorSite (⌊γ*R n⌋₊+1:ℝ) (y i))
      ∀i∈A,∀j∈A,i≠j→2*⌊3*ρ*R n⌋₊+1≤latticeDist i j:=by
  let K:=fun n=>(⌊γ*R n⌋₊:ℝ)+1
  have Kp(n):0<K n:=by dsimp only [K];positivity
  have growing:Tendsto (fun n=>γ*R n) atTop atTop:=(tendsto_const_mul_atTop_of_pos gp).mpr inf
  have kin:Tendsto K atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [growing.eventually (eventually_ge_atTop b)] with n ge
    exact ge.trans (Nat.lt_floor_add_one (γ*R n)).le
  have one:Tendsto (fun n=>(1:ℝ)/R n) atTop (𝓝 0):=by simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp inf
  have rat:Tendsto (fun n=>K n/R n) atTop (𝓝 γ):=by
    simpa only [K,add_div,add_zero] using (physical_floor_ratio R rp inf gp.le).add one
  have onePair (i j:Fin k):∀ᶠ n in atTop,i≠j→
      2*⌊3*ρ*R n⌋₊+1≤latticeDist (latticeFloorSite (K n) (y i)) (latticeFloorSite (K n) (y j)):=by
    by_cases eq:i=j
    · exact Eventually.of_forall (fun _ h=>(h eq).elim)
    filter_upwards [(moving_center_distance R K rp Kp kin rat (y i) (y j)).eventually_const_lt (spread eq)] with n h _
    have far:=(lt_div_iff₀ (rp n)).mp h
    have le:=Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) op.le) (rp n).le : 0≤3*ρ*R n)
    have gt: (2:ℕ)*⌊3*ρ*R n⌋₊ < latticeDist (latticeFloorSite (K n) (y i)) (latticeFloorSite (K n) (y j)):=by
      exact_mod_cast (show 2*(⌊3*ρ*R n⌋₊:ℝ)<(latticeDist (latticeFloorSite (K n) (y i)) (latticeFloorSite (K n) (y j)):ℝ) by nlinarith only [far,le,mul_pos op (rp n)])
    omega
  filter_upwards [eventually_all.mpr fun i=>eventually_all.mpr (onePair i)] with n h
  dsimp only
  intro i hi j hj ne
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hi
  obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hj
  exact h a b (fun e=>ne (congrArg (fun z=>latticeFloorSite (K n) (y z)) e))

#print axioms calibrated_ring_radii
#print axioms rounded_support_spacing
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
