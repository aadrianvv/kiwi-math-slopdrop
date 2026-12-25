import KiwiLean.R404.Dec25CorridorHomotheticRooms
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Basic

/-! A true inward/outward comparison for reentrant polygonal leaves.
All pieces dilate about ONE center, so the two comparison domains are
similar copies of one simply connected domain, not separate dilations of
its constituents. Rounded lattice boundaries may move at arbitrary rates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set Filter
open scoped Topology

def scaleAxis (c l u s:ℝ) : Set ℝ := Ioo (c+s*(l-c)) (c+s*(u-c))

theorem axis_about_kernel (R:ℕ→ℝ) (rp:∀n,0<R n) (l u:ℕ→ℤ) (c a b:ℝ)
    (left:a<c)(right:c<b) (lg:Tendsto (fun n=>(l n:ℝ)/R n) atTop (𝓝 a))
    (ug:Tendsto (fun n=>(u n:ℝ)/R n) atTop (𝓝 b)) (τ:ℝ)(tp:0<τ) :
    ∀ᶠ n in atTop, ∀z:ℤ, ((z:ℝ)/R n ∈ scaleAxis c a b (1-τ) → l n ≤ z ∧ z ≤ u n) ∧
       (l n ≤ z ∧ z ≤ u n → (z:ℝ)/R n ∈ scaleAxis c a b (1+τ)) := by
  have lp:=mul_pos tp (sub_pos.mpr left)
  have up:=mul_pos tp (sub_pos.mpr right)
  filter_upwards [lg.eventually_lt_const (show a<c+(1-τ)*(a-c) by linarith only [lp]),
    ug.eventually_const_lt (show c+(1-τ)*(b-c)<b by linarith only [up]),
    lg.eventually_const_lt (show c+(1+τ)*(a-c)<a by linarith only [lp]),
    ug.eventually_lt_const (show b<c+(1+τ)*(b-c) by linarith only [up])] with n bl br al ar z
  constructor
  · intro j
    have low: (l n:ℝ)<z:=(div_lt_div_iff_of_pos_right (rp n)).mp (bl.trans j.1)
    have high: (z:ℝ)<u n:=(div_lt_div_iff_of_pos_right (rp n)).mp (j.2.trans br)
    exact ⟨by exact_mod_cast low.le,by exact_mod_cast high.le⟩
  · rintro ⟨h,j⟩
    exact ⟨al.trans_le ((div_le_div_iff_of_pos_right (rp n)).mpr (by exact_mod_cast h)),
      ((div_le_div_iff_of_pos_right (rp n)).mpr (by exact_mod_cast j)).trans_lt ar⟩

def aboutRect (c a b:ℝ×ℝ) (s:ℝ) : Set (ℝ×ℝ) :=
  scaleAxis c.1 a.1 b.1 s ×ˢ scaleAxis c.2 a.2 b.2 s

def aboutKernel (c a b:ℝ×ℝ) : Prop := a.1<c.1 ∧ c.1<b.1 ∧ a.2<c.2 ∧ c.2<b.2

def aboutUnion {ι:Type*} (c:ℝ×ℝ)(a b:ι→ℝ×ℝ)(s:ℝ) : Set (ℝ×ℝ) := ⋃ i, aboutRect c (a i) (b i) s

theorem bracket_star_leaf {ι:Type*} [Fintype ι] (R:ℕ→ℝ) (rp:∀n,0<R n) (D:ℕ→ι→Rect)
    (c:ℝ×ℝ) (a b:ι→ℝ×ℝ) (inside:∀i,aboutKernel c (a i) (b i))
    (xl:∀i,Tendsto (fun n=>((D n i).xlo:ℝ)/R n) atTop (𝓝 (a i).1))
    (xh:∀i,Tendsto (fun n=>((D n i).xhi:ℝ)/R n) atTop (𝓝 (b i).1))
    (yl:∀i,Tendsto (fun n=>((D n i).ylo:ℝ)/R n) atTop (𝓝 (a i).2))
    (yh:∀i,Tendsto (fun n=>((D n i).yhi:ℝ)/R n) atTop (𝓝 (b i).2))
    (τ:ℝ)(tp:0<τ) :
    ∀ᶠ n in atTop, axialAt (R n) ⁻¹' aboutUnion c a b (1-τ) ⊆ ⋃i,(D n i).sites ∧
      (⋃i,(D n i).sites) ⊆ axialAt (R n) ⁻¹' aboutUnion c a b (1+τ) := by
  have sx(i:ι):=axis_about_kernel R rp _ _ _ _ _ (inside i).1 (inside i).2.1 (xl i) (xh i) τ tp
  have sy(i:ι):=axis_about_kernel R rp _ _ _ _ _ (inside i).2.2.1 (inside i).2.2.2 (yl i) (yh i) τ tp
  filter_upwards [Filter.eventually_all.mpr sx,Filter.eventually_all.mpr sy] with n gx gy
  constructor
  · intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    have x:= (gx i z.1).1 hi.1
    have y:= (gy i z.2).1 hi.2
    exact mem_iUnion.mpr ⟨i,x.1,x.2,y.1,y.2⟩
  · intro z hz
    obtain ⟨i,h1,h2,h3,h4⟩:=mem_iUnion.mp hz
    apply mem_iUnion.mpr
    exact ⟨i,(gx i z.1).2 ⟨h1,h2⟩,(gy i z.2).2 ⟨h3,h4⟩⟩

theorem star_room_topology {ι:Type*}[Nonempty ι] (c:ℝ×ℝ) (a b:ι→ℝ×ℝ)
    (inside:∀i,aboutKernel c (a i) (b i))(s:ℝ)(sp:0<s) :
    IsOpen (aboutUnion c a b s) ∧ ContractibleSpace (aboutUnion c a b s) := by
  have center(i:ι):c∈aboutRect c (a i) (b i) s := by
    have ax:=mul_neg_of_pos_of_neg sp (sub_neg.mpr (inside i).1)
    have bx:=mul_pos sp (sub_pos.mpr (inside i).2.1)
    have ay:=mul_neg_of_pos_of_neg sp (sub_neg.mpr (inside i).2.2.1)
    have by':=mul_pos sp (sub_pos.mpr (inside i).2.2.2)
    exact ⟨⟨by linarith only [ax],by linarith only [bx]⟩,by linarith only [ay],by linarith only [by']⟩
  have sc:StarConvex ℝ c (aboutUnion c a b s) :=
    starConvex_iUnion (fun i=>((convex_Ioo _ _).prod (convex_Ioo _ _)).starConvex (center i))
  refine ⟨isOpen_iUnion (fun _=> isOpen_Ioo.prod isOpen_Ioo),sc.contractibleSpace ?_⟩
  exact ⟨c,mem_iUnion.mpr ⟨Classical.arbitrary ι,center _⟩⟩

#print axioms bracket_star_leaf
#print axioms star_room_topology
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
