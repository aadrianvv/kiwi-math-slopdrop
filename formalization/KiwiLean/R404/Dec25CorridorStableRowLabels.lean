import KiwiLean.R404.Dec25CorridorPhysicalScales
import KiwiLean.R404.Dec25CorridorRailGeometry
import KiwiLean.R404.Dec25CorridorStableLeafPattern
import KiwiLean.R404.Dec25CorridorMiddlePadding

/-! A row origin is chosen once, before the mesh, away from a countable
family of aperture endpoints. Thus the active/inactive bit of EACH gate
is eventually constant, including the two putative equality cases at
distance exactly its buffer; a jump at equality is not assumed away. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set Filter Real
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem regular_row_origin {I:Type*}[Countable I]
    (x:I→ℝ)(offset:ℕ→ℕ→ℝ){l r:ℝ}(lr:l < r):
    ∃b∈Ioo l r,∀m j:ℕ,∀i,b+offset m j≠x i:=by
  let Z:Set ℝ:=range fun t:ℕ×ℕ×I=>x t.2.2-offset t.1 t.2.1
  have sm:Z.Countable:=countable_range _
  obtain ⟨b,away,near⟩:=(sm.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr lr)
  refine ⟨b,near,fun m j i eq=>away ?_⟩
  exact ⟨(m,j,i),by dsimp only;linarith⟩

theorem scaled_integer_order (R:ℕ→ℝ)(rp:∀n,0 < R n)(a b:ℕ→ℤ){x y:ℝ}
    (la:Tendsto (fun n=>(a n:ℝ)/R n) atTop (𝓝 x))
    (lb:Tendsto (fun n=>(b n:ℝ)/R n) atTop (𝓝 y))(ne:x≠y):
    ∀ᶠ n in atTop,(a n≤b n ↔ x < y) ∧ (a n < b n ↔ x < y):=by
  rcases ne.lt_or_gt with lo|hi
  · filter_upwards [la.eventually_lt lb lo] with n ok
    have atN:a n < b n:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp ok
    exact ⟨iff_of_true atN.le lo,iff_of_true atN lo⟩
  filter_upwards [lb.eventually_lt la hi] with n ok
  have atN:b n < a n:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp ok
  exact ⟨iff_of_false atN.not_ge hi.not_gt,iff_of_false atN.not_gt hi.not_gt⟩

theorem cofinal_off_level_bits {I:Type*}[Fintype I](R:ℕ→ℝ)(rp:∀n,0 < R n)
    (x:ℕ→I→ℤ)(v:I→ℝ)(cent:ℕ→ℤ)(w:ℕ→ℕ){k d:ℝ}
    (levels:∀i,Tendsto (fun n=>(x n i:ℝ)/R n) atTop (𝓝 (v i)))
    (cg:Tendsto (fun n=>(cent n:ℝ)/R n) atTop (𝓝 k))
    (wg:Tendsto (fun n=>(w n:ℝ)/R n) atTop (𝓝 d))
    (stable:∀i,v i≠k-d ∧ k+d≠v i):
    ∀ᶠ n in atTop,offLevels (Finset.univ.image (x n)) (cent n) (w n) ↔ ∀i,v i < k-d ∨ k+d < v i:=by
  have al:Tendsto (fun n=>((cent n-(w n:ℤ):ℤ):ℝ)/R n) atTop (𝓝 (k-d)):=by
    simpa only [Int.cast_sub,Int.cast_natCast,sub_div] using cg.sub wg
  have ar:Tendsto (fun n=>((cent n+(w n:ℤ):ℤ):ℝ)/R n) atTop (𝓝 (k+d)):=by
    simpa only [Int.cast_add,Int.cast_natCast,add_div] using cg.add wg
  have one(i:I):∀ᶠ n in atTop,(x n i < cent n-w n ∨ cent n+w n < x n i) ↔ v i < k-d ∨ k+d < v i:=by
    filter_upwards [scaled_integer_order R rp (fun n=>x n i) _ (levels i) al (stable i).1,
      scaled_integer_order R rp _ (fun n=>x n i) ar (levels i) (stable i).2] with n l r
    exact or_congr l.2 r.2
  filter_upwards [Filter.eventually_all.mpr one] with n all
  constructor
  · intro h i
    exact (all i).mp (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  intro h y hy
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
  exact (all i).mpr (h i)

theorem cofinal_grid_site (R:ℕ→ℝ)(rp:∀n,0 < R n)(p:ℕ→Site){a b:ℝ}
    (px:Tendsto (fun n=>((p n).1:ℝ)/R n) atTop (𝓝 a))
    (py:Tendsto (fun n=>((p n).2:ℝ)/R n) atTop (𝓝 b))
    (X Y:Finset ℝ)(x y:ℕ→ℝ→ℤ)
    (mx:∀u∈X,Tendsto (fun n=>(x n u:ℝ)/R n) atTop (𝓝 u))
    (my:∀u∈Y,Tendsto (fun n=>(y n u:ℝ)/R n) atTop (𝓝 u))
    (nx:a∉X)(ny:b∉Y):
    ∀ᶠ n in atTop,∀test:(↥X→Bool)→(↥Y→Bool)→Bool,
      p n∈gridSet X Y (x n) (y n) test ↔ test (fun i=>decide (a < i.val)) (fun j=>decide (b < j.val))=true:=by
  have ax(i:↥X):∀ᶠ n in atTop,(p n).1≤x n i.val ↔ a < i.val:=
    (scaled_integer_order R rp _ _ px (mx _ i.property) (fun e=>nx (e.symm ▸ i.property))).mono fun _ h=>h.1
  have ay(i:↥Y):∀ᶠ n in atTop,(p n).2≤y n i.val ↔ b < i.val:=
    (scaled_integer_order R rp _ _ py (my _ i.property) (fun e=>ny (e.symm ▸ i.property))).mono fun _ h=>h.1
  filter_upwards [Filter.eventually_all.mpr ax,Filter.eventually_all.mpr ay] with n u v test
  change test _ _=true ↔test _ _=true
  rw [show (fun i:↥X=>decide ((p n).1≤x n i.val))=(fun i:↥X=>decide (a < i.val)) from funext (fun i=>Bool.decide_congr (u i))]
  rw [show (fun i:↥Y=>decide ((p n).2≤y n i.val))=(fun i:↥Y=>decide (b < i.val)) from funext (fun i=>Bool.decide_congr (v i))]

#print axioms regular_row_origin
#print axioms cofinal_off_level_bits
#print axioms cofinal_grid_site
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
