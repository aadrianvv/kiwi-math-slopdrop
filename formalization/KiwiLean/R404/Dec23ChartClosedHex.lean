import KiwiLean.R404.Dec23ClosedSquareHex
import KiwiLean.R404.Dec23GPSQuadPredecessors
/-! An actual crossing dichotomy holds for every global Jordan chart, not
just affine rectangles: the two closed colors may meet on their boundaries,
so the statement is an OR, not a sharp complement identity. -/
noncomputable section
namespace KiwiLean.R404.SquareDuality
open Set TopologicalSpace GPSQuad
open scoped unitInterval

def swapCenter (c:ℝ):(ℝ×ℝ)≃ₜ(ℝ×ℝ) where
  toFun p:=(p.2,p.1-c)
  invFun p:=(p.2+c,p.1)
  left_inv p:=by apply Prod.ext <;> simp
  right_inv p:=by apply Prod.ext <;> simp
  continuous_toFun:=continuous_snd.prodMk (continuous_fst.sub continuous_const)
  continuous_invFun:=(continuous_snd.add continuous_const).prodMk continuous_fst

@[simp] theorem swapCenter_apply (c:ℝ)(p:ℝ×ℝ):swapCenter c p=(p.2,p.1-c):=rfl

def perpendicular {X:Type*} [TopologicalSpace X](q:Quad X):Quad X where
  chart:=q.chart.trans (swapCenter ((q.left+q.right)/2))
  left:=-q.halfWidth
  right:=q.halfWidth
  halfWidth:=(q.right-q.left)/2
  left_lt_right:=by linarith only [q.width_pos]
  width_pos:=by linarith only [q.left_lt_right]

def chartPoint {X:Type*} [TopologicalSpace X](q:Quad X)(u:board):X:=pt q u.1.val (2*u.2.val-1)
theorem chartPoint_continuous {X:Type*} [TopologicalSpace X](q:Quad X):Continuous (chartPoint q):=
  continuous_pt.comp (continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))

private theorem horiz_range (l r s:ℝ)(lr:l≤r)(s0:0≤s)(s1:s≤1):
    l≤(1-s)*l+s*r ∧ (1-s)*l+s*r≤r:=by
  constructor
  · nlinarith only [mul_nonneg s0 (sub_nonneg.mpr lr)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr s1) (sub_nonneg.mpr lr)]
private theorem vert_range (w t:ℝ)(wp:0≤w)(t0:0≤t)(t1:t≤1):|(2*t-1)*w|≤w:=by
  rw [abs_le]
  constructor
  · nlinarith only [mul_nonneg t0 wp]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr t1) wp]

theorem chart_bound {X:Type*} [TopologicalSpace X](q:Quad X)(u:board):
    chartPoint q u∈rectangle q ∧ chartPoint q u∈rectangle (perpendicular q):=by
  have H:=horiz_range _ _ _ q.left_lt_right.le u.1.prop.1 u.1.prop.2
  have V:=vert_range _ _ q.width_pos.le u.2.prop.1 u.2.prop.2
  simp only [rectangle,Set.mem_ofPred_eq,chartPoint,pt,perpendicular,Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply,swapCenter_apply]
  refine ⟨⟨H.1,H.2,V⟩,(abs_le.mp V).1,(abs_le.mp V).2,(abs_le.mpr ⟨?_,?_⟩)⟩ <;> linarith only [H.1,H.2]

theorem chart_edges {X:Type*} [TopologicalSpace X](q:Quad X)(b:Bool)(u:board):
    (u∈edge false (if b then 1 else 0)→chartPoint q u∈side q b) ∧
    (u∈edge true (if b then 1 else 0)→chartPoint q u∈side (perpendicular q) b):=by
  obtain ⟨h,v⟩:=chart_bound q u
  constructor
  · intro hu
    refine ⟨?_,h.2.2⟩
    change u.1=(if b then 1 else 0) at hu
    cases b <;> simp [chartPoint,pt,hu]
  · intro hu
    refine ⟨?_,v.2.2⟩
    change u.2=(if b then 1 else 0) at hu
    cases b <;> norm_num [chartPoint,pt,perpendicular,hu]

private theorem mapped_cross {X:Type*} [TopologicalSpace X](q:Quad X){A:Set X}{axis:Bool}
    (φ:board→X)(c:Continuous φ)(bound:∀u,φ u∈rectangle q)
    (ends:∀b:Bool,∀u∈edge axis (if b then 1 else 0),φ u∈side q b)
    (yes:touches (φ ⁻¹' A) (edge axis 0) (edge axis 1)):crossed A q:=by
  obtain ⟨K,hk,con,inc,⟨x,hx,xl⟩,y,hy,yr⟩:=yes
  exact ⟨φ '' K,hk.image c,con.image _ c.continuousOn,fun _ ⟨i,hi,e⟩=>e ▸ ⟨bound _,inc hi⟩,
    ⟨φ x,mem_image_of_mem _ hx,ends false _ xl⟩,φ y,mem_image_of_mem _ hy,ends true _ yr⟩

theorem chart_closed_hex {X:Type*} [TopologicalSpace X](q:Quad X){A B:Set X}
    (ca:IsClosed A)(cb:IsClosed B)(cover:∀x∈rectangle q,x∈A ∨ x∈B):
    crossed A q ∨ crossed B (perpendicular q):=by
  have c:=chartPoint_continuous q
  rcases closed_square_hex (ca.preimage c) (cb.preimage c) (fun u=>cover _ (chart_bound q u).1) with a|b
  · exact Or.inl (mapped_cross q _ c (fun u=>(chart_bound q u).1) (fun j u=>(chart_edges q j u).1) a)
  · exact Or.inr (mapped_cross _ _ c (fun u=>(chart_bound q u).2) (fun j u=>(chart_edges q j u).2) b)
#print axioms chart_closed_hex
end KiwiLean.R404.SquareDuality