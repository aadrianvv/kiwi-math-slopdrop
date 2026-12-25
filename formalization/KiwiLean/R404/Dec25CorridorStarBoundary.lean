import KiwiLean.R404.Dec25CorridorCommonStarRooms

/-! Any frontier point of a star-polygon leaf is approachable by points
of its true OPEN exterior, not merely by points outside the open polygon.
This excludes hidden slits and punctures when approximating with hexes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set Filter
open scoped Topology

def rectUnion {I:Type*}(a b:I→ℝ×ℝ) : Set (ℝ×ℝ) :=
  ⋃i,(Ioo (a i).1 (b i).1 ×ˢ Ioo (a i).2 (b i).2)
def stretch (c x:ℝ×ℝ)(s:ℝ):ℝ×ℝ :=
  (c.1+s*(x.1-c.1),c.2+s*(x.2-c.2))

private theorem contract_interval {a b c x s:ℝ}(ac:a<c)(cb:c<b)(expand:1<s)
    (low:a≤c+s*(x-c))(high:c+s*(x-c)≤b) : a<x ∧ x<b := by
  constructor
  · by_contra! h
    have e:=mul_neg_of_pos_of_neg (sub_pos.mpr expand) (sub_neg.mpr (h.trans_lt ac))
    nlinarith only [low,e,h]
  · by_contra! h
    have e:=mul_pos (sub_pos.mpr expand) (sub_pos.mpr (cb.trans_le h))
    nlinarith only [high,e,h]

theorem stretch_missing_not_closure {I:Type*}[Finite I](a b:I→ℝ×ℝ)(c x:ℝ×ℝ)
    (inKernel:∀i,aboutKernel c (a i) (b i))(miss:x∉rectUnion a b){s:ℝ}(expands:1<s):
    stretch c x s ∉ closure (rectUnion a b) := by
  intro hit
  let hull:I→Set (ℝ×ℝ):=fun i=>Icc (a i).1 (b i).1 ×ˢ Icc (a i).2 (b i).2
  have sub:rectUnion a b⊆⋃i,hull i := by
    rintro z hz
    obtain ⟨i,⟨l,r⟩,l',r'⟩:=mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,⟨l.le,r.le⟩,l'.le,r'.le⟩
  have closed:IsClosed (⋃i,hull i):=isClosed_iUnion_of_finite (fun _=>isClosed_Icc.prod isClosed_Icc)
  obtain ⟨i,hx,hy⟩:=mem_iUnion.mp (closure_minimal sub closed hit)
  apply miss (mem_iUnion.mpr ⟨i,?_,?_⟩)
  · exact contract_interval (inKernel i).1 (inKernel i).2.1 expands hx.1 hx.2
  · exact contract_interval (inKernel i).2.2.1 (inKernel i).2.2.2 expands hy.1 hy.2

theorem no_hidden_slits {I:Type*}[Finite I](a b:I→ℝ×ℝ)(c:ℝ×ℝ)
    (inKernel:∀i,aboutKernel c (a i) (b i)):
    frontier (rectUnion a b) ⊆ closure ((closure (rectUnion a b))ᶜ) := by
  intro x hx
  have op:IsOpen (rectUnion a b):=isOpen_iUnion (fun _=>isOpen_Ioo.prod isOpen_Ioo)
  have miss:x∉rectUnion a b:=by
    have non:=hx.2
    simpa only [op.interior_eq] using non
  have along:Tendsto (stretch c x) (𝓝[>] (1:ℝ)) (𝓝 x):=by
    have cn:Continuous (stretch c x):=by unfold stretch;fun_prop
    have t:= (cn.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
    simpa [stretch] using t
  apply mem_closure_of_tendsto along
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact stretch_missing_not_closure a b c x inKernel miss hs

#print axioms stretch_missing_not_closure
#print axioms no_hidden_slits
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

