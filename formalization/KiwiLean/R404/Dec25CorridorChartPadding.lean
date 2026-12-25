import KiwiLean.R404.Dec25CorridorMiddlePadding
import KiwiLean.R404.Dec23GPSQuadPredecessors

/-! No boundary regularity of an arbitrary chart is necessary. A single
middle padding simultaneously places every marked point in the interior
of, or at positive topological distance from, every padded rectangle.
One can also avoid an arbitrary countable family of probabilistic jumps. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter GPSQuad
open scoped Topology

private theorem linear_margin {X:Type*} [TopologicalSpace X](Q:Quad X){w k:ℝ}
    (wp:0<w)(w1:w<1)(k1:1≤k):
    margin Q (w/k)=((Q.right-Q.left)/(4*k))*w:=by
  have kp:0<k:=zero_lt_one.trans_le k1
  have a:0≤w/k:=div_nonneg wp.le kp.le
  have b:w/k≤1:=(div_le_one kp).2 (w1.le.trans k1)
  simp only [margin,max_eq_right a,min_eq_right b]
  ring

theorem chart_family_collar {X ι κ:Type*} [TopologicalSpace X]
    [Countable ι] [Countable κ](Q:ι→Quad X)(scale:ι→ℝ)(one:∀i,1≤scale i)
    (y:κ→X){t u:ℝ}(tp:0≤t)(tu:t<u)(u1:u≤1)(S:Set ℝ)(sc:S.Countable):
    ∃q∈Ioo t u,q∉S ∧ ∀i j,∀ᶠ z in 𝓝 (y j),
      z∈rectangle (padded (Q i) (q/scale i)) ↔ y j∈rectangle (padded (Q i) (q/scale i)):=by
  let c:ι→ℝ:=fun i=>((Q i).right-(Q i).left)/(4*scale i)
  have hc:∀i,0<c i:=fun i=>div_pos (sub_pos.mpr (Q i).left_lt_right)
    (mul_pos (by norm_num) (zero_lt_one.trans_le (one i)))
  let V:(ι×κ)×(Bool⊕Unit)→ℝ:=fun ⟨⟨i,j⟩,s⟩=>match s with
    | .inl _=>((Q i).chart (y j)).1
    | .inr _=>|((Q i).chart (y j)).2|
  let A:(ι×κ)×(Bool⊕Unit)→ℝ:=fun ⟨⟨i,_⟩,s⟩=>match s with
    | .inl false=>(Q i).left
    | .inl true=>(Q i).right
    | .inr _=>(Q i).halfWidth
  let B:(ι×κ)×(Bool⊕Unit)→ℝ:=fun ⟨⟨i,_⟩,s⟩=>match s with
    | .inl false=>c i
    | .inl true=>-c i
    | .inr _=>c i
  have nz:∀n,B n≠0:=by
    rintro ⟨⟨i,j⟩,s⟩
    rcases s with b|b
    · cases b with
      | false=>exact (hc i).ne'
      | true=>exact neg_ne_zero.mpr (hc i).ne'
    · exact (hc i).ne'
  obtain ⟨q,hq,out,H⟩:=regular_padding V A B nz tu S sc
  refine ⟨q,hq,out,?_⟩
  intro i j
  have M:margin (Q i) (q/scale i)=c i*q:=
    linear_margin (Q i) (tp.trans_lt hq.1) (hq.2.trans_le u1) (one i)
  have lo:((Q i).chart (y j)).1≠(Q i).left+c i*q:=H ((i,j),.inl false)
  have hi:((Q i).chart (y j)).1≠(Q i).right-c i*q:=by
    simpa only [V,A,B,neg_mul,sub_eq_add_neg] using H ((i,j),.inl true)
  have wd:|((Q i).chart (y j)).2|≠(Q i).halfWidth+c i*q:=H ((i,j),.inr ())
  have CC:=(Q i).chart.continuous
  simpa only [rectangle,Set.mem_ofPred_eq,padded,M] using
    fixed_chart_collar (fun z=>((Q i).chart z).1) (fun z=>((Q i).chart z).2)
      CC.fst CC.snd (y j) _ _ _ lo hi wd

#print axioms chart_family_collar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end
