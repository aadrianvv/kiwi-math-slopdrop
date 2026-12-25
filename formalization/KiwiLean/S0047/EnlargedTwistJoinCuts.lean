import TauCeti.GroupTheory.Perm.SumCongr
import KiwiLean.S0047.EnlargedTwistJoinMultiAverage
import KiwiLean.S0047.EnlargedTwistJoinThreeAtoms
import KiwiLean.S0047.EnlargedPacketFoot
/-! The two ordered cuts of three actual position blocks have exactly
the three independent symmetric groups as their common stabilizer. -/
namespace KiwiLean.S0047.IntervalPacket
noncomputable section
open OAI.Saxl KiwiLean.S0047.Allocation Equiv Equiv.Perm Finset
abbrev twistSplitEquiv (k r:ℕ):Fin (k+r) ≃ Fin k ⊕ Fin r:= finSumFinEquiv.symm
theorem twist_fiber_factors {k r:ℕ}(g:Perm (Fin (k+r))) (hg:g∈fiberGroup (side (twistSplitEquiv k r))) :
    ∃p:Perm (Fin k) × Perm (Fin r),finSumPerm p.1 p.2=g:=by
  let e:=twistSplitEquiv k r
  let s:sectorGroup (fun i=>(e i).isLeft=true):=⟨g,by
    intro i
    have H:(e (g i)).isLeft=(e i).isLeft:=hg i
    change (e (g i)).isLeft=true ↔ (e i).isLeft=true
    rw [H]⟩
  exact ⟨(leftRestriction e s,rightRestriction e s),sumPerm_restrictions e s⟩
def threeCuts (t m b:ℕ):Bool→Finset (Fin ((t+m)+b)) :=
  fun i=>if i then foot (twistSplitEquiv (t+m) b) else univ.map (topLabels t m b)

theorem mem_three_top {t m b:ℕ}(i:Fin ((t+m)+b)):
    i∈threeCuts t m b false ↔ i.val<t:=by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp (show i∈univ.map (topLabels t m b) from h)
    exact j.isLt
  · intro h
    change i∈univ.map (topLabels t m b)
    apply Finset.mem_map.mpr
    exact ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩

theorem mem_split_foot {l r:ℕ}(i:Fin (l+r)):i∈foot (twistSplitEquiv l r) ↔ i.val<l:=by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp h
    exact j.isLt
  · intro h
    apply Finset.mem_map.mpr
    exact ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩

theorem three_top_foot_cast {t m b:ℕ}(i:Fin (t+m)):
    Fin.castAdd b i∈threeCuts t m b false↔i∈foot (twistSplitEquiv t m):=by
  rw [mem_three_top,mem_split_foot]
  rfl

theorem three_cut_factors {t m b:ℕ}(g:Perm (Fin ((t+m)+b)))
    (hg:g∈orderedCuts (threeCuts t m b)):
    ∃ (gt:Perm (Fin t))(gm:Perm (Fin m))(gb:Perm (Fin b)),
      finSumPerm (finSumPerm gt gm) gb=g:=by
  have C (i:Bool):g∈sectorGroup (·∈threeCuts t m b i):=
    Subgroup.mem_iInf.mp hg i
  have H:g∈fiberGroup (side (twistSplitEquiv (t+m) b)):=by
    intro i
    have H:=C true i
    change (g i∈foot (twistSplitEquiv (t+m) b) ↔ i∈foot (twistSplitEquiv (t+m) b)) at H
    rw [foot_iff,foot_iff] at H
    exact Bool.eq_iff_iff.mpr H
  obtain ⟨⟨gl,gb⟩,E⟩:=twist_fiber_factors g H
  have H2:gl∈fiberGroup (side (twistSplitEquiv t m)):=by
    intro i
    apply Bool.eq_iff_iff.mpr
    change ((twistSplitEquiv t m) (gl i)).isLeft=true ↔ ((twistSplitEquiv t m) i).isLeft=true
    rw [←foot_iff,←foot_iff,←three_top_foot_cast (b:=b) (gl i),←three_top_foot_cast (b:=b) i]
    have K:=C false (Fin.castAdd b i)
    rw [←E,finSumPerm_apply_castAdd] at K
    exact K
  obtain ⟨⟨gt,gm⟩,G⟩:=twist_fiber_factors gl H2
  exact ⟨gt,gm,gb,by rw [G,E]⟩

#print axioms three_cut_factors
end
end KiwiLean.S0047.IntervalPacket
