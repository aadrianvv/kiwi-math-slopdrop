import KiwiLean.R398.KSHexBoundaryJump
import KiwiLean.R398.KSHexOpposite

/-! # Exact fourth Cardy boundary value
The two permitted partners for the fourth disorder correspond to
opposite colored crossings. The alternating closed-arc crossings
cannot coexist, so the white crossing is exactly the first label
event, with colors sampled from the literal fair site law. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

theorem read_lane_black {V : Set Site} (ω : Config) :
    Lane V (extColors (colorRead (readColors V ω))) 0 ⊆ {x | ω x=false} ∩ V := by
  intro x hx
  refine ⟨?_,hx.1⟩
  have b : extColors (colorRead (readColors V ω)) x=0 := hx.2
  rw [extColors_inside _ hx.1] at b
  change (if ω x then (1:ZMod 2) else 0)=0 at b
  cases h : ω x
  · exact h
  · rw [h] at b
    exact (one_ne_zero (show (1:ZMod 2)=0 from b)).elim

namespace MarkedBoundary

variable {V : Set Site} [Finite V] {D : Pointed V} {z : Triple}
    (M : MarkedBoundary D z) (w : SC.Wide z)

theorem marked_half (i j : Fin 4) (hj : j=i ∨ j=i+3) :
    ∃ e : Edge V, e.val.1=M.mid i ∧ (M.labels w).tag e=j ∧ exposedMid V e.val.1 := by
  let e : Edge V := half (exposed_active (M.exposed i)) false
  let f : Edge V := half (exposed_active (M.exposed i)) true
  have he := M.tag_mid_marked (e := e) (M.exposed i) w rfl
  have hf := M.tag_mid_marked (e := f) (M.exposed i) w rfl
  have ne : rawTag D z e≠rawTag D z f := M.halfTagsJump_actual w i
  have ea (h : rawTag D z e=j) :
      ∃ e : Edge V, e.val.1=M.mid i ∧ (M.labels w).tag e=j ∧ exposedMid V e.val.1 :=
    ⟨e,rfl,h,M.exposed i⟩
  have fa (h : rawTag D z f=j) :
      ∃ e : Edge V, e.val.1=M.mid i ∧ (M.labels w).tag e=j ∧ exposedMid V e.val.1 :=
    ⟨f,rfl,h,M.exposed i⟩
  rcases hj with rfl|rfl <;> rcases he with a|a <;> rcases hf with b|b <;>
    first | exact ea a | exact fa b | exact (ne (a.trans b.symm)).elim

end MarkedBoundary

theorem fourthPair_actual : SC.FourthPair := by
  intro V _ dom D z A pos w mid
  obtain ⟨m,h,p⟩ := pos.arc_mid w mid
    (show SC.OpenArc z 0 (z 2) from Or.inr (Or.inr ⟨rfl,⟨by linarith only [w.last],by linarith only [w.endpt]⟩⟩))
  obtain ⟨n,np,cut⟩ := Anchors.exposed_mid mid
  have same := point_injective (np.trans p.symm)
  subst n
  let M : MarkedBoundary D z :=
    { mid := Fin.lastCases m A.mid
      exposed := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.lastCases_last]
          exact cut.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
        · rw [Fin.lastCases_castSucc]
          exact (A.exposed i).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      read := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.lastCases_last]
          exact p
        · rw [Fin.lastCases_castSucc]
          fin_cases i
          · exact pos 0
          · exact pos 1
          · exact pos 2 }
  have a (i : Fin 3) : M.mid i.castSucc=A.mid i :=
    Fin.lastCases_castSucc (motive := fun _ => Mid) (last := m) (cast := A.mid) i
  have b : M.mid 3=m :=
    Fin.lastCases_last (motive := fun _ => Mid) (last := m) (cast := A.mid)
  let e := M.fourColorWithLabels w dom h a b (M.halfTagsJump_actual w)
  let L := M.labels w
  rw [← p,mul_comm (SC.τ-1)]
  apply F_fourth_of_crossing A h e (SC.midQuad D dom z).event (fourth_forbidden_actual pos w h p)
  intro ω
  let χ := colorRead (readColors V ω)
  let ξ := loopRead e ω
  have ξeq : ξ.val=L.bits χ := M.fourColorWithLabels_bits w dom h a b (M.halfTagsJump_actual w) χ
  have cross (i : Fin 3) (q r : Fin 4) (c : ZMod 2)
      (hq : q=i.castSucc ∨ q=i.castSucc+3) (hr : r=(3:Fin 4) ∨ r=(3:Fin 4)+3)
      (qc : hue q=c) (rc : hue r=c) (qf : whichBank q=false) (rt : whichBank r=true)
      (reach : (A.geometry h).label ξ=i) : SitesAcross (ArcLabels.region χ c) (L.shores c) := by
    obtain ⟨u,um,uq,uc⟩ := M.marked_half w _ _ hq
    obtain ⟨v,vm,vr,vc⟩ := M.marked_half w _ _ hr
    rw [a] at um
    rw [b] at vm
    have link := (A.geometry h).label_reachable ξ
    rw [reach, ξeq] at link
    exact L.selected_bank_crossing link.symm um vm uc vc (uq.symm ▸ qc) (vr.symm ▸ rc)
      (uq.symm ▸ qf) (vr.symm ▸ rt) (fun eq => h.2 ⟨i,eq⟩)
  constructor
  · intro label
    obtain ⟨x,hx,y,hy,path⟩ := cross 0 0 2 1 (Or.inl rfl) (Or.inr rfl)
      rfl rfl rfl rfl label
    exact ⟨x,hx,y,hy,path.mono (read_lane_open ω)⟩
  · intro yes
    by_contra off
    have cut := fourth_forbidden_actual pos w h p ξ
    have label : (A.geometry h).label ξ=2 := by
      generalize (A.geometry h).label ξ=j at off cut ⊢
      fin_cases j
      · exact (off rfl).elim
      · exact (cut rfl).elim
      · rfl
    obtain ⟨x,hx,y,hy,path⟩ := cross 2 1 3 0 (Or.inr rfl) (Or.inl rfl)
      rfl rfl rfl rfl label
    obtain ⟨u,hu,v,hv,W⟩ := yes
    have dis : Disjoint (openSites ω ∩ V) ({x : Site | ω x=false} ∩ V) := by
      refine Set.disjoint_left.mpr ?_
      intro s hs ht
      exact Bool.noConfusion (show true=false from hs.1.symm.trans ht.1)
    exact opposite_closed_arc_crossings_disjoint inter_subset_right inter_subset_right dis
      hu hv hx hy W (path.mono (read_lane_black ω))

#print axioms fourthPair_actual

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

