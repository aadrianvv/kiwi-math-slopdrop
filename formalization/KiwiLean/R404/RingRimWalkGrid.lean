import KiwiLean.R404.RingRimSentinels
import KiwiLean.R398.PeelBand
/-! # A long rim walk actually visits one of finitely many boundary sentinels -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Complex KiwiLean.R404.Triangular KiwiLean.R398.Arm.Transform.Stop.Peel
theorem walk_crosses_level {A:Set Site} {x y:Site} (p:Walk A x y) (f:Site→ℝ) {a e:ℝ}
    (ep:0≤e) (step:MeshBound A f e) (l:f x≤a) (r:a≤f y) :
    ∃z,Walk A x z ∧ |f z-a|≤e := by
  obtain ⟨ox,q⟩:=p
  induction q with
  | refl =>
    refine ⟨x,Walk.refl ox,?_⟩
    rw [le_antisymm l r,sub_self,abs_zero];exact ep
  | @tail u v prev edge ih =>
    have old:Walk A x u:=⟨ox,prev⟩
    by_cases v0:a≤f u
    · exact ih v0
    have d:=(abs_le.mp (step u old.target_mem v edge.2 edge.1)).2
    exact ⟨v,old.tail edge.1 edge.2,by rw [abs_of_nonneg (sub_nonneg.mpr r)];linarith⟩
theorem collar_witness {V:Set Site} (Z:Site→ℂ) {b h d:ℝ} {w:Config} (dp:0≤d)
    (T:Finset ℝ) (U:Finset ℂ)
    (split:∀x y:ℂ,‖x‖≤1 → ‖y‖≤1 → b≤dist x y → ∃i:Bool,∃t∈T,
      (axis i x≤t ∧ t≤axis i y) ∨ (axis i y≤t ∧ t≤axis i x))
    (near:∀i:Bool,∀t∈T,∀z:ℂ,‖z‖≤1 → 1-d≤‖z‖ → |axis i z-t|≤d → ∃u∈U,dist z u<h)
    (cap:∀x∈V,‖Z x‖≤1) (step:∀x∈V,∀y∈V,adjacent x y → dist (Z x) (Z y)≤d)
    {x y:Site} (p:Walk ((openSites w∩V)∩{v|1-d≤‖Z v‖}) x y) (large:b≤dist (Z x) (Z y)) :
    ∃u∈U,w∈arm V (fun v=>dist (Z v) u) h (b/2) := by
  let A:=(openSites w∩V)∩{v|1-d≤‖Z v‖}
  have pay {x y:Site} (path:Walk A x y) (out:b≤dist (Z x) (Z y)) (i:Bool) (t:ℝ) (ht:t∈T)
      (lo:axis i (Z x)≤t) (hi:t≤axis i (Z y)) :
      ∃u∈U,w∈arm V (fun v=>dist (Z v) u) h (b/2) := by
    obtain ⟨v,pv,hit⟩:=walk_crosses_level path (fun v=>axis i (Z v)) dp
      (fun a ha c hc ac=>(axis_lip i (Z c) (Z a)).trans (by rw [dist_comm];exact step a ha.1.2 c hc.1.2 ac)) lo hi
    have vm:=pv.target_mem
    obtain ⟨u,um,close⟩:=near i t ht (Z v) (cap _ vm.1.2) vm.2 hit
    refine ⟨u,um,?_⟩
    by_cases left:b/2≤dist (Z x) u
    · exact ⟨v,x,close.le,left,pv.symm.mono inter_subset_left⟩
    have tri:=dist_triangle (Z x) u (Z y)
    rw [dist_comm u (Z y)] at tri
    exact ⟨v,y,close.le,by linarith only [tri,out,not_le.mp left],(pv.symm.trans path).mono inter_subset_left⟩
  obtain ⟨i,t,ht,f|s⟩:=split (Z x) (Z y) (cap _ p.1.1.2) (cap _ (Walk.target_mem p).1.2) large
  · exact pay p large i t ht f.1 f.2
  exact pay p.symm (by rwa [dist_comm]) i t ht s.1 s.2
#print axioms walk_crosses_level
#print axioms collar_witness
end KiwiLean.R404.RingTransfer
