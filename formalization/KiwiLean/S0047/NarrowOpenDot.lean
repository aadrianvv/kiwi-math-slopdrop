import KiwiLean.S0047.NarrowPhysicalWeights
import KiwiLean.S0047.NarrowContentOrbit
/-! Collapse the full physical-word sum, after projection to the given
staircase content, onto its free top letters. This is a true equality of
finite sums, not a hypothesis that a nonzero contraction exists. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset Slonim
open scoped BigOperators Classical
variable {K:Type*} [Fintype K] [DecidableEq K] {d j:ℕ} (a r:K→ℕ)

theorem low_ne_top (x:Fin d) (y:Fin j):Fin.castAdd j x≠upperCode d y:=by
  intro e;have eq:=congrArg Fin.val e
  change x.val=d+(Fin.rev y).val at eq;have:=x.isLt;omega

omit [DecidableEq K] in
theorem merged_lower_count (f:ColWord a d) (v:ColWord r j) (c:Fin d):
    totalTopCount (fun k=>a k+r k) (mergedWord a r f v) (Fin.castAdd j c)=totalTopCount a f c:=by
  apply sum_congr rfl;intro k _
  rw [Fin.sum_univ_add]
  have no (x:Fin j):upperCode d x≠Fin.castAdd j c:=(low_ne_top c x).symm
  have eq (x:Fin d): Fin.castAdd j x=Fin.castAdd j c ↔ x=c:=by simp [Fin.ext_iff]
  simp [mergedWord,Fin.append_left,Fin.append_right,Function.comp_def,no,eq]

omit [DecidableEq K] in
theorem merged_upper_count (f:ColWord a d) (v:ColWord r j) (c:Fin j):
    totalTopCount (fun k=>a k+r k) (mergedWord a r f v) (upperCode d c)=totalTopCount r v c:=by
  apply sum_congr rfl;intro k _
  rw [Fin.sum_univ_add]
  simp [mergedWord,Fin.append_left,Fin.append_right,Function.comp_def,low_ne_top,(upperCode_injective d j).eq_iff]

def slotDemand (f:ColWord a d) (b:Fin j→ℕ) (c:Fin (d+j)):ℕ:=
  Fin.addCases (totalTopCount a f) (fun u=>b (Fin.rev u)) c

omit [DecidableEq K] in
theorem physical_content_iff (f:ColWord a d) (b:Fin j→ℕ) (v:ColWord r j):
    (∀c,totalTopCount (fun k=>a k+r k) (mergedWord a r f v) c=slotDemand a f b c) ↔
      (∀c,totalTopCount r v c=b c):=by
  constructor
  · intro h c
    have H:=h (upperCode d c)
    rw [merged_upper_count] at H
    simpa [upperCode,slotDemand] using H
  · intro h c
    induction c using Fin.addCases with
    | left c=>simpa only [slotDemand,Fin.addCases_left] using merged_lower_count a r f v c
    | right c=>
      have H:=merged_upper_count a r f v (Fin.rev c)
      simpa [slotDemand,upperCode,h] using H

theorem sum_on_image {X Y R:Type*} [Fintype X] [Fintype Y] [AddCommMonoid R]
    (e:X↪Y) (F:Y→R) (zero:∀y,(∀x,e x≠y)→F y=0):
    (∑y:Y,F y)=∑x:X,F (e x):=by
  have E:(∑y∈univ.map e,F y)=∑y:Y,F y:=by
    apply sum_subset (subset_univ _);intro y _ hy
    exact zero y (fun x ex=>hy (mem_map.mpr ⟨x,mem_univ _,ex⟩))
  rw [←E,sum_map]

theorem content_projection_sum (A:Fin j→ℝ) (f:ColWord a d) (b:Fin j→ℕ)
    (F:ColWord (fun k=>a k+r k) (d+j)→ℝ):
    (∑w:ColWord (fun k=>a k+r k) (d+j),
      if ∀c,totalTopCount (fun k=>a k+r k) w c=slotDemand a f b c then wordWeight a r A f w*F w else 0)
     =∑v:TopFamily r b,(∏k,∏i,(A (v.val k i))^i.val)*F (mergedWord a r f v.val):=by
  let e:TopFamily r b↪ColWord (fun k=>a k+r k) (d+j):=
    ⟨fun v=>mergedWord a r f v.val,fun _ _ h=>Subtype.ext (merged_injective a r f h)⟩
  let G:=fun w=>if ∀c,totalTopCount (fun k=>a k+r k) w c=slotDemand a f b c then wordWeight a r A f w*F w else 0
  have zero(w)(no:∀v:TopFamily r b,e v≠w):G w=0:=by
    unfold G;split_ifs with h
    · by_cases eq:wordWeight a r A f w=0
      · rw [eq,zero_mul]
      · obtain ⟨v,rfl⟩:=merged_of_weight_ne a r A f w eq
        exact (no ⟨v,(physical_content_iff a r f b v).mp h⟩ rfl).elim
    · rfl
  change (∑w,G w)=_
  rw [sum_on_image e G zero];apply sum_congr rfl;intro v _
  change (if ∀c,totalTopCount _ (mergedWord a r f v.val) c=slotDemand a f b c then wordWeight a r A f (mergedWord a r f v.val)*F (mergedWord a r f v.val) else 0)=_
  rw [ite_eq_left ((physical_content_iff a r f b v.val).mpr v.property),mergedWeight]

#print axioms content_projection_sum
end
end KiwiLean.S0047.NarrowGate
