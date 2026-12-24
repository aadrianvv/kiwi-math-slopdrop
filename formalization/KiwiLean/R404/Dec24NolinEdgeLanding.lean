import KiwiLean.R404.Dec24SortedAxialPaths
/-! Why the midpoint used for cyclic order is literal: in Nolin's axial
coordinates it lies on the rhombus of radius t-1/2. Distinct paths that
are disjoint only on the open annulus still have distinct such points,
even when they share an uncolored endpoint on the outer face. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Function
private theorem int_axial (c v:Site) :
  (latticeDist c v:ℤ)=max |v.1-c.1| |v.2-c.2| := by
  simp [latticeDist,siteRadius,Int.natCast_natAbs]
private theorem step_abs {a b:Site}(h:adjacent a b) : |b.1-a.1|≤1 ∧ |b.2-a.2|≤1 := by
  rcases h with ⟨eq,y⟩|⟨x,eq⟩|⟨sum,eq⟩
  · simp [eq,y]
  · simp [eq,x]
  · have E:b.2-a.2= -(b.1-a.1):=by omega
    simp [E,eq]
private theorem saturated_sum {A B T:ℤ} (a:|A|<T)(b:|B|=T)(edge:|B-A|≤1) : |A+B|=2*T-1 := by
  rw [abs_lt] at a;rw [abs_le] at edge
  by_cases s:0≤B
  · rw [abs_of_nonneg s] at b
    rw [abs_of_nonneg (by omega : 0≤A+B)];omega
  · rw [abs_of_neg (lt_of_not_ge s)] at b
    rw [abs_of_nonpos (by omega : A+B≤0)];omega
private theorem midpoint_aux {A B X Y T:ℤ} (i:max |A| |B|<T)(o:max |X| |Y|=T)
    (edgeX:|X-A|≤1)(edgeY:|Y-B|≤1) : max |A+X| |B+Y|=2*T-1 := by
  have la:|A|<T:=(le_max_left _ _).trans_lt i
  have lb:|B|<T:=(le_max_right _ _).trans_lt i
  have lx:|X|≤T:=(le_max_left _ _).trans_eq o
  have ly:|Y|≤T:=(le_max_right _ _).trans_eq o
  have ux:=abs_add_le A X;have uy:=abs_add_le B Y
  apply le_antisymm (max_le (by omega) (by omega))
  rcases le_total |X| |Y| with h|h
  · have eq:|Y|=T:=by rwa [max_eq_right h] at o
    exact (saturated_sum lb eq edgeY).symm.le.trans (le_max_right _ _)
  · have eq:|X|=T:=by rwa [max_eq_left h] at o
    exact (saturated_sum la eq edgeX).symm.le.trans (le_max_left _ _)

theorem midpoint_on_rim {c:Site}{r t:ℕ}{V:Set Site}(p:AxialPath c r t V):
    latticeDist (c+c) (p.last+p.leave)=2*t-1 := by
  have hi: latticeDist c p.last<t:=p.traverse.target_mem.2.2
  have h1:max |p.last.1-c.1| |p.last.2-c.2|<(t:ℤ):=by rw [←int_axial];exact_mod_cast hi
  have h2:max |p.leave.1-c.1| |p.leave.2-c.2|=(t:ℤ):=by rw [←int_axial,p.exitLevel]
  have step:=step_abs p.exitStep
  have mid:=midpoint_aux h1 h2 (by simpa only [sub_sub_sub_cancel_right] using step.1)
    (by simpa only [sub_sub_sub_cancel_right] using step.2)
  have eq:(latticeDist (c+c) (p.last+p.leave):ℤ)=2*(t:ℤ)-1:=by
    rw [int_axial];convert mid using 2 <;> dsimp <;> ring
  omega

private theorem same_midpoint {a b x y:Site}(p:adjacent a b)(q:adjacent x y)(eq:a+b=x+y) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  have h:=congrArg Prod.fst eq;have k:=congrArg Prod.snd eq
  change a.1+b.1=x.1+y.1 at h;change a.2+b.2=x.2+y.2 at k
  simp only [Prod.ext_iff]
  rcases p with ⟨p1,p2⟩|⟨p2,p1⟩|⟨p2,p1⟩ <;>
    rcases q with ⟨q1,q2⟩|⟨q2,q1⟩|⟨q2,q1⟩ <;>
    rw [abs_eq (by norm_num : (0:ℤ)≤1)] at p1 q1 <;> omega

theorem distinct_midpoints {c:Site}{r t:ℕ}{V W:Set Site}(p:AxialPath c r t V)(q:AxialPath c r t W)
    (dis:Disjoint (V∩axialInterior c r t) (W∩axialInterior c r t)):
    p.last+p.leave≠q.last+q.leave := by
  intro eq
  rcases same_midpoint p.exitStep q.exitStep eq with ⟨last,_⟩|⟨swap,_⟩
  · exact (Set.disjoint_left.mp dis) p.traverse.target_mem (last.symm ▸ q.traverse.target_mem)
  · have lt:latticeDist c p.last<t:=p.traverse.target_mem.2.2
    rw [swap,q.exitLevel] at lt
    exact lt_irrefl _ lt
#print axioms midpoint_on_rim
#print axioms distinct_midpoints
end KiwiLean.R404.Triangular.OrdinaryArms
