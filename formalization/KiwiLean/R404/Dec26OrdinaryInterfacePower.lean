import KiwiLean.R404.Dec26OrdinaryInterfaceArms
import KiwiLean.R404.RingSpanningComponents
import KiwiLean.R398.CardyBoxPower

/-! A scale-uniform polynomial tail for repeated annular passages of the
actual critical interface ensemble. The overlap of the red-side shadows
is charged in the finite Menger step; BK is used only after genuinely
vertex-disjoint increasing witnesses have been obtained. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set MeasureTheory ArmMenger KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical

def manyTraversals (n:ℕ)(c:Site)(r b:ℕ):Set Config:=
  {w|∃P:Fin n→Excursion w c r b, ∀ i j u v,u≤(P i).len→v≤(P j).len→(P i).edge u=(P j).edge v→i=j}

theorem traversals_give_disjoint_witnesses {r b:ℕ}(hr:r≤b)(c:Site)(k:ℕ):
    manyTraversals (6*k) c r b ⊆ repeatedColorOccurrence
      (roomPortCross (boxAround c (b+1)) (boxAround c r) (boxAround c b)ᶜ) k := by
  rintro w ⟨P,dis⟩
  obtain ⟨A⟩:=bundle_of_routes (red_arms_from_traversals hr P dis)
  refine ⟨A.region,fun i j ne=>A.disjoint ne,?_⟩
  intro i ν agree
  have far:A.target i∉boxAround c b := by
    change ¬latticeDist c (A.target i) ≤ b
    rw [A.ends i];omega
  refine ⟨A.source i,A.starts i,A.target i,far,(A.walk i).mono ?_⟩
  intro z mem
  exact ⟨show ν z=true by rw [agree mem];exact (A.colored i mem).1,(A.colored i mem).2⟩

theorem interface_multicrossing_power :
    ∃ ξ K:ℝ,0<ξ ∧ 0<K ∧ ∀ (c:Site)(r b k:ℕ), (20 ≤ r) → (r ≤ b) →
      (siteLaw critical).real (manyTraversals (6*k) c r b) ≤
        (K*((r:ℝ)/(b:ℝ))^ξ)^k := by
  obtain ⟨ξ,K,xp,kp,H⟩:=critical_boxArm_power
  refine ⟨ξ,K,xp,kp,?_⟩
  intro c r b k hr rb
  let V:=boxAround c (b+1)
  let C:=roomPortCross V (boxAround c r) (boxAround c b)ᶜ
  have sub:C⊆BoxArm c r b ∪ BoxArmBlack c r b:=by
    rintro w ⟨x,hx,y,hy,path⟩
    exact Or.inl ⟨x,hx,y,hy,path.mono inter_subset_left⟩
  exact (measureReal_mono (traversals_give_disjoint_witnesses rb c k)).trans
    ((siteLaw_BK_repeated critical (finite_boxAround c (b+1)) (roomPortCross_reads ..)
      (roomPortCross_increasing ..) k).trans (pow_le_pow_left₀ measureReal_nonneg
        ((measureReal_mono sub).trans (H c r b hr rb)) k))

#print axioms interface_multicrossing_power
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end

