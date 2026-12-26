import KiwiLean.R404.Dec26OrdinaryInterfaceCylinder

/-! Any collection of excursions of ONE actual simple microscopic contour
during one trip around its clock is covered. In particular the red cluster
on its right may be the same throughout. No distinct-components fiction
or assumed independence of excursions is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set MeasureTheory KiwiLean.R398.Arm
open scoped Classical

structure ClockVisit where
  lo:ℤ
  hi:ℤ
  ordered:lo≤hi
  back:Bool

namespace ClockVisit
def len (u:ClockVisit):ℕ:=(u.hi-u.lo).toNat
def clock (u:ClockVisit)(j:ℕ):ℤ:=if u.back then u.hi-j else u.lo+j
theorem seen (u:ClockVisit){j:ℕ}(jle:j≤u.len):u.clock j ∈ Set.Icc u.lo u.hi := by
  have eqn:(u.len:ℤ)=u.hi-u.lo:=Int.toNat_of_nonneg (sub_nonneg.mpr u.ordered)
  have bound:(j:ℤ)≤u.len:=by exact_mod_cast jle
  by_cases b:u.back <;>simp [clock,b] <;>omega
theorem steps (u:ClockVisit)(j:ℕ):u.clock (j+1)=u.clock j+1 ∨ u.clock j=u.clock (j+1)+1 := by
  by_cases b:u.back <;>simp [clock,b] <;>omega
end ClockVisit

def oneLoopTrips (n:ℕ)(c:Site)(r b:ℕ):Set Config:=
  {w|∃ (p start:ℤ)(a:ℤ→Step)(u:Fin n→ClockVisit),IsCycle p w a ∧
       (∀ i,start≤(u i).lo ∧ (u i).hi<start+p) ∧
       (∀ i j,i≠j→Disjoint (Set.Icc (u i).lo (u i).hi) (Set.Icc (u j).lo (u j).hi)) ∧
       (∀i,rightSite (a ((u i).clock 0))∈boxAround c r) ∧
       (∀i,rightSite (a ((u i).clock (u i).len))∉boxAround c b)}

theorem oneLoopTrips_subset (n:ℕ)(c:Site)(r b:ℕ):oneLoopTrips n c r b⊆manyTraversals n c r b:=by
  rintro w ⟨p,start,a,u,cycle,ranges,dis,near,far⟩
  let P(i:Fin n):Excursion w c r b:={
    len:=(u i).len,edge:=fun j=>a ((u i).clock j),colored:=fun j _=>cycle.colour _
    joins:=by
      intro j _
      rcases (u i).steps j with s|s
      · exact Or.inl (s.symm ▸ cycle.follows _)
      · exact Or.inr (s.symm ▸ cycle.follows _)
    beginAt:=near i,endsFar:=far i}
  refine ⟨P,?_⟩
  intro i j m n hm hn eq
  have eqn:first (a ((u i).clock m))=first (a ((u j).clock n)):=congrArg first eq
  have mi:=(u i).seen hm
  have nj:=(u j).seen hn
  have si:=ranges i;have sj:=ranges j
  have same:(u i).clock m=(u j).clock n:=by
    rcases lt_trichotomy ((u i).clock m) ((u j).clock n) with lt|ok|gt
    · exact (cycle.simple _ _ lt (by have a:=mi.1;have b:=nj.2;omega) eqn).elim
    · exact ok
    · exact (cycle.simple _ _ gt (by have a:=nj.1;have b:=mi.2;omega) eqn.symm).elim
  by_contra dif
  exact Set.disjoint_left.mp (dis i j dif) mi (same.symm ▸ nj)

theorem one_loop_multiple_passage_power :
    ∃ ξ K:ℝ,0<ξ ∧ 0<K ∧ ∀ (c:Site)(r b k:ℕ),(20 ≤ r) → (r ≤ b) →
      (siteLaw critical).real (oneLoopTrips (6*k) c r b) ≤ (K*((r:ℝ)/(b:ℝ))^ξ)^k := by
  obtain ⟨ξ,K,px,pk,price⟩:=interface_multicrossing_power
  exact ⟨ξ,K,px,pk,fun c r b k hr rb=>(measureReal_mono (oneLoopTrips_subset _ _ _ _)).trans (price c r b k hr rb)⟩

#print axioms one_loop_multiple_passage_power
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end

