import KiwiLean.R404.Dec24NolinFourOrigin
import KiwiLean.R404.Dec23EuclideanMaxRadius
/-! Lower bound for Nolin's literal, alternating four-word on an axial rhombus.
Stop four disjoint colored disk arms on their first step onto the rim. Even
the outer markers obtained this way are distinct (they need not be colored
in Nolin's less restrictive event). Only large disk radii enter the constant. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock Function
open scoped Topology
private theorem first_rim {n:ℕ}{x y:Site}{V:Set Site}
    (small:siteRadius x<n)(w:Walk V x y)(far:n≤siteRadius y):
    ∃ a b:Site,b∈V ∧ siteRadius b=n ∧ adjacent a b ∧ Walk (V∩{z|siteRadius z<n}) x a := by
  let I:=V∩{z|siteRadius z<n}
  have step (z:Site)(P:Walk V x z):
      (∃ a b:Site,b∈V ∧ siteRadius b=n ∧ adjacent a b ∧ Walk I x a) ∨ (siteRadius z<n ∧ Walk I x z) := by
    obtain ⟨vx,path⟩:=P
    induction path with
    | refl => exact Or.inr ⟨small,Walk.refl ⟨vx,small⟩⟩
    | @tail a b _ e ih =>
      rcases ih with ok|⟨low,prev⟩
      · exact Or.inl ok
      by_cases good:siteRadius b<n
      · exact Or.inr ⟨good,prev.tail e.1 ⟨e.2,good⟩⟩
      · have delta:=adjacent_siteRadius_le e.1
        exact Or.inl ⟨a,b,e.2,by omega,e.1,prev⟩
  exact (step y w).resolve_right (fun k=> k.1.not_ge far)

theorem disk_to_four_word (free:Bool) {n:ℕ} (big:2≤n):
    alternating (diskExit (2*(n:ℝ))) ⊆ fourOriginWord free n := by
  classical
  rintro ω ⟨A⟩
  have each (i:Fin 4):∃ a b:Site,b∈A.region i ∧ siteRadius b=n ∧ adjacent a b ∧
        Walk (A.region i ∩ {z|siteRadius z<n}) (neighbor (A.direction i)) a:=by
    obtain ⟨y,hy,path⟩:=A.reaches i
    have low:=adjacent_siteRadius_le (neighbor_adjacent (A.direction i))
    rw [siteRadius_zero] at low
    change 2*(n:ℝ)≤euclideanRadius y at hy
    have bound:=hy.trans (euclideanRadius_le_two_siteRadius y)
    exact first_rim (by omega) path (by exact_mod_cast (show (n:ℝ)≤siteRadius y by linarith only [bound]))
  choose a b mem lev edge paths using each
  refine ⟨A.direction,A.first,fun i=>A.region i∩{z|siteRadius z<n},a,b,A.ordered,
    fun i j ne=>(A.disjoint ne).mono inter_subset_left inter_subset_left,?_,?_,?_⟩
  · intro _ i j eq
    by_contra ne
    exact Set.disjoint_left.mp (A.disjoint ne) (mem i) (eq.symm ▸ mem j)
  · intro i z hz
    exact ⟨(A.colored i z hz.1).1,hz.2,(A.colored i z hz.1).2⟩
  · exact fun i=>⟨paths i,edge i,lev i⟩

theorem uniform_four_lower (free:Bool){d:ℝ}(dp:0<d)(sharp:Sharp (fun R=>Clock.weight (diskExit R)) d):
    ∃ b:ℝ,0<b ∧ ∀ n:ℕ,2≤n→ b≤(siteLaw KiwiLean.R398.Arm.critical).real (fourOriginWord free n)*(n:ℝ)^(5/4:ℝ):=by
  obtain ⟨x,tail⟩:=eventually_atTop.mp (sharp.eventually_const_lt (half_lt_self dp))
  let D:ℝ:=max x 2
  have D2:2≤D:=le_max_right _ _
  have Dp:0<D:=by linarith only [D2]
  let b:=d/2 / D^(5/4:ℝ)
  refine ⟨b,div_pos (half_pos dp) (Real.rpow_pos_of_pos Dp _),?_⟩
  intro n big
  have np:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
  have nn:0≤(n:ℝ):=Nat.cast_nonneg _
  have rb:2*(n:ℝ)≤D*n:=mul_le_mul_of_nonneg_right D2 nn
  have src:alternating (diskExit (D*n)) ⊆ fourOriginWord free n:=
    (alternating_mono (fun _ hz=>rb.trans hz)).trans (disk_to_four_word free big)
  have est:= (tail (D*n) ((le_max_left _ _).trans (le_mul_of_one_le_right Dp.le np))).le
  change d/2≤Clock.weight (diskExit (D*n))*(D*n)^(5/4:ℝ) at est
  have bound:Clock.weight (diskExit (D*n))≤(siteLaw KiwiLean.R398.Arm.critical).real (fourOriginWord free n):=measureReal_mono src
  change d/2/D^(5/4:ℝ)≤_
  apply (div_le_iff₀ (Real.rpow_pos_of_pos Dp _)).mpr
  rw [Real.mul_rpow Dp.le nn] at est
  nlinarith only [est,mul_le_mul_of_nonneg_right bound (mul_nonneg (Real.rpow_nonneg Dp.le (5/4:ℝ)) (Real.rpow_nonneg nn (5/4:ℝ)))]
#print axioms disk_to_four_word
#print axioms uniform_four_lower
end KiwiLean.R404.Triangular.OrdinaryArms
