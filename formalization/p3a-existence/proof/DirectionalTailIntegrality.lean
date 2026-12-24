import GroupedOrthantLowerBound
import PrimitiveDirectionDivisor

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

noncomputable def orthantZeroMask {σ : Type*} (u x : σ→ℕ) : σ→ℕ :=
  fun i => if u i=0 then x i else 0

theorem rayAllowed_zeroMask {σ : Type*} (a v x : σ→ℕ) :
    rayAllowed a v (orthantZeroMask v x) ↔ rayAllowed a v x := by
  simp only [rayAllowed,orthantZeroMask]
  exact ⟨fun h i hi => by simpa only [hi,ite_true] using h i hi,
    fun h i hi => by simpa only [hi,ite_true] using h i hi⟩

theorem rayFirstGrade_zeroMask {σ : Type*} [Fintype σ] (a v x : σ→ℕ)
    (h : rayAllowed a v x) :
    rayFirstGrade a v (orthantZeroMask v x)=latticeGrade a := by
  have hh := (rayAllowed_zeroMask a v x).mpr h
  rw [rayFirstGrade,dite_eq_left hh]
  have H : orthantRayStart a v (orthantZeroMask v x) hh=0 := by
    apply Nat.eq_zero_of_le_zero
    apply (orthantRayStart_iff _ _ _ _ 0).mp
    intro i
    by_cases hz : v i=0
    · simpa [orthantZeroMask,hz] using h i hz
    · simp [orthantZeroMask,hz]
  rw [H,zero_nsmul,add_zero]

theorem directional_tail_integer_drop {σ ι : Type*} [Fintype σ]
    (I : Finset ι) (a : ι→σ→ℕ) (v x : σ→ℕ) (c : ι→ℤ)
    (hp : 0<latticeGrade v) :
    ∃ Z : ℤ, orthantRayPacketMass I a v x c =
      orthantRayPacketMass I a v (orthantZeroMask v x) c - Z := by
  classical
  let J := I.filter (fun i => rayAllowed (a i) v x)
  let K (i : ι) := if h : rayAllowed (a i) v x then orthantRayStart (a i) v x h else 0
  let p := latticeGrade v
  refine ⟨∑ i∈J,c i*(K i:ℤ),?_⟩
  have hJ : I.filter (fun i => rayAllowed (a i) v (orthantZeroMask v x))=J := by
    ext i
    simp only [J,Finset.mem_filter,rayAllowed_zeroMask]
  have hGrade (i : ι) (hi : i∈J) :
      rayFirstGrade (a i) v x=latticeGrade (a i)+K i*p := by
    have H := (Finset.mem_filter.mp hi).2
    rw [rayFirstGrade,dite_eq_left H]
    dsimp only [K,p]
    rw [dite_eq_left H,latticeGrade_add,latticeGrade_nsmul]
  have hg (i : ι) (hi : i∈J) :
      rayFirstGrade (a i) v (orthantZeroMask v x)=latticeGrade (a i) :=
    rayFirstGrade_zeroMask _ _ _ (Finset.mem_filter.mp hi).2
  unfold orthantRayPacketMass
  rw [hJ]
  have HS : (∑ i∈J,c i*(rayFirstGrade (a i) v x:ℤ)) =
      (∑ i∈J,c i*(rayFirstGrade (a i) v (orthantZeroMask v x):ℤ))+
        (∑ i∈J,c i*(K i:ℤ))*(p:ℤ) := by
    rw [Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hGrade i hi,hg i hi]
    push_cast
    ring
  change -((∑ i∈J,c i*(rayFirstGrade (a i) v x:ℤ):ℤ):ℚ)/(p:ℚ) = _
  rw [HS]
  push_cast
  have hpn : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  field_simp [hpn]
  ring

#print axioms directional_tail_integer_drop
end KiwiLean.P3a
