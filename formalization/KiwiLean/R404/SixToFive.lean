import KiwiLean.R404.HalfDefect
import KiwiLean.R404.SwitchAnnuli

/-! Conditional BK extracts the spare arm from the mixed six-arm
event at its full one-arm cost. A uniform five-arm area bound on
an unbounded sequence of aspect ratios suffices to beat exponent two. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Switch
open KiwiLean.R398 (flipColors)
open scoped Classical Topology

def whiteArms (k : ℕ) (c : Site) (s t : ℕ) : Set Config :=
  {ω | Nonempty (ColorArmBundle (Fin k)
    (fun _ => openSites ω ∩ (boxAround c (s-1))ᶜ) c s t)}

variable {k s t : ℕ} {c : Site}

theorem whiteArms_reads : ReadsColors (boxAround c t) (whiteArms k c s t) := by
  have move {ω ν : Config} (e : EqOn ω ν (boxAround c t)) (yes : ω ∈ whiteArms k c s t) :
      ν ∈ whiteArms k c s t := by
    obtain ⟨A⟩ := yes
    refine ⟨{ A with colored := ?_ }⟩
    intro i z hz
    obtain ⟨⟨col,out⟩,inside⟩ := A.colored i hz
    exact ⟨⟨(e inside).symm.trans col,out⟩,inside⟩
  exact fun _ _ e => ⟨move e,move e.symm⟩

theorem whiteArms_inc : IncreasingColors (whiteArms k c s t) := by
  rintro ω ν ⟨A⟩ up
  refine ⟨{ A with colored := ?_ }⟩
  intro i z hz
  obtain ⟨⟨col,out⟩,inside⟩ := A.colored i hz
  exact ⟨⟨up _ col,out⟩,inside⟩

theorem whiteArms_join :
    whiteArms k c s t ∩ (flipColors ⁻¹' whiteArms 2 c s t) ⊆ phaseEvent k c s t := by
  rintro ω ⟨⟨A⟩,⟨B⟩⟩
  have dark : ColorArmBundle (Fin 2) (fun _ => {z | ω z = false} ∩ (boxAround c (s-1))ᶜ)
      c s t := by
    refine { B with colored := ?_ }
    intro i z hz
    obtain ⟨⟨col,out⟩,inside⟩ := B.colored i hz
    exact ⟨⟨by simpa [openSites,flipColors] using col,out⟩,inside⟩
  exact ⟨annularJoin A dark⟩

theorem drop_arm :
    phaseEvent (k+1) c s t ⊆
      disjointColorOccurrence (whiteArms k c s t) (anywhere c s t) ∩
        (flipColors ⁻¹' whiteArms 2 c s t) := by
  rintro ω ⟨A⟩
  let f (i : Fin k) : Fin (k+1) ⊕ Fin 2 := .inl i.castSucc
  let j : Fin (k+1) ⊕ Fin 2 := .inl (Fin.last k)
  refine ⟨⟨⋃ i, A.region (f i),A.region j,?_,?_,?_⟩,?_⟩
  · apply disjoint_iUnion_left.mpr
    intro i
    exact A.disjoint (fun e => (Fin.castSucc_lt_last i).ne (Sum.inl.inj e))
  · intro ν e
    refine ⟨⟨A.region ∘ f,A.source ∘ f,A.target ∘ f,?_,?_,
      fun i => A.starts _,fun i => A.ends _,fun i => A.walk _⟩⟩
    · exact fun _ _ ne => A.disjoint (fun h => ne (Fin.castSucc_injective _ (Sum.inl.inj h)))
    intro i z hz
    obtain ⟨⟨col,out⟩,inside⟩ := A.colored (f i) hz
    exact ⟨⟨(e (mem_iUnion.mpr ⟨i,hz⟩)).trans col,out⟩,inside⟩
  · intro ν e
    refine ⟨_,A.starts j,_,A.ends j,(A.walk j).mono ?_⟩
    intro z hz
    obtain ⟨⟨col,_⟩,inside⟩ := A.colored j hz
    exact ⟨(e hz).trans col,inside⟩
  refine ⟨⟨A.region ∘ Sum.inr,A.source ∘ Sum.inr,A.target ∘ Sum.inr,
    fun _ _ ne => A.disjoint (fun h => ne (Sum.inr.inj h)),?_,
    fun i => A.starts _,fun i => A.ends _,fun i => A.walk _⟩⟩
  intro i z hz
  obtain ⟨⟨col,out⟩,inside⟩ := A.colored (.inr i) hz
  change ω z = false at col
  exact ⟨⟨by simp [openSites,flipColors,col],out⟩,inside⟩

theorem spare_cost (p : Icc (0:ℝ) 1) (k : ℕ) (c : Site) (s t : ℕ) :
    phaseCost p (k+1) c s t ≤ phaseCost p k c s t * (siteLaw p).real (anywhere c s t) :=
  ((measureReal_mono drop_arm).trans
    (siteLaw_BK_decreasing p (finite_boxAround c t) whiteArms_reads (dark_reads whiteArms_reads)
      anywhere_reads whiteArms_inc (dark_dec whiteArms_inc) anywhere_inc)).trans
    (mul_le_mul_of_nonneg_right (measureReal_mono whiteArms_join) measureReal_nonneg)

def FiveArea : Prop := ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ L : ℕ, N ≤ L ∧ ∀ᶠ s : ℕ in atTop,
  phaseCost critical 3 0 s (L*s) ≤ C/(L:ℝ)^2

theorem six_of_five (five : FiveArea) : ∃ β : ℝ, 0 < β ∧ AnnularTest 4 (2+β) := by
  obtain ⟨C,cp,law⟩ := five
  obtain ⟨K,kp,small⟩ := anywhere_small (ε:=1/(8*C)) (by positivity)
  obtain ⟨L,lp,scale⟩ := law (K+1)
  have pl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have pc : 0 < 2*(L:ℝ) := by positivity
  have cont : ContinuousAt (fun x : ℝ => (2*(L:ℝ))^(-(2+x))) 0 :=
    (Real.continuousAt_const_rpow pc.ne').comp (by fun_prop : ContinuousAt (fun x : ℝ => -(2+x)) 0)
  have gap : C/(L:ℝ)^2 * (1/(8*C)) < (2*(L:ℝ))^(-(2+(0:ℝ))) := by
    rw [add_zero,Real.rpow_neg pc.le,Real.rpow_two]
    field_simp
    norm_num
  have test := (cont.eventually (lt_mem_nhds gap)).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨β,price,pos⟩ := (test.and self_mem_nhdsWithin).exists
  refine ⟨β,pos,L,by omega,?_⟩
  filter_upwards [scale,eventually_ge_atTop 20] with s power sp
  have size := Nat.mul_lt_mul_of_pos_right (show K < L by omega) (show 0 < s by omega)
  exact ((spare_cost critical 3 0 s (L*s)).trans (mul_le_mul power (small _ _ _ sp size)
    measureReal_nonneg (by positivity))).trans (le_of_lt price)

#print axioms six_of_five
end KiwiLean.R404.Triangular.Shore
