import KiwiLean.R404.RimFanPayment
import KiwiLean.R404.ExteriorSharp

/-! The two losses in the fan construction are both charged against
the same middle shell, disjoint from the two cut bands. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Switch Nolin.Gates Clock
open scoped Classical

variable {s T : ℕ}

private def chooseRay (b : Bool) : Ix → Fin 4 :=
  Sum.elim ![rank b false false,rank b false true] ![rank b true false,rank b true true]

theorem proper_phase (T : ℕ) : proper T ⊆ phaseEvent 2 0 1 T := by
  rintro ω ⟨A,inside⟩
  let f := chooseRay A.first
  have inj : Injective f := by
    have H (b : Bool) : ∀ i j : Ix, chooseRay b i = chooseRay b j → i = j := by cases b <;> decide
    exact fun _ _ => H A.first _ _
  have color (i : Ix) : parityColor A.first (f i) = dye i := by
    have H (b : Bool) : ∀ j : Ix, parityColor b (chooseRay b j) = dye j := by cases b <;> decide
    exact H A.first i
  choose x edge path using A.reaches
  refine ⟨⟨fun i => A.region (f i),fun i => neighbor (A.direction (f i)),fun i => x (f i),
    fun _ _ ne => A.disjoint (inj.ne ne),?_,?_,fun i => edge _,fun i => path _⟩⟩
  · intro i z hz
    obtain ⟨nz,col⟩ := A.colored (f i) z hz
    rw [color] at col
    refine ⟨⟨?_,?_⟩,(inside _ hz).1⟩
    · cases i <;> exact col
    intro hit
    have lo : latticeDist 0 z ≤ 1-1 := hit
    simp only [latticeDist,sub_zero,siteRadius] at lo
    exact nz (Prod.ext (by change z.1 = 0; omega) (by change z.2 = 0; omega))
  intro i
  exact adjacent_latticeDist_le_one (neighbor_adjacent _)

theorem short_shell (sp : 1 ≤ s) (big : 1024*s ≤ T) :
    phaseEvent 2 0 (8*s) T ⊆ phaseEvent 2 0 (64*s) (T/8) := by
  intro ω h
  obtain ⟨A⟩ := shrink_inner (u:=64*s) (by omega) (by omega) h
  exact ⟨clip_outer_bundle A (by omega) (by omega)⟩

theorem middle_shell (sp : 1 ≤ s) (big : 1024*s ≤ T) :
    possibleExterior (4*s) T ⊆ phaseEvent 2 0 (64*s) (T/8) := by
  rintro ω ⟨ν,eq,p⟩
  apply (shell_reads 2 0 (64*s) (T/8) ω ν ?_).mpr
  · exact short_shell sp big (shrink_inner (by omega) (by omega) (proper_phase T p))
  intro x hx
  exact eq (fun h => hx.2 ((show latticeDist 0 x ≤ 4*s-1 from h).trans (by omega)))

private theorem reduce_aperture {W m l R : ℕ} (size : l ≤ m) :
    exterior (2*W) (centre W) R m ⊆ exterior (2*W) (centre W) R l := by
  rintro ω ⟨F⟩
  refine ⟨{ F with apart := ?_ }⟩
  exact fun s t u x hx low y hy =>
    lt_of_le_of_lt (by omega : 2*l ≤ 2*m) (F.apart s t u x hx (by omega) y hy)

private theorem comparison {d : ℝ} (dp : 0 < d)
    (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) {n : ℕ} (np : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ T : ℕ, 1024*s ≤ T →
      (siteLaw critical).real (exterior (2*(4*(T/4))) (centre (4*(T/4))) (16*s) ((16*s)/n))
      ≤ C*((s:ℝ)/T)^(5/4:ℝ) := by
  obtain ⟨C,cp,law⟩ := critical_exterior_sharp dp sharp n np
  refine ⟨C*2^(5/4:ℝ),by positivity,?_⟩
  filter_upwards [law,eventually_ge_atTop 1] with s compare sp T big
  let W := 4*(T/4)
  have size : 20*s ≤ W := by unfold W; omega
  have tiny : s/(4*n) ≤ (16*s)/n :=
    (Nat.div_le_div_left (by omega : n ≤ 4*n) np).trans (Nat.div_le_div_right (by omega))
  apply ((measureReal_mono (reduce_aperture tiny)).trans (compare W size)).trans
  rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  have wp : 0 < (W:ℝ) := by exact_mod_cast (show 0 < W by omega)
  have tp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  apply mul_le_mul_of_nonneg_left _ cp.le
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  rw [← mul_div_assoc,div_le_div_iff₀ wp tp,mul_comm (2:ℝ) _,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show T ≤ 2*W by unfold W; omega)) (by positivity)

theorem fan_bound {d : ℝ} (dp : 0 < d)
    (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ T : ℕ, 1024*s ≤ T →
      (siteLaw critical).real (possibleExterior (4*s) T) ≤
      C*((s:ℝ)/T)^(5/4:ℝ) + 2*ε*phaseCost critical 2 0 (64*s) (T/8) := by
  obtain ⟨n,np,mesh⟩ := unsafe_price pos
  obtain ⟨A,ap,law⟩ := comparison dp sharp (show 1 ≤ n by omega)
  obtain ⟨F,fp,select⟩ := fan_selection n np
  obtain ⟨N,fromN⟩ := eventually_atTop.mp (mesh.and select)
  refine ⟨F*A,mul_pos fp ap,?_⟩
  filter_upwards [law,eventually_ge_atTop (N+1)] with s compare sp T big
  obtain ⟨r,M,inner⟩ := (fromN (16*s) (by omega)).1
  obtain ⟨⟨a,L,outer⟩,pay⟩ := fromN (T/4) (by omega)
  let U := unsafeCut (16*s) ((16*s)/n) r n
  let V := unsafeCut (T/4) ((T/4)/n) a n
  let E := possibleExterior (4*s) T
  let G := phaseEvent 2 0 (64*s) (T/8)
  have sub : E ⊆ (E \ (U ∪ V)) ∪ ((U ∩ G) ∪ (V ∩ G)) := by
    intro ω hit
    have safe := middle_shell (by omega) big hit
    by_cases h : ω ∈ U ∪ V
    · exact .inr (h.elim (fun h => .inl ⟨h,safe⟩) (fun h => .inr ⟨h,safe⟩))
    exact .inl ⟨hit,h⟩
  have pass := pay (s:=4*s) (T:=T) M L (by omega) (by omega) (by omega) (by omega)
  have hit := pass.trans (mul_le_mul_of_nonneg_left (compare T big) fp.le)
  have first := relative_unsafe (s:=64*s) (t:=T/8) M inner (band_outer (by omega))
  have second := relative_unsafe (s:=64*s) (t:=T/8) L outer (band_inner (by omega))
  rw [mul_assoc F,two_mul,add_mul]
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
    (add_le_add hit ((measureReal_union_le ..).trans (add_le_add first second)))

#print axioms fan_bound
end KiwiLean.R404.Triangular.Shore
