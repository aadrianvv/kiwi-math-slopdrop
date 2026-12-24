import KiwiLean.R404.FivePayment

/-! The two cuts lose a small multiple of the shorter five-arm
event. On the good cuts the exterior continuations lead to an
open pivotal with two disjoint paths toward the same face. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Nolin.Gates Clock
open Shore (Mesh unsafeCut unsafe_price band_outer band_inner)
open Switch (shrink_inner)
open scoped Classical

variable {s T n : ℕ}

private def chooseRay (a : Fin 5) (b : Bool) : Ix → Fin 5 :=
  Sum.elim ![a, a.succAbove (rank b false false), a.succAbove (rank b false true)]
    ![a.succAbove (rank b true false),a.succAbove (rank b true true)]

theorem target_phase (T : ℕ) : target T ⊆ phaseEvent 3 0 1 T := by
  rintro ω ⟨f,⟨a,_,_,⟨col,b,alt⟩,_⟩,⟨A⟩⟩
  let g := chooseRay a b
  have inj : Injective g := by
    have H : ∀ a : Fin 5, ∀ b : Bool, ∀ i j : Ix, chooseRay a b i = chooseRay a b j → i = j := by decide
    exact fun _ _ => H a b _ _
  have color (i : Ix) : f (g i) = dye i := by
    rcases i with i|i
    · fin_cases i
      · exact col
      · exact (alt _).trans (rank_colour b false false)
      exact (alt _).trans (rank_colour b false true)
    fin_cases i
    · exact (alt _).trans (rank_colour b true false)
    exact (alt _).trans (rank_colour b true true)
  choose x edge path using A.path
  refine ⟨⟨fun i => A.region (g i),fun i => spoke (g i),fun i => x (g i),
    fun _ _ ne => A.disjoint (inj.ne ne),?_,?_,fun i => edge _,fun i => path _⟩⟩
  · intro i z hz
    obtain ⟨outer,nz⟩ := A.inside (g i) hz
    have cl := (A.pure _ _ hz).trans (color i)
    refine ⟨⟨?_,?_⟩,outer⟩
    · cases i <;> exact cl
    intro hit
    have lo : latticeDist 0 z ≤ 1-1 := hit
    simp only [latticeDist,sub_zero,siteRadius] at lo
    exact nz (Prod.ext (by change z.1 = 0; omega) (by change z.2 = 0; omega))
  intro i
  exact adjacent_latticeDist_le_one (neighbor_adjacent _)

theorem short_shell (sp : 1 ≤ s) (big : 1024*s ≤ T) :
    phaseEvent 3 0 (8*s) T ⊆ phaseEvent 3 0 (64*s) (T/8) := by
  intro ω h
  obtain ⟨A⟩ := shrink_inner (u:=64*s) (by omega) (by omega) h
  exact ⟨clip_outer_bundle A (by omega) (by omega)⟩

theorem middle_shell (sp : 1 ≤ s) (big : 1024*s ≤ T) :
    possible (4*s) T ⊆ phaseEvent 3 0 (64*s) (T/8) := by
  rintro ω ⟨ν,eq,p⟩
  apply (shell_reads 3 0 (64*s) (T/8) ω ν ?_).mpr
  · exact short_shell sp big (shrink_inner (by omega) (by omega) (target_phase T p))
  intro x hx
  exact eq (fun h => hx.2 ((show latticeDist 0 x ≤ 4*s-1 from h).trans (by omega)))

private theorem scales (np : 32 ≤ n) {R : ℕ} (big : 128*(2000*n) ≤ R) :
    let D := 2000*n
    let h := R/D
    3 ≤ h ∧ 4*(R/n) ≤ R ∧ 1200*h < R/n ∧ 12*R ≤ 4000*D*(h/64) ∧ 2*R ≤ 160*D*h := by
  let D := 2000*n
  let h := R/D
  have dp : 1 ≤ D := by unfold D; omega
  have hp : 128 ≤ h := (Nat.le_div_iff_mul_le dp).mpr big
  have mr : 4*(R/n) ≤ R :=
    (Nat.mul_le_mul_right _ (by omega : 4 ≤ n)).trans (Nat.mul_div_le ..)
  have hi : 2000*h ≤ R/n := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr
    rw [show 2000*h*n = D*h by unfold D; ring]
    exact Nat.mul_div_le R D
  have cover : R ≤ 2*(D*h) := by
    have low : R < (h+1)*D := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self h)
    have more := Nat.le_mul_of_pos_right D (show 0<h by omega)
    rw [add_mul,one_mul,mul_comm h D] at low
    omega
  have step : D*h ≤ 128*(D*(h/64)) := calc
    _ ≤ D*(128*(h/64)) := Nat.mul_le_mul_left D (by omega)
    _ = _ := by ring
  refine ⟨show 3 ≤ h by omega,mr,show 1200*h < R/n by omega,?_,?_⟩
  · change 12*R ≤ 4000*D*(h/64)
    rw [mul_assoc]; omega
  change 2*R ≤ 160*D*h
  rw [mul_assoc]; omega

private theorem good_cuts {d : ℝ} (pos : 0 < d)
    (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) (np : 32 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ T : ℕ, 1024*s ≤ T →
      ∀ {r a : ℕ}, Mesh (16*s) ((16*s)/n) r n → Mesh (T/4) ((T/4)/n) a n →
      (siteLaw critical).real (possible (4*s) T \
        (unsafeCut (16*s) ((16*s)/n) r n ∪ unsafeCut (T/4) ((T/4)/n) a n)) ≤ C*((s:ℝ)/T)^2 := by
  let D := 2000*n
  let N := 4000*D
  have dp : 1 ≤ D := by unfold D; omega
  obtain ⟨A,ap,law⟩ := inward_price D N dp pos sharp
  obtain ⟨B,bp,out⟩ := outward_price D N dp
  obtain ⟨F,fp,count⟩ := twin_count
  obtain ⟨H,fromH⟩ := eventually_atTop.mp law
  refine ⟨B*(A*(F*8^2)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (H*D+128*D)] with s sp T big r a M L
  let Q := T/4
  let m := (16*s)/n
  let l := Q/n
  let h := (16*s)/D
  let t := Q/D
  have sq : 64*s ≤ Q := by dsimp [Q]; omega
  obtain ⟨z,zx,zy,cost⟩ := count Q s (by omega) sq
  have near : NearMiddle Q z := ⟨zx,zy⟩
  have hs : 3 ≤ h ∧ 4*m ≤ 16*s ∧ 1200*h < m ∧ 12*(16*s) ≤ N*(h/64) ∧ 2*(16*s) ≤ 160*D*h :=
    scales np (by change 128*D ≤ _; omega)
  have ts : 3 ≤ t ∧ 4*l ≤ Q ∧ 1200*t < l ∧ 12*Q ≤ N*(t/64) ∧ 2*Q ≤ 160*D*t :=
    scales np (by change 128*D ≤ _; omega)
  obtain ⟨hp,mr,sep,far,size⟩ := hs
  obtain ⟨tp,lq,sep',far',_⟩ := ts
  have pass := out (R:=16*s) (m:=m) (l:=l) (h:=t) near (by omega) (by omega) mr
    (by omega) tp (by omega) sep' far'
  have pay := fromH h ((Nat.le_div_iff_mul_le dp).mpr (by omega)) (n:=16*Q) (R:=4*s)
    (m:=m) (z:=z) (by omega) (near.board (by omega)) (by omega) (by omega) sep (by omega)
    (by omega)
  rw [show 4*(4*s) = 16*s by omega, show 2*(16*s) = 32*s by omega] at pay
  have scaled : ((s:ℝ)/Q)^2 ≤ 8^2 * ((s:ℝ)/T)^2 := by
    have qp : 0 < (Q:ℝ) := Nat.cast_pos.mpr (by omega)
    have tp' : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [←mul_div_assoc,div_le_div_iff₀ qp tp',mul_comm (8:ℝ) _,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show T ≤ 8*Q by dsimp [Q]; omega)) (by positivity)
  have final := cost.trans (mul_le_mul_of_nonneg_left scaled fp.le)
  rw [mul_assoc B,mul_assoc A,mul_assoc F]
  apply le_trans _ (pass.trans (mul_le_mul_of_nonneg_left (pay.trans
    (mul_le_mul_of_nonneg_left final ap.le)) bp.le))
  exact measureReal_mono (fun _ yes => mem_iUnion.mpr
    (fan_cover M L (by omega) (by omega) (by omega) (by omega) dp (by omega)
      (fun h => yes.2 (.inl h)) (fun h => yes.2 (.inr h)) yes.1))

theorem fan_bound {d : ℝ} (dp : 0 < d)
    (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ T : ℕ, 1024*s ≤ T →
      (siteLaw critical).real (possible (4*s) T) ≤
      C*((s:ℝ)/T)^2 + 2*ε*phaseCost critical 3 0 (64*s) (T/8) := by
  obtain ⟨n,np,mesh⟩ := unsafe_price pos
  obtain ⟨A,ap,law⟩ := good_cuts dp sharp np
  obtain ⟨N,fromN⟩ := eventually_atTop.mp mesh
  refine ⟨A,ap,?_⟩
  filter_upwards [law,eventually_ge_atTop (N+1)] with s compare sp T big
  obtain ⟨r,M,inner⟩ := fromN (16*s) (by omega)
  obtain ⟨a,L,outer⟩ := fromN (T/4) (by omega)
  let U := unsafeCut (16*s) ((16*s)/n) r n
  let V := unsafeCut (T/4) ((T/4)/n) a n
  let E := possible (4*s) T
  let G := phaseEvent 3 0 (64*s) (T/8)
  have sub : E ⊆ (E \ (U ∪ V)) ∪ ((U ∩ G) ∪ (V ∩ G)) := by
    intro ω hit
    have safe := middle_shell (by omega) big hit
    by_cases h : ω ∈ U ∪ V
    · exact .inr (h.elim (fun h => .inl ⟨h,safe⟩) (fun h => .inr ⟨h,safe⟩))
    exact .inl ⟨hit,h⟩
  have hit := compare T big M L
  have first := relative_unsafe (s:=64*s) (t:=T/8) M inner (band_outer (by omega))
  have second := relative_unsafe (s:=64*s) (t:=T/8) L outer (band_inner (by omega))
  rw [two_mul,add_mul]
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
    (add_le_add hit ((measureReal_union_le ..).trans (add_le_add first second)))

theorem shell_step {d : ℝ} (dp : 0 < d)
    (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ T : ℕ, 1024*s ≤ T →
      phaseCost critical 3 0 s T ≤ C*((s:ℝ)/T)^2
        + ε*phaseCost critical 3 0 (64*s) (T/8) := by
  obtain ⟨A,ap,first⟩ := switch_price (ε:=ε/2) (by positivity)
  obtain ⟨B,bp,second⟩ := fan_bound dp sharp (ε:=ε/(4*A)) (by positivity)
  refine ⟨A*B,mul_pos ap bp,?_⟩
  filter_upwards [first,second,eventually_ge_atTop 1] with s switch fan sp T big
  apply (switch T (by omega)).trans
  have short : phaseCost critical 3 0 (8*s) T ≤ phaseCost critical 3 0 (64*s) (T/8) :=
    measureReal_mono (short_shell sp big)
  apply (add_le_add (mul_le_mul_of_nonneg_left (fan T big) ap.le)
    (mul_le_mul_of_nonneg_left short (by positivity : 0 ≤ ε/2))).trans_eq
  field_simp
  ring

#print axioms shell_step
end KiwiLean.R404.Triangular.Five
