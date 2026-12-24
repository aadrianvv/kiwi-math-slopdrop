import KiwiLean.R404.FiveCut
import KiwiLean.R404.SquareFive

/-! Wiring fixed patches before the five-arm colour switch. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Nolin.Gates
open Switch (fill patch_wires_five radius_one)
open Shore (Mesh unsafeCut band band_finite unsafe_price unsafe_reads band_outer band_inner)
open scoped Classical

variable {s R T m r n h : ℕ} {u : Fin 5 → Site}

theorem fixed_wires (hp : 1 ≤ h) (eligible : (landed R T h u).Nonempty) :
    ∃ ν : Config, landed R T h u ⊆ {ω | fill ν R ω ∈ mixed T} := by
  obtain ⟨_,⟨F⟩⟩ := eligible
  have sep : Pairwise fun i j => 100*(2*h) < latticeDist (F.touch i) (F.touch j) := by
    simpa only [← mul_assoc,show 100*2 = (200:ℕ) by decide] using F.spread
  have clear (i : Fin 5) : min (F.touch i).1.natAbs (F.touch i).2.natAbs + 100*(2*h) < R := by
    rw [← mul_assoc]; exact F.clear i
  obtain ⟨σ,V,dis,sub,conn,touch⟩ := patch_wires_five F.touch (by omega : 1 ≤ 2*h) F.edge sep clear
  let col i := dye (labels (σ i))
  let ν : Config := fun x => if e : ∃ i, x ∈ V i then col e.choose else false
  refine ⟨ν,?_⟩
  rintro ω ⟨A⟩
  let U (i : Fin 5) := V i ∪ A.region (σ i)
  have large := clear 0
  have cross (i j : Fin 5) : Disjoint (V i) (A.region j) :=
    disjoint_left.mpr fun _ hv ha => (sub i hv).2.1.not_ge (A.range j _ ha).1
  have apart : Pairwise (Disjoint on U) := by
    intro i j ne
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨dis ne,cross i _⟩,
       disjoint_union_right.mpr ⟨(cross j _).symm,A.disjoint (σ.injective.ne ne)⟩⟩
  have start (i : Fin 5) : ∃ t, latticeDist 0 t = T ∧ Walk (U i) (spoke i) t := by
    obtain ⟨x,hx,w⟩ := A.path (σ i)
    have dist := latticeDist_triangle (F.touch (σ i)) (u (σ i)) (A.touch (σ i))
    rw [latticeDist_comm _ (u _)] at dist
    have near : latticeDist (F.touch (σ i)) (A.touch (σ i)) ≤ 2*h := by
      have := A.mark (σ i)
      have := F.mark (σ i)
      omega
    obtain ⟨q,hq,e⟩ := touch i (A.touch (σ i)) near (A.edge _)
    have enter : Walk (U i) (spoke i) (A.touch (σ i)) :=
      ((conn i q hq).mono subset_union_left).tail e (.inr w.1)
    exact ⟨x,hx,enter.trans (w.mono subset_union_right)⟩
  let C i := {x | Walk (U i) (spoke i) x}
  have cu (i : Fin 5) : C i ⊆ U i := fun _ h => Walk.target_mem h
  have outer : R ≤ T := by obtain ⟨_,e,w⟩ := A.path 0; exact (A.range _ _ w.target_mem).1.trans e.le
  refine ⟨col,balanced_dye (σ.trans labels),⟨⟨C,
    fun i j ne => (apart ne).mono (cu i) (cu j),?_,?_,?_,?_,?_⟩⟩⟩
  · intro i x hx
    rcases cu i hx with w | w
    · obtain ⟨pos,inner,_⟩ := sub i w
      refine ⟨inner.le.trans outer,?_⟩
      rintro (eq : x = 0)
      rw [eq] at pos; exact (lt_irrefl 0) pos
    obtain ⟨pos,bound⟩ := A.range _ _ w
    refine ⟨bound,?_⟩
    rintro (eq : x = 0)
    rw [eq,latticeDist_self] at pos; omega
  · intro i x hx
    rcases cu i hx with w | w
    · have e : ∃ j, x ∈ V j := ⟨i,w⟩
      have same : e.choose = i := by
        by_contra ne
        exact disjoint_left.mp (dis ne) e.choose_spec w
      simp only [fill,ite_eq_left (sub i w).2.1,ν,dite_eq_left e,same]
    exact (ite_eq_right (not_lt.mpr (A.range _ _ w).1)).trans (A.pure _ _ w)
  · intro i x hx adj
    rcases cu i hx with w | w
    · exact (sub i w).2.2 (radius_one adj)
    have := (A.range _ _ w).1.trans (adjacent_latticeDist_le_one adj)
    omega
  · intro i x hx
    exact Walk.mono inter_subset_right ((show Walk (U i) (spoke i) x from hx).restrict_of_component
      (V:=C i) (fun _ hw => hw))
  intro i
  obtain ⟨x,hx,w⟩ := start i
  exact ⟨x,w,hx⟩

theorem relative_unsafe {s t : ℕ} {ε : ℝ} (M : Mesh R m r n)
    (bound : (siteLaw critical).real (unsafeCut R m r n) ≤ ε)
    (off : Disjoint (band R) (boxAround 0 t ∩ (boxAround 0 (s-1))ᶜ)) :
    (siteLaw critical).real (unsafeCut R m r n ∩ phaseEvent 3 0 s t) ≤
      ε * phaseCost critical 3 0 s t := by
  rw [measureReal_inter_of_reads critical (band_finite _) ((finite_boxAround ..).subset inter_subset_left)
    off (unsafe_reads M) (shell_reads 3 0 s t)]
  exact mul_le_mul_of_nonneg_right bound measureReal_nonneg

private theorem color_cost {h D : ℕ} (M : Mesh R m r n) (start : 2*s ≤ R) (finish : 2*R ≤ T)
    (tiny : 100*h ≤ m) (hp : 1 ≤ h) (dp : 1 ≤ D) (size : 2*R ≤ 160*D*h) :
    (siteLaw critical).real (phaseEvent 3 0 s T \ unsafeCut R m r n) ≤
      ((644*D:ℕ):ℝ)^5 * (4*(siteLaw critical).real (possible R T)) := by
  let I := Fin 5 → ↥(cutGrid R h D)
  let E := fun f : I => landed R T h (fun i => (f i).val)
  have rp : 1 ≤ R := by have := M.mr; have := M.rr; omega
  have cover : phaseEvent 3 0 s T \ unsafeCut R m r n ⊆ ⋃ j : I, E j :=
    fun _ h => mem_iUnion.mpr (first_land M start finish tiny hp dp size h.2 h.1)
  have card : Fintype.card I ≤ (644*D)^5 := by
    simp only [I,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_left (cutGrid_card ..) _
  have each (f : I) : (siteLaw critical).real (E f) ≤
      4 * (siteLaw critical).real (possible R T) := by
    rcases (E f).eq_empty_or_nonempty with none|yes
    · rw [none,measureReal_empty]; positivity
    obtain ⟨ν,sub⟩ := fixed_wires hp yes
    exact (measureReal_mono sub).trans (fixed_cost (by omega) rp ν)
  apply ((measureReal_mono cover).trans (measureReal_iUnion_fintype_le E)).trans
  apply (Finset.sum_le_sum (fun f _ => each f)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

theorem switch_price {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ T : ℕ, 8*s ≤ T →
      phaseCost critical 3 0 s T ≤
      C*(siteLaw critical).real (possible (4*s) T) + ε*phaseCost critical 3 0 (8*s) T := by
  obtain ⟨n,np,good⟩ := unsafe_price pos
  let D := 100*n
  have dp : 1 ≤ D := by unfold D; omega
  obtain ⟨N,fromN⟩ := eventually_atTop.mp good
  refine ⟨((644*D:ℕ):ℝ)^5*4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+D)] with s big T finish
  let R := 4*s
  let h := R/D
  have hp : 1 ≤ h := Nat.div_pos (by dsimp [R]; omega) dp
  obtain ⟨r,M,bound⟩ := fromN R (by dsimp [R]; omega)
  have tiny : 100*h ≤ R/n := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr
    rw [show 100*h*n = D*h by unfold D; ring]
    exact Nat.mul_div_le R D
  have size : 2*R ≤ 160*D*h := by
    have low : R < (h+1)*D := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self h)
    have more := Nat.le_mul_of_pos_right D hp
    rw [add_mul,one_mul,mul_comm h D] at low
    rw [mul_assoc]; omega
  have yes := color_cost (s:=s) (T:=T) M (by dsimp [R]; omega) (by dsimp [R]; omega)
    tiny hp dp size
  have no := relative_unsafe (s:=8*s) (t:=T) M bound (band_outer (by dsimp [R]; omega))
  have sub : phaseEvent 3 0 s T ⊆ (phaseEvent 3 0 s T \ unsafeCut R (R/n) r n) ∪
      (unsafeCut R (R/n) r n ∩ phaseEvent 3 0 (8*s) T) := by
    intro ω hit
    by_cases bad : ω ∈ unsafeCut R (R/n) r n
    · exact .inr ⟨bad,Switch.shrink_inner (by omega) finish hit⟩
    exact .inl ⟨hit,bad⟩
  rw [mul_assoc]
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans (add_le_add yes no)

#print axioms switch_price
end KiwiLean.R404.Triangular.Five
