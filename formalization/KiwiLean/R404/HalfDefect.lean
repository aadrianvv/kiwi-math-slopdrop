import KiwiLean.R404.HalfPrice

/-! A pair of incoming arms on one side of a straight cut and a
disjoint continuation of one of them anywhere have probability
o(h/r), uniformly in scale. This includes same-colour pairs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R398 (flipColors)
open scoped Classical

variable {c : Site} {h r : ℕ} {ω : Config}

def anywhere (c : Site) (h r : ℕ) : Set Config :=
  {ω | ∃ a ∈ boxAround c h, ∃ b, latticeDist c b = r ∧ Walk (openSites ω ∩ boxAround c r) a b}

theorem anywhere_reads : ReadsColors (boxAround c r) (anywhere c h r) := by
  have move {ω ν : Config} (e : EqOn ω ν (boxAround c r))
      (yes : ω ∈ anywhere c h r) : ν ∈ anywhere c h r := by
    obtain ⟨a,ha,b,hb,w⟩ := yes
    exact ⟨a,ha,b,hb,w.mono (fun _ hz => And.intro ((e hz.2).symm.trans hz.1) hz.2)⟩
  exact fun _ _ e => ⟨move e,move e.symm⟩

theorem anywhere_inc : IncreasingColors (anywhere c h r) := by
  rintro ω ν ⟨a,ha,b,hb,w⟩ up
  exact ⟨a,ha,b,hb,w.mono (fun z hz => And.intro (up z hz.1) hz.2)⟩

theorem anywhere_small {ε : ℝ} (pos : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ c h r, 20 ≤ h → K*h < r →
      (siteLaw critical).real (anywhere c h r) ≤ ε := by
  obtain ⟨K,kp,S⟩ := critical_boxArm_small ε pos
  refine ⟨K,kp,fun c h r hp size => le_trans
    (measureReal_mono (s₂:=BoxArm c h (K*h)) ?_) (S c h (K*h) hp le_rfl)⟩
  rintro ω ⟨a,ha,b,hb,w⟩
  exact ⟨a,ha,b,not_le.mpr (hb.symm ▸ size),w.mono inter_subset_left⟩

private theorem disjoint_reads {U : Set Site} {A B : Set Config}
    (a : ReadsColors U A) (b : ReadsColors U B) :
    ReadsColors U (disjointColorOccurrence A B) := by
  have lift {W : Set Site} {E : Set Config} (read : ReadsColors U E)
      {ω ν : Config} (eq : EqOn ω ν U) (given : ColorForces W ω E) : ColorForces W ν E := by
    intro η he
    let x := fun i => if i ∈ U then η i else ω i
    refine (read (ω:=x) (ω':=η) (by intro i hi; simp [x,hi])).mp (given ?_)
    intro i hi
    by_cases h : i ∈ U
    · exact (ite_eq_left h).trans ((he hi).trans (eq h).symm)
    exact ite_eq_right h
  have move {ω ν : Config} (eq : EqOn ω ν U) (h : ω ∈ disjointColorOccurrence A B) :
      ν ∈ disjointColorOccurrence A B := by
    obtain ⟨W,V,off,f,g⟩ := h
    exact ⟨W,V,off,lift a eq f,lift b eq g⟩
  exact fun _ _ e => ⟨move e,move e.symm⟩

def whiteDefect (c : Site) (h r : ℕ) : Set Config :=
  let A := reach c h r
  let C := anywhere c h r
  (disjointColorOccurrence A C ∩ (flipColors ⁻¹' A)) ∪
    disjointColorOccurrence (disjointColorOccurrence A A) C

def defect (c : Site) (h r : ℕ) : Set Config :=
  whiteDefect c h r ∪ (flipColors ⁻¹' whiteDefect c h r)

theorem defect_reads : ReadsColors (boxAround c r) (defect c h r) := by
  have rd : ReadsColors (boxAround c r) (whiteDefect c h r) := by
    intro ν η e
    exact or_congr (and_congr (disjoint_reads reach_reads anywhere_reads e)
      (dark_reads reach_reads e)) (disjoint_reads (disjoint_reads reach_reads reach_reads) anywhere_reads e)
  exact fun _ _ e => or_congr (rd e) (dark_reads rd e)

private theorem white_bound (c : Site) (h r : ℕ) :
    (siteLaw critical).real (whiteDefect c h r) ≤
      2 * ((siteLaw critical).real (both c h r) * (siteLaw critical).real (anywhere c h r)) := by
  let A := reach c h r
  let C := anywhere c h r
  have a : ReadsColors (boxAround c r) A := reach_reads
  have read : ReadsColors (boxAround c r) C := anywhere_reads
  have inc : IncreasingColors A := reach_inc
  have fin := finite_boxAround c r
  have first := siteLaw_BK_decreasing critical fin a (dark_reads a) read inc (dark_dec inc) anywhere_inc
  have second := siteLaw_BK_decreasing critical fin (disjoint_reads a a)
    (B:=univ) (fun _ _ _ => iff_of_true trivial trivial) read
    (inc.disjointColorOccurrence inc) (fun _ _ _ _ => trivial) anywhere_inc
  rw [inter_univ,inter_univ] at second
  rw [two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add first (second.trans
    (mul_le_mul_of_nonneg_right (siteLaw_BK_complement fin a a inc inc) measureReal_nonneg)))

theorem defect_bound {ε : ℝ} (pos : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ (c : Site) (h r : ℕ), N ≤ h → K*h < r →
      (r:ℝ) * (siteLaw critical).real (defect c h r) ≤ ε*h := by
  obtain ⟨B,bp,N,np,price⟩ := mixed_halfplane_bound
  have bp' : 0 < B := by linarith
  obtain ⟨K,kp,arm⟩ := anywhere_small (ε:=ε/(4*B)) (by positivity)
  refine ⟨K,kp,N+20,by omega,?_⟩
  intro c h r hp size
  have S := price c h r (by omega)
  have T := arm c h r (by omega) size
  have one := white_bound c h r
  have pay := (measureReal_union_le (μ:=siteLaw critical) _ _).trans
    (add_le_add one ((flip_le _).trans one))
  apply (mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg (α:=ℝ) r)).trans
  calc
    _ = 4*((r:ℝ)*(siteLaw critical).real (both c h r)) *
        (siteLaw critical).real (anywhere c h r) := by ring
    _ ≤ 4*(B*h)*(ε/(4*B)) := mul_le_mul (mul_le_mul_of_nonneg_left S (by norm_num)) T
      measureReal_nonneg (by positivity)
    _ = _ := by field_simp

#print axioms defect_bound
end KiwiLean.R404.Triangular.Shore
