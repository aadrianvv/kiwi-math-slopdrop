import KiwiLean.R552.GibbsConditioning

/-! # Expected vacancy counts move by at most one under one deletion

Induct on the undeleted vertices using the exact matching disintegration.
If a given vertex u is covered, its partner v is deleted as well. The
induction comparison costs 1 minus the vacancy probability of v; the
observable at v itself costs at most that probability. Their sum is one.
This proves the expectation comparison without assuming a coupling.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)

theorem freeProbability_le_one {x : ℝ} (hx : 0 ≤ x) (A : Finset V) :
    freeProbability G x A ≤ 1 := by
  rw [← gibbsMean_one G hx]
  exact gibbsMean_mono G hx fun M => by unfold freeTest; split <;> norm_num

def vacancyCount (S : Finset V) (M : Finset (Sym2 V)) : ℝ :=
  ∑ v ∈ S, freeTest {v} M

def vacancyMean (x : ℝ) (S : Finset V) : ℝ :=
  gibbsMean G x (vacancyCount S)

theorem vacancyMean_eq (x : ℝ) (S : Finset V) :
    vacancyMean G x S = ∑ v ∈ S, freeProbability G x {v} :=
  gibbsMean_sum G x S fun v => freeTest {v}

theorem vacancyMean_erase (x : ℝ) (S : Finset V) (u : V) :
    vacancyMean G x S = vacancyMean G x (S.erase u) +
       (if u ∈ S then freeProbability G x {u} else 0) := by
  simp only [vacancyMean_eq]
  by_cases hu : u ∈ S
  · simpa only [hu,ite_true] using (Finset.sum_erase_add _ _ hu).symm
  · simp [hu,Finset.erase_eq_of_notMem]

theorem freeProbability_removed {x : ℝ} (hx : 0 ≤ x) {B : Finset V} {u : V}
    (hu : u ∈ B) :
    freeProbability (avoidVertices G B) x {u} = 1 := by
  rw [← gibbsMean_one (avoidVertices G B) hx]
  exact gibbsMean_congr (avoidVertices G B) x fun M => by
    have H := ((isMatching_avoidVertices G B M.1).mp M.2).2 hu
    simp only [freeTest_singleton,H,ite_true]

theorem vacancyCount_insert_edge (S : Finset V) {u v : V} (hu : u ∉ S)
    {M : Finset (Sym2 V)} (hv : v ∈ free M) :
    vacancyCount S (insert s(u,v) M) = vacancyCount S M - (if v ∈ S then 1 else 0) := by
  have H (a : V) (ha : a ∈ S) :
      freeTest {a} (insert s(u,v) M) = freeTest {a} M - (if a = v then 1 else 0) := by
    have hne : a ≠ u := fun h => hu (h ▸ ha)
    by_cases h : a = v
    · subst a
      simp only [freeTest_singleton,hv,ite_true,free_insert,Finset.mem_sdiff,
        Sym2.mem_toFinset,Sym2.mem_iff,or_true,not_true_eq_false,and_false,ite_false,sub_self]
    · simp only [freeTest_singleton,free_insert,Finset.mem_sdiff,Sym2.mem_toFinset,
        Sym2.mem_iff,hne,h,or_self,not_false_eq_true,and_true,ite_false,sub_zero]
  simp only [vacancyCount]
  rw [Finset.sum_congr rfl H,Finset.sum_sub_distrib,Finset.sum_ite_eq']

omit [DecidableEq V] in
private theorem gibbsMean_sub_const {x : ℝ} (hx : 0 ≤ x)
    (f : Finset (Sym2 V) → ℝ) (c : ℝ) :
    gibbsMean G x (fun M => f M-c) = gibbsMean G x f-c := by
  have H : gibbsMean G x (fun _ => -c) = -c := by
    calc
      _ = gibbsMean G x (fun _ => (-c)*1) := by simp only [mul_one]
      _ = _ := by rw [gibbsMean_const_mul,gibbsMean_one G hx,mul_one]
  change gibbsMean G x (fun M => f M + (-c)) = gibbsMean G x f + (-c)
  rw [gibbsMean_add,H]

variable [DecidableRel G.Adj]

theorem vacancyMean_vertex_split {x : ℝ} (hx : 0 ≤ x)
    (S : Finset V) {u : V} (hu : u ∉ S) :
    vacancyMean G x S =
      freeProbability G x {u} * vacancyMean (avoidVertices G {u}) x S +
        ∑ v ∈ G.neighborFinset u, (x * freeProbability G x {u,v}) *
          (vacancyMean (avoidVertices G {u,v}) x S - (if v ∈ S then 1 else 0)) := by
  unfold vacancyMean
  rw [gibbsMean_vertex_split G hx u]
  congr 1
  refine Finset.sum_congr rfl fun v _ => congrArg (fun r : ℝ => (x*freeProbability G x {u,v})*r) ?_
  rw [← gibbsMean_sub_const (avoidVertices G {u,v}) hx]
  apply gibbsMean_congr
  intro M
  exact vacancyCount_insert_edge S hu (((isMatching_avoidVertices G {u,v} M.1).mp M.2).2
    (by simp))

omit [DecidableRel G.Adj] in
theorem vacancyMean_delete_difference {x : ℝ} (hx : 0 ≤ x)
    (A S : Finset V) {u : V} (hu : u ∉ A) (huS : u ∉ S) :
    |vacancyMean (avoidVertices G (insert u A)) x S - vacancyMean (avoidVertices G A) x S| ≤
      1 - freeProbability (avoidVertices G A) x {u} := by
  let P (n : ℕ) : Prop := ∀ (A S : Finset V) (u : V), Fintype.card V-A.card = n →
    u ∉ A → u ∉ S →
    |vacancyMean (avoidVertices G (insert u A)) x S - vacancyMean (avoidVertices G A) x S| ≤
      1-freeProbability (avoidVertices G A) x {u}
  have T (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A S u hn hu huS
      let F := avoidVertices G A
      let F' := avoidVertices G (insert u A)
      have EF : avoidVertices F {u} = F' := by
        dsimp [F,F']
        rw [avoidVertices_union]
        congr 1
        ext t; simp
      have EFF (v : V) : avoidVertices F {u,v} = avoidVertices G (insert v (insert u A)) := by
        dsimp [F]
        rw [avoidVertices_union]
        congr 1
        ext t; simp [or_left_comm]
      let m := vacancyMean F' x S
      let p := freeProbability F x {u}
      let w (v : V) := x*freeProbability F x {u,v}
      let f (v : V) := vacancyMean (avoidVertices F {u,v}) x S - (if v ∈ S then 1 else 0)
      let s := F.neighborFinset u
      have W : 1 = p + ∑ v ∈ s, w v := freeProbability_vertex_split F hx u
      have E := vacancyMean_vertex_split F hx S huS
      rw [EF] at E
      change vacancyMean F x S = p*m + ∑ v ∈ s, w v*f v at E
      have hB (v : V) (hv : v ∈ s) : |f v-m| ≤ 1 := by
        let B := insert u A
        have ha : A.card < Fintype.card V := by
          calc
            _ < B.card := by simp [B,Finset.card_insert_of_notMem hu]
            _ ≤ _ := Finset.card_le_univ B
        have hsmall : Fintype.card V-B.card < n := by
          rw [← hn,show B.card = A.card+1 from Finset.card_insert_of_notMem hu]
          omega
        have hvG : F.Adj u v := (F.mem_neighborFinset u v).mp hv
        have hV : v ∉ B := by
          intro h
          rcases Finset.mem_insert.mp h with he | hA
          · exact hvG.1.ne he.symm
          · exact hvG.2.2 hA
        have hES : v ∉ S.erase v := Finset.notMem_erase v S
        have hh := ih (Fintype.card V-B.card) hsmall B (S.erase v) v rfl hV hES
        have hp : 0 ≤ freeProbability F' x {v} := freeProbability_nonneg F' hx _
        have hh' : |vacancyMean (avoidVertices G (insert v B)) x (S.erase v) -
            vacancyMean F' x (S.erase v)| ≤ 1-freeProbability F' x {v} := hh
        rw [abs_le] at hh' ⊢
        dsimp only [f,m]
        rw [EFF, vacancyMean_erase (avoidVertices G (insert v B)) x S v,
          vacancyMean_erase F' x S v,freeProbability_removed G hx (Finset.mem_insert_self v B)]
        by_cases h : v ∈ S
        · simp only [h,ite_true]
          constructor <;> linarith only [hh'.1,hh'.2,hp]
        · simp only [h,ite_false]
          constructor <;> linarith only [hh'.1,hh'.2,hp]
      have ED : vacancyMean F x S - m = ∑ v ∈ s, w v*(f v-m) := by
        calc
          _ = p*m + (∑ v ∈ s, w v*f v) - (p + ∑ v ∈ s, w v)*m := by rw [← W,one_mul,E]
          _ = _ := by simp only [add_mul,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]; ring
      change |m - vacancyMean F x S| ≤ 1-p
      rw [abs_sub_comm,ED]
      calc
        _ ≤ ∑ v ∈ s, |w v*(f v-m)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ s, w v := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hn : 0 ≤ w v := mul_nonneg hx (freeProbability_nonneg F hx _)
          rw [abs_mul,abs_of_nonneg hn]
          exact (mul_le_mul_of_nonneg_left (hB v hv) hn).trans_eq (mul_one _)
        _ = _ := by linarith only [W]
  exact T (Fintype.card V-A.card) A S u rfl hu huS

omit [DecidableRel G.Adj] in
theorem vacancyMean_one_deletion {x : ℝ} (hx : 0 ≤ x)
    (S : Finset V) {u : V} (hu : u ∉ S) :
    |vacancyMean (avoidVertices G {u}) x S - vacancyMean G x S| ≤
      1-freeProbability G x {u} := by
  simpa only [avoidVertices_empty,Finset.insert_empty] using
    vacancyMean_delete_difference G hx ∅ S (Finset.notMem_empty u) hu

#print axioms vacancyMean_one_deletion

end KiwiLean.R552
