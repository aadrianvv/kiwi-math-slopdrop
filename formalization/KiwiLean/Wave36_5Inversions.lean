module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The Durbin–Stuart bound on one permutation, via the transitive orientation
of its inversion graph. An oriented two-edge path determines an unordered pair
of outgoing neighbors of its first vertex, and one of incoming neighbors of
its last vertex. Both counts are exact for the reversal. -/
@[expose] public section
namespace KiwiLean.Wave36_5.InversionBound
open Finset
noncomputable section
private def bit (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

variable {n : ℕ}
def inversions (p : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ p ij.2 < p ij.1).card

def displacementSq (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ((p i).val - (i.val : ℝ))^2

private def row {I : Type*} [Fintype I] (a : I → I → ℝ) (i : I) := ∑ j, a i j
private def col {I : Type*} [Fintype I] (a : I → I → ℝ) (i : I) := ∑ j, a j i

private theorem wedges {I : Type*} [Fintype I] [DecidableEq I]
    (R : I → I → Prop) [DecidableRel R]
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (irr : ∀ i, ¬ R i i) :
    let a := fun i j => bit (R i j)
    let w := 2 * ∑ i, col a i * row a i
    let d := ∑ i, (row a i)^2 - ∑ i, row a i
    w ≤ d ∧ ((∀ i j, i ≠ j → R i j ∨ R j i) → w = d) := by
  classical
  intro a w d
  let f (i j k : I) := a i j * a j k + a i k * a k j + if j = k then a i j else 0
  let g (i j k : I) := a i j * a i k
  have point (i j k) : f i j k ≤ g i j k ∧
      ((j ≠ k → R j k ∨ R k j) → f i j k = g i j k) := by
    by_cases h : j = k
    · subst k
      by_cases e : R i j <;> simp [f,g,a,bit,e,irr]
    · have h' : R j k → ¬ R k j := fun u v => irr j (trans u v)
      by_cases e : R i j <;> by_cases b : R i k <;> by_cases c : R j k <;> by_cases z : R k j <;>
        simp_all [f,g,a,bit]
      all_goals first | exact (b (trans e c)).elim | exact (e (trans b z)).elim
  have wedge_sum : ∑ i, ∑ j, ∑ k, a i j * a j k = ∑ j, col a j * row a j := by
    simp_rw [← mul_sum]
    rw [sum_comm]
    simp [col,row,sum_mul]
  have swap (i) : ∑ j, ∑ k, a i k * a k j = ∑ j, ∑ k, a i j * a j k := sum_comm
  have fs : ∑ i, ∑ j, ∑ k, f i j k = w + ∑ i, row a i := by
    simp only [f,sum_add_distrib,swap,sum_ite_eq,mem_univ,ite_true]
    simp [w,wedge_sum,row,two_mul]
  have gs : ∑ i, ∑ j, ∑ k, g i j k = ∑ i, (row a i)^2 := by
    simp only [g,row,pow_two,← mul_sum,← sum_mul]
  constructor
  · have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
        sum_le_sum (s := univ) fun k _ => (point i j k).1
    rw [fs,gs] at hh
    exact le_sub_iff_add_le.mpr hh
  · intro total
    have hh := sum_congr (s₁ := univ) rfl fun i _ => sum_congr (s₁ := univ) rfl fun j _ =>
        sum_congr (s₁ := univ) rfl fun k _ => (point i j k).2 (total j k)
    rw [fs,gs] at hh
    exact eq_sub_of_add_eq hh

private def invRel (p : Equiv.Perm (Fin n)) (i j : Fin n) := i < j ∧ p j < p i
private instance (p : Equiv.Perm (Fin n)) : DecidableRel (invRel p) :=
  fun i j => inferInstanceAs (Decidable (i < j ∧ p j < p i))
private def edge (p : Equiv.Perm (Fin n)) (i j : Fin n) := bit (invRel p i j)

private theorem before (i : Fin n) : ∑ j, bit (j < i) = (i.val : ℝ) := by
  have eq : univ.filter (fun j => j < i) = Iio i := by ext j; simp
  simp [bit,eq]
private theorem rank_diff (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (p i).val - (i.val : ℝ) = row (edge p) i - col (edge p) i := by
  have one (j) : bit (p j < p i) - bit (j < i) = edge p i j - edge p j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · have ne := p.injective.ne h.ne
      rcases lt_or_gt_of_ne ne with a | a <;> simp [edge,bit,invRel,h,h.not_gt,a,a.not_gt]
    · simp [bit,edge]
    · have ne := p.injective.ne h.ne
      rcases lt_or_gt_of_ne ne with a | a <;> simp [edge,bit,invRel,h,h.not_gt,a,a.not_gt]
  rw [← before (p i),← before i,← Equiv.sum_comp p (fun j => bit (j < p i))]
  simp only [row,col,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => one j

private theorem edge_sum (p : Equiv.Perm (Fin n)) : ∑ i, row (edge p) i = (inversions p : ℝ) := by
  rw [show ∑ i, row (edge p) i = ∑ ij : Fin n × Fin n, edge p ij.1 ij.2 by
    simp [row,Fintype.sum_prod_type]]
  exact sum_boole (fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ p ij.2 < p ij.1) univ


private def degree (p : Equiv.Perm (Fin n)) (i : Fin n) :=
  row (edge p) i + col (edge p) i

private theorem degrees_sum (p : Equiv.Perm (Fin n)) :
    ∑ i, degree p i = 2 * inversions p := by
  have hc : ∑ i, col (edge p) i = ∑ i, row (edge p) i := sum_comm
  simp [degree,sum_add_distrib,hc,edge_sum,two_mul]

private theorem wedge_energy (p : Equiv.Perm (Fin n)) :
    let D := ∑ i, (degree p i)^2
    D + 4*inversions p ≤ 3*displacementSq p ∧
      ((∀ i j, i ≠ j → invRel p i j ∨ invRel p j i) →
        D + 4*inversions p = 3*displacementSq p) := by
  intro D
  have tr {i j k} (a : invRel p i j) (b : invRel p j k) : invRel p i k :=
    ⟨a.1.trans b.1,b.2.trans a.2⟩
  have ir (i) : ¬ invRel p i i := fun h => (lt_irrefl i) h.1
  let a := edge p
  let X := ∑ i, (row a i)^2
  let Y := ∑ i, (col a i)^2
  let Z := ∑ i, col a i * row a i
  have left := wedges (invRel p) (@tr) ir
  have right := wedges (fun i j => invRel p j i) (fun u v => tr v u) ir
  have hc : ∑ i, col a i = inversions p := (sum_comm).trans (edge_sum p)
  change 2*Z ≤ X-∑ i, row a i ∧ _ at left
  change 2*∑ i, row a i * col a i ≤ Y-∑ i, col a i ∧ _ at right
  have eL := left.1
  have eR := right.1
  have comm : ∑ i, row a i * col a i = Z := sum_congr rfl fun _ _ => mul_comm ..
  have er : ∑ i, row a i = inversions p := edge_sum p
  rw [er] at eL
  rw [comm,hc] at eR
  have ds : D = X + Y + 2*Z := by
    change ∑ i, (row a i + col a i)^2 = _
    simp only [X,Y,Z,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  have en : displacementSq p = X + Y - 2*Z := by
    simp only [displacementSq,rank_diff,X,Y,Z,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; change (row a i - col a i)^2 = _; ring
  refine ⟨by linarith,?_⟩
  intro total
  have l := left.2 total
  have r := right.2 (fun i j h => (total i j h).symm)
  change 2*Z = X-∑ i, row a i at l
  change 2*∑ i, row a i * col a i = Y-∑ i, col a i at r
  rw [er] at l
  rw [comm,hc] at r
  linarith

private theorem total_iff_reverse (p : Equiv.Perm (Fin n)) :
    (∀ i j, i ≠ j → invRel p i j ∨ invRel p j i) ↔ p = Fin.revPerm := by
  constructor
  · intro h
    ext i
    have anti (i j) : p j < p i ↔ i < j := by
      constructor
      · intro hp
        rcases h i j (fun eq => hp.ne (congrArg p eq.symm)) with a|b
        · exact a.1
        · exact (hp.asymm b.2).elim
      · intro hij
        rcases h i j hij.ne with a|b
        · exact a.2
        · exact (hij.asymm b.1).elim
    have hh := before (p i)
    rw [← Equiv.sum_comp p (fun j => bit (j < p i))] at hh
    simp_rw [anti] at hh
    have eq : univ.filter (fun j => i < j) = Ioi i := by ext j; simp
    have hw : ∑ j, bit (i < j) = ((n-1-i.val : ℕ) : ℝ) := by simp [bit,eq]
    have hval : (p i).val = n-1-i.val := by exact_mod_cast hh.symm.trans hw
    change (p i).val = n-(i.val+1)
    omega
  · rintro rfl i j h
    rcases lt_or_gt_of_ne h with a|a
    · exact Or.inl ⟨a,Fin.rev_lt_rev.mpr a⟩
    · exact Or.inr ⟨a,Fin.rev_lt_rev.mpr a⟩


private theorem max_degree (p : Equiv.Perm (Fin n)) (i : Fin n) :
    degree p i ≤ n-1 ∧ (degree p i = n-1 ↔ ∀ j, i ≠ j → invRel p i j ∨ invRel p j i) := by
  let f (j : Fin n) := edge p i j + edge p j i
  let b (j : Fin n) := if i=j then (0 : ℝ) else 1
  have point (j) : f j ≤ b j ∧ (f j = b j ↔ (i ≠ j → invRel p i j ∨ invRel p j i)) := by
    by_cases h : i = j
    · subst j; simp [f,b,edge,bit,invRel]
    · have ha : invRel p i j → ¬ invRel p j i := fun x y => x.1.asymm y.1
      by_cases x : invRel p i j <;> by_cases y : invRel p j i <;> simp_all [f,b,edge,bit]
  have sums : ∑ j, b j = (n:ℝ)-1 := by
    have split (j) : b j = 1 - (if i = j then (1:ℝ) else 0) := by by_cases h : i=j <;> simp [b,h]
    simp [split,sum_sub_distrib]
  have fd : degree p i = ∑ j, f j := by simp [degree,row,col,f,sum_add_distrib]
  rw [fd,← sums]
  have hle := fun (j : Fin n) (_ : j ∈ univ) => (point j).1
  exact ⟨sum_le_sum hle,⟨fun h j => (point j).2.mp ((sum_eq_sum_iff_of_le hle).mp h j (mem_univ j)),
    fun h => sum_congr rfl fun j _ => (point j).2.mpr (h j)⟩⟩

private theorem max_count (p : Equiv.Perm (Fin n)) :
    2*(inversions p : ℝ) ≤ n*(n-1 : ℝ) ∧
    (2*(inversions p : ℝ) = n*(n-1 : ℝ) ↔ p = Fin.revPerm) := by
  rw [← degrees_sum,← total_iff_reverse]
  have c : ∑ _ : Fin n, ((n:ℝ)-1) = n*(n-1 : ℝ) := by simp; ring
  rw [← c]
  have hle := fun (i : Fin n) (_ : i ∈ univ) => (max_degree p i).1
  exact ⟨sum_le_sum hle,⟨fun h i => (max_degree p i).2.mp ((sum_eq_sum_iff_of_le hle).mp h i (mem_univ i)),
    fun h => sum_congr rfl fun i _ => (max_degree p i).2.mpr (h i)⟩⟩

/-- The intermediate Durbin–Stuart bound, with denominators cleared. -/
theorem inversion_displacement_bound (p : Equiv.Perm (Fin n)) :
    4*(inversions p : ℝ)^2 + 4*n*inversions p ≤ 3*n*displacementSq p := by
  have squares := sum_nonneg (s := (univ : Finset (Fin n)))
    (f := fun i => (degree p i - 2*inversions p / n)^2) (fun i _ => sq_nonneg _)
  by_cases hn : n=0
  · subst n
    simp [inversions]
  have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  let u := 2*(inversions p : ℝ)/n
  have ex (i) : (degree p i-u)^2 = (degree p i)^2 - (degree p i)*(2*u) + u^2 := by ring
  change 0 ≤ ∑ i, (degree p i-u)^2 at squares
  simp only [ex,sum_add_distrib,sum_sub_distrib,← sum_mul,degrees_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at squares
  have mean : (n:ℝ)*u = 2*inversions p := by dsimp [u]; rw [mul_comm,div_mul_cancel₀ _ hne]
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have cs : 4*(inversions p : ℝ)^2 ≤ n*∑ i, (degree p i)^2 := by
    nlinarith [mul_nonneg nn squares,congrArg (fun z : ℝ => z^2) mean,
      congrArg (fun z : ℝ => z*(2*inversions p)) mean]
  nlinarith [mul_le_mul_of_nonneg_left (wedge_energy p).1 nn]

/-- Sharp squared contraction ratio for a single permutation, with no division.
For positive inversion count the equality case is precisely reversal. -/
theorem sharp_inversion_ratio (p : Equiv.Perm (Fin n)) (hn : 2 ≤ n) :
    4*(n+1 : ℝ)*(inversions p : ℝ)^2 ≤ 3*n*(n-1 : ℝ)*displacementSq p ∧
    (0 < inversions p → (4*(n+1 : ℝ)*(inversions p : ℝ)^2 = 3*n*(n-1 : ℝ)*displacementSq p ↔
      p = Fin.revPerm)) := by
  let k : ℝ := inversions p
  let S := displacementSq p
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have kk : 0 ≤ k := Nat.cast_nonneg _
  have maxK := (max_count p).1
  change 2*k ≤ _ at maxK
  have aux := inversion_displacement_bound p
  change 4*k^2 + 4*n*k ≤ 3*n*S at aux
  have hmul := mul_le_mul_of_nonneg_left aux (by linarith : 0 ≤ (n:ℝ)-1)
  change 4*(n+1 : ℝ)*k^2 ≤ 3*n*(n-1 : ℝ)*S ∧ _
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right maxK kk],?_⟩
  intro hk
  have kp : 0 < k := by dsimp [k]; exact_mod_cast hk
  constructor
  · intro eq
    change 4*(n+1 : ℝ)*k^2 = 3*n*(n-1 : ℝ)*S at eq
    apply (max_count p).2.mp
    change 2*k = _
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne maxK h) kp]
  · intro hp
    have total := (total_iff_reverse p).2 hp
    have dd (i) := (max_degree p i).2.mpr (total i)
    have he := (wedge_energy p).2 total
    simp [dd] at he
    have km := (max_count p).2.mpr hp
    change 2*k = _ at km
    change 4*(n+1 : ℝ)*k^2 = 3*n*(n-1 : ℝ)*S
    change (n:ℝ)*(n-1)^2 + 4*k = 3*S at he
    calc
      _ = (n+1 : ℝ)*(2*k)^2 := by ring
      _ = _ := by rw [km]; nlinarith [congrArg (fun z : ℝ => (n:ℝ)*(n-1)*z) he,
          congrArg (fun z : ℝ => (n:ℝ)*(n-1)*z) km]

#print axioms inversion_displacement_bound
#print axioms sharp_inversion_ratio

def inversionGaps (p : Equiv.Perm (Fin n)) : ℝ :=
  ∑ q ∈ univ.filter (fun q : Fin n × Fin n => q.1 < q.2 ∧ p q.2 < p q.1),
    ((q.2.val : ℝ) - q.1.val)

/-- Sum of position gaps, derived from the rank difference and reindexing. -/
theorem twice_inversionGaps (p : Equiv.Perm (Fin n)) :
    2*inversionGaps p = displacementSq p := by
  let a := edge p
  let v (i : Fin n) : ℝ := i.val
  have coord (i j) : (if i < j ∧ p j < p i then v j - v i else 0) =
      a i j * v j - a i j * v i := by
    by_cases h : i < j ∧ p j < p i <;> simp [h,a,edge,invRel,bit]
  have gap : inversionGaps p = ∑ i, v i * (col a i - row a i) := by
    unfold inversionGaps
    rw [sum_filter,Fintype.sum_prod_type]
    change (∑ i, ∑ j, if i < j ∧ p j < p i then v j-v i else 0) = _
    simp only [coord,sum_sub_distrib,mul_sub]
    congr 1
    · rw [sum_comm]
      apply sum_congr rfl; intro i _; rw [col,mul_comm,sum_mul]
    · apply sum_congr rfl; intro i _; rw [row,mul_comm,sum_mul]
  have diff (i) : col a i - row a i = v i - v (p i) := by
    have := rank_diff p i
    change v (p i) - v i = row a i - col a i at this
    linarith
  have sq := Equiv.sum_comp p (fun i => (v i)^2)
  rw [gap]
  simp only [diff,mul_sum,displacementSq]
  have identity (i) : 2*(v i*(v i-v (p i))) =
      (v (p i)-v i)^2 + (v i)^2 - (v (p i))^2 := by ring
  simp only [identity,sum_sub_distrib,sum_add_distrib,sq,add_sub_cancel_right]
  rfl

/-- The squared contraction bound, written directly with the filtered
sum of gaps. Equality for a distinct pair is detected by positive count. -/
theorem sharp_gap_ratio (p : Equiv.Perm (Fin n)) (hn : 2 ≤ n) :
    let k : ℝ := inversions p
    let C : ℝ := 3*n*(n-1 : ℝ)/(2*(n+1 : ℝ))
    k^2 ≤ C * inversionGaps p ∧
      (0 < k → (k^2 = C * inversionGaps p ↔ p = Fin.revPerm)) := by
  intro k C
  have d : 0 < 2*(n+1 : ℝ) := by positivity
  have scale : C * (2*(n+1 : ℝ)) = 3*n*(n-1 : ℝ) := div_mul_cancel₀ _ d.ne'
  obtain ⟨le,eq⟩ := sharp_inversion_ratio p hn
  rw [← twice_inversionGaps] at le eq
  change 4*(n+1 : ℝ)*k^2 ≤ _ at le
  refine ⟨(le_of_mul_le_mul_right ?_ d),?_⟩
  · nlinarith [congrArg (fun z : ℝ => z*inversionGaps p) scale]
  · intro hk
    have pos : 0 < inversions p := by change 0 < (inversions p : ℝ) at hk; exact_mod_cast hk
    rw [← eq pos]
    change k^2 = _ ↔ 4*(n+1 : ℝ)*k^2 = _
    constructor
    · intro he
      rw [he]
      nlinarith [congrArg (fun z : ℝ => z*inversionGaps p) scale]
    · intro he
      apply mul_right_cancel₀ d.ne'
      nlinarith [congrArg (fun z : ℝ => z*inversionGaps p) scale]

#print axioms twice_inversionGaps
#print axioms sharp_gap_ratio

/-- Count triples of positions whose extreme pair is inverted. These are
precisely the triples with two or three inversion edges. -/
def inversionTriples (p : Equiv.Perm (Fin n)) : ℕ :=
  ∑ q ∈ univ.filter (fun q : Fin n × Fin n => q.1 < q.2 ∧ p q.2 < p q.1),
    (Ioo q.1 q.2).card

theorem extreme_inverted_iff (p : Equiv.Perm (Fin n)) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) :
    p k < p i ↔ 2 ≤ (if p j < p i then 1 else 0 : ℕ) +
      (if p k < p i then 1 else 0) + (if p k < p j then 1 else 0) := by
  have a := p.injective.ne hij.ne
  have b := p.injective.ne hjk.ne
  by_cases x : p j < p i <;> by_cases y : p k < p i <;> by_cases z : p k < p j <;>
    simp [x,y,z] <;> omega

theorem displacement_triples (p : Equiv.Perm (Fin n)) :
    displacementSq p / 2 = (inversions p : ℝ) + inversionTriples p := by
  have eq : inversionGaps p = (inversions p : ℝ) + inversionTriples p := by
    let s := univ.filter (fun q : Fin n × Fin n => q.1 < q.2 ∧ p q.2 < p q.1)
    change ∑ q ∈ s, ((q.2.val : ℝ)-q.1.val) = (s.card : ℝ) + ((∑ q ∈ s, (Ioo q.1 q.2).card : ℕ) : ℝ)
    rw [Nat.cast_sum]
    calc
      _ = ∑ q ∈ s, (1 + ((Ioo q.1 q.2).card : ℝ)) := by
        apply sum_congr rfl
        intro q hq
        have h : q.1.val < q.2.val := (mem_filter.mp hq).2.1
        rw [Fin.card_Ioo,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
        simp
      _ = _ := by simp [sum_add_distrib]
  linarith [twice_inversionGaps p]

theorem inversion_triple_bound (p : Equiv.Perm (Fin n)) :
    2*(inversions p : ℝ)^2 - n*inversions p ≤ 3*n*inversionTriples p := by
  have he := displacement_triples p
  nlinarith [inversion_displacement_bound p,congrArg (fun z : ℝ => (n:ℝ)*z) he]

#print axioms extreme_inverted_iff
#print axioms displacement_triples
#print axioms inversion_triple_bound
end
end KiwiLean.Wave36_5.InversionBound
