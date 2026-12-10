import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Wave 10.4: a dense matrix resisting every single-entry edit

Thomassé's Barbados 2016 question 25 asks about a balanced bipartite graph
of minimum degree strictly above (1/2 + ε)n. We use its square biadjacency matrix.
The permanent below is mathlib's sum over permutations of products of entries.
-/
namespace KiwiLean.Wave10_4

open Finset MvPolynomial
abbrev F := ZMod 3
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def degreeVector (f : ι → ι) : ι →₀ ℕ :=
  ∑ i, Finsupp.single (f i) 1

private lemma degree_id (i : ι) : degreeVector id i = 1 := by
  classical
  simp [degreeVector, Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [DecidableEq ι] in
private lemma degree_perm (e : Equiv.Perm ι) :
    degreeVector e = degreeVector id := by
  exact Equiv.sum_comp e (fun i => Finsupp.single i 1)

private lemma bijective_of_degree {f : ι → ι} (h : degreeVector f = degreeVector id) :
    Function.Bijective f := by
  classical
  apply Finite.surjective_iff_bijective.mp
  intro j
  by_contra hn
  push Not at hn
  have hz : degreeVector f j = 0 := by
    simp [degreeVector, Finsupp.finsetSum_apply, hn]
  rw [h, degree_id] at hz
  contradiction

private noncomputable def column (M : Matrix ι ι F) (j : ι) : MvPolynomial ι F :=
  ∑ i, C (M i j) * X i

private theorem coeff_columns (M : Matrix ι ι F) :
    (∏ j, column M j).coeff (degreeVector id) = M.permanent := by
  classical
  simp only [column, Fintype.prod_sum, C_mul_X_eq_monomial, coeff_sum, Matrix.permanent]
  have term (f : ι → ι) :
      (∏ j, monomial (Finsupp.single (f j) 1) (M (f j) j) : MvPolynomial ι F) =
        monomial (degreeVector f) (∏ j, M (f j) j) :=
    AddMonoidAlgebra.prod_single _ _ _
  simp_rw [term, coeff_monomial]
  symm
  apply sum_bij_ne_zero (fun (e : Equiv.Perm ι) _ _ => (e : ι → ι))
  · simp
  · intro a _ _ b _ _ h
    exact Equiv.ext (congrFun h)
  · intro f _ hf
    split_ifs at hf with he
    · have hb := bijective_of_degree he
      exact ⟨Equiv.ofBijective f hb, mem_univ _, hf, rfl⟩
    · contradiction
  · intro e _ _
    simp [degree_perm]

/-- Quotient by the annihilator of the squarefree top coefficient pairing. -/
private noncomputable def invisible (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Ideal (MvPolynomial ι F) where
  carrier := {p | ∀ q, (p*q).coeff (degreeVector id) = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb q; simp [add_mul, ha q, hb q]
  smul_mem' := by
    intro a b hb q
    simpa only [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hb (a*q)

private abbrev Q (ι : Type*) [Fintype ι] [DecidableEq ι] := MvPolynomial ι F ⧸ invisible ι

private noncomputable abbrev proj := Ideal.Quotient.mk (invisible ι)
private noncomputable abbrev varQ (i : ι) : Q ι := proj (X i)

private lemma square_zero (i : ι) : (varQ i)^2 = 0 := by
  rw [varQ, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  intro q
  rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right]
  intro h
  have := h i
  simp [degree_id] at this

private theorem permanent_zero_of_product (M : Matrix ι ι F)
    (h : ∏ j, proj (column M j) = 0) : M.permanent = 0 := by
  rw [← map_prod, Ideal.Quotient.eq_zero_iff_mem] at h
  rw [← coeff_columns]
  simpa using h 1

abbrev Vertex (m : ℕ) := Fin m × Fin 3

/-- All entries are one off the diagonal blocks. In each diagonal block only
the first two diagonal entries are one. -/
def witness (m : ℕ) : Matrix (Vertex m) (Vertex m) F := fun i j =>
  if i.1 = j.1 then (if i.2 = j.2 ∧ i.2 ≠ 2 then 1 else 0) else 1

private lemma witness_symm {m} (i j : Vertex m) : witness m i j = witness m j i := by
  unfold witness
  split_ifs <;> grind

/-- The same three column formulas apply both to kernel vectors and to
the images of the variables in the squarefree quotient. -/
private lemma forms {m} {R : Type*} [CommRing R] (φ : F →+* R) (x : Vertex m → R)
    (b : Fin m) (t : Fin 3) :
    ∑ i, φ (witness m i (b,t)) * x i =
    (∑ i, x i) - (∑ s : Fin 3, x (b,s)) + (if t = 2 then 0 else x (b,t)) := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun i => x i)]
  rw [← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ (fun a => ∑ s, x (a,s)) (mem_univ b)]
  have outer : ∀ a ∈ (univ : Finset (Fin m)).erase b, ∀ s : Fin 3,
      φ (witness m (a,s) (b,t)) * x (a,s) = x (a,s) := by
    intro a ha s
    simp [witness, ne_of_mem_erase ha]
  simp_rw [sum_congr rfl (fun a ha => sum_congr rfl (fun s _ => outer a ha s))]
  have localSum : (∑ s : Fin 3, φ (witness m (b,s) (b,t)) * x (b,s)) =
      (if t = 2 then 0 else x (b,t)) := by
    fin_cases t <;> simp [Fin.sum_univ_three, witness]
  rw [localSum]
  ring

private theorem det_ne_zero {m} (hm : 3 ∣ m) : (witness m).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let S := ∑ i, v i
  have eqn (b : Fin m) (t : Fin 3) :
      S - (∑ s : Fin 3, v (b,s)) + (if t = 2 then 0 else v (b,t)) = 0 := by
    have hh := congrFun hz (b,t)
    change (∑ i, witness m (b,t) i * v i) = 0 at hh
    unfold S
    rw [← forms (RingHom.id F) v b t]
    simpa only [RingHom.id_apply] using
      (show (∑ i, witness m i (b,t) * v i) = 0 by simpa only [witness_symm (b,t)] using hh)
  have blockSum (b : Fin m) : ∑ s : Fin 3, v (b,s) = S := by
    have h2 := eqn b 2
    exact (sub_eq_zero.mp (by simpa using h2)).symm
  have hS : S = 0 := by
    change (∑ i, v i) = 0
    rw [Fintype.sum_prod_type]
    simp [blockSum, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff m 3).mpr hm]
  apply hv
  funext ⟨b,t⟩
  have each (s : Fin 3) (hs : s ≠ 2) : v (b,s) = 0 := by
    simpa [blockSum, hs] using eqn b s
  fin_cases t
  · exact each 0 (by decide)
  · exact each 1 (by decide)
  · simpa [Fin.sum_univ_three, each 0 (by decide), each 1 (by decide), hS] using blockSum b

private noncomputable def total (m : ℕ) : Q (Vertex m) := ∑ i, varQ i

private lemma total_cube (m : ℕ) : total m ^ 3 = 0 := by
  unfold total varQ
  rw [← map_sum, ← map_pow, sum_pow_char, map_sum]
  apply sum_eq_zero
  intro i _
  rw [map_pow]
  change varQ i ^ (2+1) = 0
  rw [pow_succ, square_zero, zero_mul]

private lemma column_form {m} (b : Fin m) (t : Fin 3) :
    proj (column (witness m) (b,t)) =
      total m - (∑ s : Fin 3, varQ (b,s)) + (if t = 2 then 0 else varQ (b,t)) := by
  simpa only [column, total, map_sum, map_mul, RingHom.comp_apply] using
    forms (proj.comp (C : F →+* MvPolynomial (Vertex m) F)) varQ b t

private lemma block_divisible {m} (b : Fin m) :
    total m ∣ ∏ t : Fin 3, proj (column (witness m) (b,t)) := by
  let a := varQ (b, (0 : Fin 3))
  let c := varQ (b, (1 : Fin 3))
  let d := varQ (b, (2 : Fin 3))
  let L := total m
  have ha : a^2 = 0 := square_zero _
  have hc : c^2 = 0 := square_zero _
  have hd : d^2 = 0 := square_zero _
  have hd3 : d^3 = 0 := by rw [pow_succ, hd, zero_mul]
  have h3 : (3 : Q (Vertex m)) = 0 := by
    have hF : (3 : F) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congrArg (proj.comp (C : F →+* MvPolynomial (Vertex m) F)) hF
  simp only [Fin.prod_univ_three, column_form, Fin.sum_univ_three]
  change L ∣ (L - (a+c+d) + (if (0 : Fin 3) = 2 then 0 else a)) *
    (L - (a+c+d) + (if (1 : Fin 3) = 2 then 0 else c)) *
    (L - (a+c+d) + (if (2 : Fin 3) = 2 then 0 else d))
  norm_num
  refine ⟨L^2 - L*((c+d)+(a+d)+(a+c+d)) +
    (c+d)*(a+d) + (c+d)*(a+c+d) + (a+d)*(a+c+d), ?_⟩
  ring_nf
  simp [ha, hc, hd, hd3, h3]

/-- Even replacing an entire column leaves the permanent zero. Three unaffected
blocks suffice because each contributes the total linear form as a factor. -/
private theorem column_edit_zero {m} (hm : 4 ≤ m) (j : Vertex m)
    (N : Matrix (Vertex m) (Vertex m) F)
    (hN : ∀ i k, k ≠ j → N i k = witness m i k) : N.permanent = 0 := by
  apply permanent_zero_of_product
  rw [Fintype.prod_prod_type]
  let f (b : Fin m) := ∏ t : Fin 3, proj (column N (b,t))
  let bs := (univ : Finset (Fin m)).erase j.1
  have hd (b) (hb : b ∈ bs) : total m ∣ f b := by
    have hbj : b ≠ j.1 := ne_of_mem_erase hb
    have same (t : Fin 3) : column N (b,t) = column (witness m) (b,t) := by
      unfold column
      exact sum_congr rfl fun i _ => by rw [hN i _ (fun h => hbj (congrArg Prod.fst h))]
    simpa only [f, same] using block_divisible b
  have d := prod_dvd_prod_of_dvd (fun _ => total m) f hd
  have cube : (total m)^3 ∣ (total m)^bs.card :=
    pow_dvd_pow _ (by simpa [bs] using (show 3 ≤ m - 1 by omega))
  have z : ∏ b ∈ bs, f b = 0 := by
    have h := cube.trans (by simpa only [prod_const] using d : (total m)^bs.card ∣ ∏ b ∈ bs, f b)
    simpa [total_cube] using h
  change ∏ b, f b = 0
  rw [← mul_prod_erase _ _ (mem_univ j.1)]
  exact mul_eq_zero_of_right _ z

/-- Degree on the row side of a binary biadjacency matrix. -/
def rowDegree {m} (M : Matrix (Vertex m) (Vertex m) F) (i : Vertex m) : ℕ :=
  (univ.filter fun j => M i j = 1).card

private lemma degree_bound {m} (i : Vertex m) : 3*m - 3 ≤ rowDegree (witness m) i := by
  let other := ((univ : Finset (Fin m)).erase i.1) ×ˢ (univ : Finset (Fin 3))
  have hs : other ⊆ univ.filter (fun j => witness m i j = 1) := by
    intro j hj
    have hne := ne_of_mem_erase (mem_product.mp hj).1
    simp [witness, Ne.symm hne]
  have h := card_le_card hs
  change 3*m-3 ≤ _
  have hc : other.card = (m-1)*3 := by simp [other]
  apply le_trans _ h
  rw [hc]
  omega

/-- The lower bound is attained at the last row of every diagonal block,
and symmetry gives the same equality for the corresponding column. -/
theorem degree_at_last {m} (b : Fin m) :
    rowDegree (witness m) (b,2) = 3*m-3 ∧
    rowDegree (witness m).transpose (b,2) = 3*m-3 := by
  have hset : univ.filter (fun j => witness m (b,2) j = 1) =
      (univ.erase b) ×ˢ (univ : Finset (Fin 3)) := by
    ext j
    by_cases h : b = j.1 <;> simp [witness, h, Ne.symm, eq_comm]
  have row : rowDegree (witness m) (b,2) = 3*m-3 := by
    unfold rowDegree
    rw [hset]
    simp
    omega
  have ht : (witness m).transpose = witness m := Matrix.ext fun a c => witness_symm c a
  exact ⟨row, ht.symm ▸ row⟩

/-- Replace a specified entry by an arbitrary residue, including either binary value. -/
def edit {m} (M : Matrix (Vertex m) (Vertex m) F) (r c : Vertex m) (a : F) :
    Matrix (Vertex m) (Vertex m) F := fun i j => if i = r ∧ j = c then a else M i j

/-- For every multiple of three m ≥ 6, the square binary matrix of order 3m has
minimum degree at least 3m−3 on both sides, nonzero determinant in F₃, and
zero permanent before and after every single-entry edit. -/
theorem dense_counterexample (m : ℕ) (hm : 6 ≤ m) (h3 : 3 ∣ m) :
    Fintype.card (Vertex m) = 3*m ∧
    (∀ i j, witness m i j = 0 ∨ witness m i j = 1) ∧
    (∀ i, 3*m-3 ≤ rowDegree (witness m) i ∧
      3*m-3 ≤ rowDegree (witness m).transpose i) ∧
    (witness m).det ≠ 0 ∧ (witness m).permanent = 0 ∧
    ∀ r c a, (edit (witness m) r c a).permanent = 0 := by
  refine ⟨by simp [Vertex, Nat.mul_comm], ?_, ?_, det_ne_zero h3, ?_, ?_⟩
  · intro i j
    unfold witness
    split_ifs <;> simp
  · intro i
    have ht : (witness m).transpose = witness m := Matrix.ext fun a b => witness_symm b a
    rw [ht]
    exact ⟨degree_bound i, degree_bound i⟩
  · exact column_edit_zero (by omega) (⟨0, by omega⟩,0) _ (by simp)
  · intro r c a
    exact column_edit_zero (by omega) c _ fun i j hj => by simp [edit, hj]

/-- Counterexamples above any prescribed order for every fixed nonvacuous
positive density margin. Both sides satisfy the strict inequality of Q25. -/
theorem arbitrarily_dense_counterexamples (ε : ℝ) (_hpos : 0 < ε) (hε : ε < 1/2) (N : ℕ) :
    ∃ m : ℕ, N < Fintype.card (Vertex m) ∧
      (∀ i j, witness m i j = 0 ∨ witness m i j = 1) ∧
      (∀ i, (1/2 + ε) * Fintype.card (Vertex m) < rowDegree (witness m) i ∧
        (1/2 + ε) * Fintype.card (Vertex m) < rowDegree (witness m).transpose i) ∧
      (witness m).det ≠ 0 ∧ (witness m).permanent = 0 ∧
      ∀ r c a, (edit (witness m) r c a).permanent = 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / (1/2-ε))
  let m := 6*(N+k+1)
  have hm : 6 ≤ m := by dsimp [m]; omega
  obtain ⟨hn, binary, deg, det, per, edits⟩ :=
    dense_counterexample m hm (dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _)
  refine ⟨m, by rw [hn]; dsimp [m]; omega, binary, ?_, det, per, edits⟩
  have hkn : k ≤ 3*m := by dsimp [m]; omega
  have hs := (div_lt_iff₀ (by linarith : 0 < 1/2-ε)).mp
    (lt_of_lt_of_le hk (show (k : ℝ) ≤ ((3*m : ℕ) : ℝ) by exact_mod_cast hkn))
  have hn3 : 3 ≤ 3*m := by omega
  intro i
  have bound (d : ℕ) (hd : 3*m-3 ≤ d) :
      (1/2+ε) * Fintype.card (Vertex m) < d := by
    have hd' : ((3*m-3 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd
    rw [Nat.cast_sub hn3] at hd'
    rw [hn]
    norm_num only [Nat.cast_ofNat] at hd'
    linarith only [hd', hs]
  exact ⟨bound _ (deg i).1, bound _ (deg i).2⟩

#print axioms degree_at_last
#print axioms dense_counterexample
#print axioms arbitrarily_dense_counterexamples

end KiwiLean.Wave10_4
