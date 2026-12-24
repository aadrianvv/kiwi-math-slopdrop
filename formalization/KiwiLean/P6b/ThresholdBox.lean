import KiwiLean.P6b.Transversal
import KiwiLean.P6a.PartitionMass

/-! P6b §1, deterministic part: a feasible vector has one threshold
per part, with a simplex constraint and a short exceptional record.
Ties are handled by counting strict exceedances. -/
namespace KiwiLean.P6b
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

variable {V I : Type}

/-- The (t+1)st largest value; the two cardinal statements differ at ties. -/
theorem threshold_vertex (A : Finset V) (x : V → ℝ) (t : ℕ) (ht : t < A.card) :
    ∃ u ∈ A, t < (A.filter (fun v ↦ x u ≤ x v)).card ∧
      (A.filter (fun v ↦ x u < x v)).card ≤ t := by
  let B := A.filter (fun u ↦ t < (A.filter (fun v ↦ x u ≤ x v)).card)
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image A x (card_pos.mp (by omega))
  have hvB : v ∈ B := by
    refine mem_filter.mpr ⟨hv,?_⟩
    rwa [Finset.filter_true_of_mem hmin]
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image B x ⟨v,hvB⟩
  refine ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
  let L := A.filter (fun w ↦ x u < x w)
  by_contra hn
  have hh : t < L.card := lt_of_not_ge hn
  obtain ⟨w,hw,hlo⟩ := Finset.exists_min_image L x (card_pos.mp (by omega))
  have hsub : L ⊆ A.filter (fun y ↦ x w ≤ x y) :=
    fun y hy ↦ mem_filter.mpr ⟨(mem_filter.mp hy).1,hlo _ hy⟩
  have hwB : w ∈ B := mem_filter.mpr ⟨(mem_filter.mp hw).1,hh.trans_le (card_le_card hsub)⟩
  exact (mem_filter.mp hw).2.not_ge (hmax _ hwB)

/-- A clique through one representative of every selected part enforces
the simplex inequality for lower thresholds on these representatives. -/
theorem clique_threshold_sum [DecidableEq V] (G : SimpleGraph V) (c : V → I)
    (S : Finset I) (f : I → V) (x : V → ℝ) (z : I → ℝ)
    (hcol : ∀ i ∈ S, c (f i) = i) (hcl : G.IsClique (↑(S.image f) : Set V))
    (hx : Feasible G x) (hz : ∀ i ∈ S, z i ≤ x (f i)) :
    ∑ i ∈ S, z i ≤ 1 := by
  have hi : Set.InjOn f (↑S : Set I) := by
    intro i hi j hj he
    exact (hcol i hi).symm.trans ((congrArg c he).trans (hcol j hj))
  have h := hx (S.image f) hcl
  rw [Finset.sum_image hi] at h
  exact (Finset.sum_le_sum hz).trans h

variable [Fintype V]

def colorPart (c : V → I) (i : I) := univ.filter (fun v ↦ c v = i)

/-- Direct conversion from the two types of output of P6a.graph_stability. -/
theorem enough_from_partMass [Nonempty V] [Fintype I] (G : SimpleGraph V)
    (c : V → I) {δ : ℝ} (hd : 0 ≤ δ)
    (h : (mismatch G.Adj (fun x y ↦ c x ≠ c y):ℝ) ≤ δ^2 * (Fintype.card V:ℝ)^2)
    (hp : ∀ i, (Fintype.card I:ℝ)*δ < partMass c i) (i : I) :
    Fintype.card I * editRadius G c < (colorPart c i).card := by
  have hh : (Fintype.card I:ℝ)*δ*Fintype.card V < (colorPart c i).card :=
    (lt_div_iff₀ (by positivity : 0 < (Fintype.card V:ℝ))).mp (hp i)
  rw [mul_assoc] at hh
  have hb := mul_le_mul_of_nonneg_left (radius_le_of_mismatch G c hd h)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  exact_mod_cast hb.trans_lt hh

variable [DecidableEq V] [Nonempty V] [Fintype I]

/-- With Δ = floor(sqrt(mismatch)) take rank (k−1)Δ+1 after trimming.
No asymptotic notation or distinct-label hypothesis is needed. -/
theorem threshold_box (G : SimpleGraph V) (c : V → I)
    (hsize : ∀ i, Fintype.card I * editRadius G c < (colorPart c i).card)
    (x : V → ℝ) (hx : Feasible G x) (hx₀ : ∀ v, 0 ≤ x v) :
    ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ 1 ∧
      ∃ R : Finset V, R.card ≤ editRadius G c +
        Fintype.card I * ((Fintype.card I-1)*editRadius G c) ∧
        ∀ v ∉ R, x v ≤ z (c v) := by
  let D := editRadius G c
  let E := crossBad G c D
  let B (i : I) := colorPart c i \ E
  let t := (Fintype.card I-1)*D
  have hE : E.card ≤ D := trim_crossBad G c
  have hB (i : I) : t < (B i).card := by
    have hp : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    have he : Fintype.card I * D = t + D := by
      dsimp only [t]
      rw [← Nat.succ_mul,show (Fintype.card I-1).succ = Fintype.card I by omega]
    have h₁ : (colorPart c i).card ≤ (B i).card + E.card := Finset.card_le_card_sdiff_add_card
    have h₂ : Fintype.card I * D < (colorPart c i).card := hsize i
    omega
  choose u hu hhi hlo using (fun i ↦ threshold_vertex (B i) x t (hB i))
  let z (i : I) := x (u i)
  let A (i : I) := (B i).filter (fun v ↦ z i ≤ x v)
  let L (i : I) := (B i).filter (fun v ↦ z i < x v)
  have hc (i : I) (v : V) (hv : v ∈ A i) : c v = i :=
    (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).2
  have hd (i : I) (v : V) (hv : v ∈ A i) : (crossMiss G c v).card ≤ D :=
    le_of_not_gt (fun h ↦ (mem_sdiff.mp (mem_filter.mp hv).1).2 (mem_crossBad.mpr h))
  obtain ⟨f,hf,hcl⟩ := greedy_transversal G c univ A D
    (fun i _ ↦ hc i) (fun i _ ↦ hd i) (fun i _ ↦ by rw [card_univ]; exact hhi i)
  have hsum : ∑ i, z i ≤ 1 := clique_threshold_sum G c univ f x z
    (fun i hi ↦ hc i _ (hf i hi)) hcl hx (fun i hi ↦ (mem_filter.mp (hf i hi)).2)
  refine ⟨z,fun i ↦ hx₀ (u i),hsum,E ∪ univ.biUnion L,?_,?_⟩
  · have hb := card_biUnion_le_card_mul (univ : Finset I) L t (fun i _ ↦ hlo i)
    rw [card_univ] at hb
    exact (card_union_le _ _).trans (add_le_add hE hb)
  · intro v hv
    have hvB : v ∈ B (c v) :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,fun h ↦ hv (mem_union_left _ h)⟩
    apply le_of_not_gt
    intro h
    exact hv (mem_union_right _ (mem_biUnion.mpr
      ⟨c v,mem_univ _,mem_filter.mpr ⟨hvB,h⟩⟩))

/-- The box record can use integer upper endpoints on the n-mesh, with
at most k additional units of total budget. -/
theorem rounded_threshold_box (G : SimpleGraph V) (c : V → I)
    (hsize : ∀ i, Fintype.card I * editRadius G c < (colorPart c i).card)
    (x : V → ℝ) (hx : Feasible G x) (hx₀ : ∀ v, 0 ≤ x v) :
    ∃ b : I → ℕ, (∀ i, b i ≤ Fintype.card V) ∧
      (∑ i, b i) ≤ Fintype.card V + Fintype.card I ∧
      ∃ R : Finset V, R.card ≤ editRadius G c +
        Fintype.card I * ((Fintype.card I-1)*editRadius G c) ∧
        ∀ v ∉ R, (Fintype.card V:ℝ) * x v ≤ b (c v) := by
  obtain ⟨z,hz,hsum,R,hR,hcover⟩ := threshold_box G c hsize x hx hx₀
  let n := Fintype.card V
  let b (i : I) := ⌈(n:ℝ)*z i⌉₊
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨b,?_,?_,R,hR,?_⟩
  · intro i
    have hi : z i ≤ 1 := (Finset.single_le_sum (f := z) (fun j _ ↦ hz j) (mem_univ i)).trans hsum
    exact Nat.ceil_le.mpr (mul_le_of_le_one_right hn hi)
  · have hc (i : I) : (b i:ℝ) ≤ (n:ℝ)*z i+1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hn (hz i))).le
    have hh := Finset.sum_le_sum (s := univ) (fun i _ ↦ hc i)
    rw [← Nat.cast_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
    have he : ((∑ i, b i : ℕ):ℝ) ≤ (n:ℝ) + Fintype.card I :=
      hh.trans (add_le_add (mul_le_of_le_one_right hn hsum) le_rfl)
    exact_mod_cast he
  · intro v hv
    exact (mul_le_mul_of_nonneg_left (hcover v hv) hn).trans (Nat.le_ceil _)

#print axioms threshold_box
#print axioms rounded_threshold_box
end
end KiwiLean.P6b
