import KiwiLean.P5d.MeshTrial

/-! Amplification before choosing any descendant. Every candidate
parent is tested on its own deterministic trial subintervals. -/
namespace KiwiLean.P5d.Tree
open Finset MeasureTheory ProbabilityTheory
noncomputable section

variable {d Q T N K i j : ℕ} {f : WalkPath d} {G : Set (WalkPath d)}

theorem Apart.lift (hQ : 0 < Q) (b : Fin Q) (hi : i < N) (hj : j < N)
    (h : Apart (segment hQ b f) N i j) :
    Apart f (Q*N) (N*b.val+i) (N*b.val+j) := by
  refine ⟨by have := h.1; omega,?_⟩
  intro x hx y hy
  have hn := (Nat.zero_le _).trans_lt hi
  obtain ⟨u,hu,rfl⟩ := cell_zoom hQ hn b hi hx
  obtain ⟨v,hv,rfl⟩ := cell_zoom hQ hn b hj hy
  intro r
  have hh := h.2 u hu v hv r
  change Real.sqrt Q * (f (blockTime hQ b u) r - f (blockTime hQ b 0) r) + margin N <
    Real.sqrt Q * (f (blockTime hQ b v) r - f (blockTime hQ b 0) r) at hh
  have he : Real.sqrt Q * margin (Q*N) = margin N := by
    unfold margin
    rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
    field_simp
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < Real.sqrt Q)).mp
  linarith only [hh,he]

def addr (b : Fin Q) (i : Fin T) : Fin (Q*T) :=
  ⟨T*b.val+i.val,child_bound b.isLt i.isLt⟩

theorem addr_injective (b : Fin Q) : Function.Injective (addr (T := T) b) :=
  fun _ _ he ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

def failed (h : 0 < Q*T) (G : Set (WalkPath d)) (b : Fin Q) :=
  ⋂ i : Fin T, segment h (addr b i) ⁻¹' Gᶜ

theorem split_of_success (h : 0 < Q*T) (hg : ∀ g ∈ G, Good g N K)
    (hf : f ∉ ⋃ b, failed h G b) : Split f Q (T*N) K := by
  intro l hl
  let b : Fin Q := ⟨l,hl⟩
  have he : ∃ i : Fin T, segment h (addr b i) f ∈ G := by
    by_contra! hh
    exact hf (Set.mem_iUnion.mpr ⟨b,Set.mem_iInter.mpr hh⟩)
  obtain ⟨i,hi⟩ := he
  obtain ⟨t,ht,ha⟩ := hg _ hi
  refine ⟨fun j ↦ N*i.val+t j,fun j hj ↦ child_bound i.isLt (ht j hj),?_⟩
  intro j r hjr hr
  have he' (u : ℕ) : N*(addr b i).val+u = T*N*l+(N*i.val+u) := by
    change N*(T*l+i.val)+u = _
    ring
  have hh := (ha j r hjr hr).lift h (addr b i) (ht j (hjr.trans hr)) (ht r hr)
  rwa [Nat.mul_assoc Q T N,he',he'] at hh

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem failed_prob (hB : BrownianMesh X P B) (h : 0 < Q*T) (b : Fin Q)
    (hg : MeasurableSet G) :
    (B : Measure (WalkPath d)).real (failed h G b) =
      (1-(B : Measure (WalkPath d)).real G)^T := by
  let μ := (B : Measure (WalkPath d))
  have hi : iIndepFun (segment (d := d) h) μ := by
    have he : (fun i : Fin (Q*T) ↦ fun f : WalkPath d ↦ segmentWord h f i.val) = segment h := by
      funext i f
      exact segmentWord_val h f i.isLt
    rw [← he]
    exact (hB.wordIID h).independent
  have hj := hi.precomp (addr_injective (T := T) b)
  have he := hj.measure_inter_preimage_eq_mul univ (sets := fun _ ↦ Gᶜ)
    (fun _ _ ↦ hg.compl)
  have hl (i : Fin T) : μ (segment h (addr b i) ⁻¹' Gᶜ) = μ Gᶜ :=
    (Measure.map_apply (segment_measurable h _) hg.compl).symm.trans
      (congrArg (fun ν : Measure (WalkPath d) ↦ ν Gᶜ) (hB.segment_map h _))
  simp only [mem_univ,Set.iInter_true,hl,prod_const,card_univ,Fintype.card_fin] at he
  change (μ (failed h G b)).toReal = (1-μ.real G)^T
  rw [failed,he,ENNReal.toReal_pow,← probReal_compl_eq_one_sub hg]
  rfl

theorem failures_bound (hB : BrownianMesh X P B) (h : 0 < Q*T)
    (hg : MeasurableSet G) (hp : 1/16 ≤ (B : Measure (WalkPath d)).real G) :
    (B : Measure (WalkPath d)).real (⋃ b, failed h G b) ≤ Q*(15/16:ℝ)^T := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _b : Fin Q, (15/16:ℝ)^T := by
      refine sum_le_sum (fun b _ ↦ ?_)
      rw [failed_prob hB h b hg]
      exact pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one) (by linarith only [hp]) T
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms split_of_success
#print axioms failures_bound
end
end KiwiLean.P5d.Tree
