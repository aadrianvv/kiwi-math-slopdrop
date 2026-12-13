import KiwiLean.P5d.Concatenate
import KiwiLean.P5d.BrownianMesh

/-! Strict gap events are open in the joint grid. A simultaneous
modulus bound converts the event into a separated chain of blocks. -/
namespace KiwiLean.P5d
open Finset MeasureTheory
noncomputable section

variable {d m R L : ℕ} {a : ℝ} {x : ℕ → VectorD d}

def meshGap (m R : ℕ) (g : ℝ) : Set (Fin (m+2) → VectorD d) :=
  {z | R ≤ chainLength (GapStep g) (m+1) (extendWord z)}

theorem meshGap_open (m R : ℕ) (g : ℝ) : IsOpen (meshGap (d := d) m R g) := by
  let W := Fin (m+2) → VectorD d
  let U := (range (m+1)).powerset.filter (fun s ↦ R ≤ s.card)
  have he : meshGap (d := d) m R g = ⋃ s ∈ U, {z : W | Chain (GapStep g) (extendWord z) s} := by
    ext z
    constructor
    · intro hr
      obtain ⟨s,hs,hc,he⟩ := chain_attained (GapStep g) (m+1) (extendWord z)
      exact Set.mem_iUnion₂.mpr ⟨s,mem_filter.mpr ⟨mem_powerset.mpr hs,
        (show R ≤ chainLength (GapStep g) (m+1) (extendWord z) from hr).trans_eq he.symm⟩,hc⟩
    · intro hz
      obtain ⟨s,hs,hc⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨hu,hr⟩ := mem_filter.mp hs
      exact hr.trans (le_optimum (mem_powerset.mp hu) hc)
  rw [he]
  refine isOpen_iUnion (fun s ↦ isOpen_iUnion (fun hs ↦ ?_))
  have hh (i : ↥s) (r : Fin d) : Continuous (fun z : W ↦ extendWord z i.val r) := by
    have hi : i.val < m+1 := mem_range.mp ((mem_powerset.mp (mem_filter.mp hs).1) i.property)
    simp only [extendWord,dite_eq_left (show i.val < m+2 by omega)]
    exact (continuous_apply r).comp (continuous_apply _)
  have hc : {z : W | Chain (GapStep g) (extendWord z) s} =
      {z : W | ∀ i j : ↥s, i.val < j.val → ∀ r,
        extendWord z i.val r + g < extendWord z j.val r} := by
    ext z
    simp only [Chain,GapStep,Set.mem_ofPred_eq,Subtype.forall]
  rw [hc]
  simp only [Set.ofPred_forall]
  iterate 4 (apply isOpen_iInter_of_finite; intro)
  exact isOpen_lt ((hh _ _).add continuous_const) (hh _ _)

theorem gap_at_starts (hL : 0 < L)
    (hg : meshSample m (polygonal ((m+1)*L) x) ∈ meshGap m R (14*a)) :
    R ≤ chainLength (GapStep (2*(Real.sqrt ((m+1)*L:ℕ)*(7*a)))) (m+1)
      (fun b ↦ walk x (L*b)) := by
  let z := meshSample m (polygonal ((m+1)*L) x)
  obtain ⟨s,hs,hc,he⟩ := chain_attained (GapStep (14*a)) (m+1) (extendWord z)
  have hR : R ≤ s.card :=
    (show R ≤ chainLength (GapStep (14*a)) (m+1) (extendWord z) from hg).trans_eq he.symm
  have hz (i : ℕ) (hi : i ∈ s) :
      extendWord z i = (Real.sqrt ((m+1)*L:ℕ))⁻¹ • walk x (L*i) := by
    have hi' := mem_range.mp (hs hi)
    unfold extendWord z
    rw [dite_eq_left (show i < m+2 by omega),meshSample_walk]
  refine hR.trans (le_optimum (P := Chain (GapStep (2*(Real.sqrt ((m+1)*L:ℕ)*(7*a))))
    (fun b ↦ walk x (L*b))) hs ?_)
  intro i hi j hj hij r
  have h := hc i hi j hj hij r
  rw [hz i hi,hz j hj] at h
  let c := Real.sqrt ((m+1)*L:ℕ)
  have hc' : 0 < c := by unfold c; positivity
  change c⁻¹ * walk x (L*i) r + 14*a < c⁻¹ * walk x (L*j) r at h
  have hh := mul_lt_mul_of_pos_left h hc'
  rw [mul_add,mul_inv_cancel_left₀ hc'.ne',mul_inv_cancel_left₀ hc'.ne'] at hh
  change walk x (L*i) r + 2*(c*(7*a)) < walk x (L*j) r
  linarith only [hh]

theorem separated_of_mesh (hL : 0 < L) (ha : 0 < a)
    (hg : meshSample m (polygonal ((m+1)*L) x) ∈ meshGap m R (14*a))
    (hb : polygonal ((m+1)*L) x ∉ badMesh m (6*a)) :
    Separated (m+1) L R (Real.sqrt ((m+1)*L:ℕ)*(7*a)) x := by
  refine ⟨gap_at_starts hL hg,?_⟩
  intro b hbn i hi r
  let n := (m+1)*L
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hl : L*b+i < n := by
    have he := Nat.mul_le_mul_left L (show b+1 ≤ m+1 from hbn)
    rw [Nat.mul_succ,Nat.mul_comm L (m+1)] at he
    unfold n
    omega
  obtain ⟨s,hs,hs'⟩ := polygonal_samples n x (L*b+i) hl
  obtain ⟨t,ht,ht'⟩ := polygonal_samples n x (L*b) ((Nat.le_add_right _ _).trans_lt hl)
  have hd : dist s t ≤ 1/((m:ℝ)+1) := by
    change dist (s:ℝ) (t:ℝ) ≤ _
    rw [Real.dist_eq]
    apply le_of_mul_le_mul_left _ hn
    rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn,mul_sub,hs,ht,Nat.cast_add,
      add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]
    have he : (n:ℝ) * (1/((m:ℝ)+1)) = L := by
      unfold n
      push_cast
      field_simp
    rw [he]
    exact Nat.cast_le.mpr hi.le
  have hu : dist (polygonal n x s) (polygonal n x t) ≤ 6*a :=
    le_of_not_gt (fun h ↦ hb ⟨s,t,hd,h⟩)
  rw [hs',ht',normalized_dist] at hu
  have hv := (inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt n)).mp hu
  have hh : dist (walk x (L*b+i) r) (walk x (L*b) r) ≤ Real.sqrt n * (6*a) :=
    (dist_le_pi_dist _ _ r).trans hv
  rw [Real.dist_eq] at hh
  exact hh.trans_lt (mul_lt_mul_of_pos_left (by linarith only [ha]) (by positivity))

#print axioms meshGap_open
#print axioms separated_of_mesh
end
end KiwiLean.P5d
