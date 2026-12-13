import KiwiLean.P5e.ConeConcat

/-! A genuinely open translated-cone condition on the joint grid.
One coarse oscillation estimate applies to all candidate blocks. -/
namespace KiwiLean.P5e.KOrder
open Finset MeasureTheory KiwiLean.P5d KiwiLean.P5e.Squash
noncomputable section

variable {d m R L : ℕ} {a : ℝ} {x : ℕ → VectorD d} {K : Set (VectorD d)} {v : VectorD d}

def gridGap (K : Set (VectorD d)) (v : VectorD d) (m R : ℕ) (g : ℝ) : Set (Fin (m+2) → VectorD d) :=
  {z | R ≤ chainLength (Buffer K v g) (m+1) (extendWord z)}

theorem gridGap_open (K : Set (VectorD d)) (v : VectorD d) (m R : ℕ) (g : ℝ) : IsOpen (gridGap K v m R g) := by
  let W := Fin (m+2) → VectorD d
  let U := (range (m+1)).powerset.filter (fun s ↦ R ≤ s.card)
  have he : gridGap K v m R g = ⋃ s ∈ U, {z : W | Chain (Buffer K v g) (extendWord z) s} := by
    ext z
    constructor
    · intro hr
      obtain ⟨s,hs,hc,he⟩ := chain_attained (Buffer K v g) (m+1) (extendWord z)
      exact Set.mem_iUnion₂.mpr ⟨s,mem_filter.mpr ⟨mem_powerset.mpr hs,
        (show R ≤ chainLength (Buffer K v g) (m+1) (extendWord z) from hr).trans_eq he.symm⟩,hc⟩
    · intro hz
      obtain ⟨s,hs,hc⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨hu,hr⟩ := mem_filter.mp hs
      exact hr.trans (le_optimum (mem_powerset.mp hu) hc)
  rw [he]
  refine isOpen_iUnion (fun s ↦ isOpen_iUnion (fun hs ↦ ?_))
  have hh (i : ↥s) : Continuous (fun z : W ↦ extendWord z i.val) := by
    have hi : i.val < m+1 := mem_range.mp ((mem_powerset.mp (mem_filter.mp hs).1) i.property)
    simp only [extendWord,dite_eq_left (show i.val < m+2 by omega)]
    exact continuous_apply _
  have hc : {z : W | Chain (Buffer K v g) (extendWord z) s} =
      {z : W | ∀ i j : ↥s, i.val < j.val →
        Buffer K v g (extendWord z i.val) (extendWord z j.val)} := by
    ext z
    simp only [Chain,Set.mem_ofPred_eq,Subtype.forall]
  rw [hc]
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro _
  exact isOpen_interior.preimage (((hh j).sub (hh i)).sub continuous_const)

theorem starts (hk : Pointed K) (hL : 0 < L)
    (hg : meshSample m (polygonal ((m+1)*L) x) ∈ gridGap K v m R (14*a)) :
    R ≤ chainLength (Buffer K v (2*(Real.sqrt ((m+1)*L:ℕ)*(7*a)))) (m+1)
      (fun b ↦ walk x (L*b)) := by
  let z := meshSample m (polygonal ((m+1)*L) x)
  obtain ⟨s,hs,hc,he⟩ := chain_attained (Buffer K v (14*a)) (m+1) (extendWord z)
  have hR : R ≤ s.card :=
    (show R ≤ chainLength (Buffer K v (14*a)) (m+1) (extendWord z) from hg).trans_eq he.symm
  have hz (i : ℕ) (hi : i ∈ s) :
      extendWord z i = (Real.sqrt ((m+1)*L:ℕ))⁻¹ • walk x (L*i) := by
    have hi' := mem_range.mp (hs hi)
    unfold extendWord z
    rw [dite_eq_left (show i < m+2 by omega),meshSample_walk]
  refine hR.trans (le_optimum (P := Chain (Buffer K v (2*(Real.sqrt ((m+1)*L:ℕ)*(7*a))))
    (fun b ↦ walk x (L*b))) hs ?_)
  intro i hi j hj hij
  have h := hc i hi j hj hij
  rw [hz i hi,hz j hj] at h
  let c := Real.sqrt ((m+1)*L:ℕ)
  have hc' : 0 < c := by unfold c; positivity
  change Buffer K v (14*a) (c⁻¹ • walk x (L*i)) (c⁻¹ • walk x (L*j)) at h
  have hh := Buffer.scale h hk hc'
  rw [smul_inv_smul₀ hc'.ne',smul_inv_smul₀ hc'.ne',
    show c*(14*a) = 2*(c*(7*a)) by ring] at hh
  exact hh

theorem of_mesh (hk : Pointed K) (hL : 0 < L) (ha : 0 < a)
    (hg : meshSample m (polygonal ((m+1)*L) x) ∈ gridGap K v m R (14*a))
    (hb : polygonal ((m+1)*L) x ∉ badMesh m (6*a)) :
    Blocks K v (m+1) L R (Real.sqrt ((m+1)*L:ℕ)*(7*a)) x := by
  refine ⟨starts hk hL hg,?_⟩
  intro b hbn i hi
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
  exact hv.trans_lt (mul_lt_mul_of_pos_left (by linarith only [ha]) (by positivity))

#print axioms gridGap_open
#print axioms of_mesh
end
end KiwiLean.P5e.KOrder