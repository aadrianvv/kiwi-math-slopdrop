import KiwiLean.P5d.PolygonalOscillation
import KiwiLean.P5d.ResidualTail
import KiwiLean.P5d.MeshConvergence

/-! A finite-dimensional modulus bound. There is a single factor two
and no mesh-size loss: the rescue event is compared to the *joint*
event that some observed block increment is large. -/
namespace KiwiLean.P5d
open MeasureTheory
noncomputable section

variable {d m L : ℕ} {a : ℝ}

def endpointLarge (m : ℕ) (a : ℝ) : Set (Fin (m+2) → VectorD d) :=
  {z | ∃ b : Fin (m+1), a ≤ dist (z b.succ) (z b.castSucc)}

theorem endpointLarge_closed (m : ℕ) (a : ℝ) :
    IsClosed (endpointLarge (d := d) m a) := by
  have he : endpointLarge (d := d) m a = ⋃ b : Fin (m+1),
      {z : Fin (m+2) → VectorD d | a ≤ dist (z b.succ) (z b.castSucc)} := by
    ext z
    simp [endpointLarge]
  rw [he]
  exact isClosed_iUnion_of_finite (fun b ↦ isClosed_le continuous_const
    ((continuous_apply b.succ).dist (continuous_apply b.castSucc)))

theorem endpointLarge_subset (m : ℕ) (ha : 0 < a) :
    meshSample (d := d) m ⁻¹' endpointLarge m a ⊆ badMesh m (a/2) := by
  rintro f ⟨b,hb⟩
  refine ⟨meshNode m b.succ,meshNode m b.castSucc,?_,(half_lt_self ha).trans_le hb⟩
  change dist (((b.val+1:ℕ):ℝ)/((m:ℝ)+1)) ((b.val:ℝ)/((m:ℝ)+1)) ≤ _
  rw [Real.dist_eq,← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
    abs_of_nonneg (by positivity)]

theorem meshSample_walk (m L : ℕ) (x : ℕ → VectorD d) (i : Fin (m+2)) :
    meshSample m (polygonal ((m+1)*L) x) i =
      (Real.sqrt ((m+1)*L:ℕ))⁻¹ • walk x (L*i.val) := by
  apply node_value x
  · exact (Nat.mul_le_mul_left L (show i.val ≤ m+1 by omega)).trans_eq (Nat.mul_comm L _)
  · change (((m+1)*L:ℕ):ℝ) * ((i.val:ℝ)/((m:ℝ)+1)) = ((L*i.val:ℕ):ℝ)
    push_cast
    rw [mul_comm ((m:ℝ)+1),mul_assoc,mul_div_cancel₀ _ (by positivity : (m:ℝ)+1 ≠ 0)]

private theorem endpoint_cross {x : ℕ → VectorD d} (hL : 0 < L)
    {i : ℕ} (hi : i ≤ (m+1)*L)
    (hc : Real.sqrt ((m+1)*L:ℕ) * a <
      dist (walk x (pieceEnd L i)) (walk x (pieceStart L i))) :
    meshSample m (polygonal ((m+1)*L) x) ∈ endpointLarge m a := by
  let b : Fin (m+1) := ⟨piece L i,piece_lt (Nat.succ_pos m) hL hi⟩
  refine ⟨b,?_⟩
  rw [meshSample_walk,meshSample_walk,normalized_dist]
  exact (le_inv_mul_iff₀ (by positivity : 0 < Real.sqrt ((m+1)*L:ℕ))).mpr hc.le

private theorem bad_cross {x : ℕ → VectorD d} (hL : 0 < L) (ha : 0 < a)
    (hb : polygonal ((m+1)*L) x ∈ badMesh m (6*a)) :
    ∃ i ≤ (m+1)*L, 2 * (Real.sqrt ((m+1)*L:ℕ) * a) <
      dist (walk x i) (walk x (pieceStart L i)) := by
  obtain ⟨s,t,hd,hst⟩ := hb
  by_contra! h
  have he : dist s t ≤ 1/((m+1:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_one] using hd
  have hlt := polygonal_oscillation (Nat.succ_pos m) hL (by positivity) h he
  have hn : Real.sqrt ((m+1)*L:ℕ) ≠ 0 := by positivity
  rw [mul_left_comm _ (2:ℝ),inv_mul_cancel_left₀ hn] at hlt
  linarith only [hlt,hst]

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d}

theorem pathLaw_real (P : ProbabilityMeasure Ω) {X : Ω → ℕ → VectorD d} (hX : Measurable X)
    (n : ℕ) {S : Set (WalkPath d)} (hs : MeasurableSet S) :
    (pathLaw P X n : Measure (WalkPath d)).real S =
      (P : Measure Ω).real ((polygonal n ∘ X) ⁻¹' S) :=
  congrArg ENNReal.toReal (P.map_apply'
    ((polygonal_measurable n).comp hX).aemeasurable hs)

theorem WalkIID.mesh_oscillation (h : WalkIID X (P : Measure Ω))
    (hL : 0 < L) (ha : 0 < a)
    (hcut : 2 * traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1) * a^2) :
    (pathLaw P X ((m+1)*L) : Measure (WalkPath d)).real (badMesh m (6*a)) ≤
      2 * (meshLaw m (pathLaw P X ((m+1)*L)) :
        Measure (Fin (m+2) → VectorD d)).real (endpointLarge m a) := by
  let n := (m+1)*L
  let r := Real.sqrt n * a
  have hr : 0 < r := by unfold r n; positivity
  have ht (i : ℕ) (_ : i ≤ n) :
      1/2 ≤ (P : Measure Ω).real {ω | walkDistance X i (pieceEnd L i) ω ≤ r} := by
    obtain ⟨_,hi,hj⟩ := piece_bounds hL i
    apply h.residual_half hi hr
    have hl : ((pieceEnd L i - i:ℕ):ℝ) ≤ L := Nat.cast_le.mpr (by omega)
    have h₁ := mul_le_mul_of_nonneg_right hl (traceVariance_nonneg X (P : Measure Ω))
    have h₂ := mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg L)
    unfold r
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    unfold n
    push_cast
    linarith only [h₁,h₂]
  have ho := ottaviani_walk h.measurable h.independent
    (lo := pieceStart L) (hi := pieceEnd L)
    (fun i _ ↦ (piece_bounds hL i).1) (fun i _ ↦ (piece_bounds hL i).2.1) r ht
  have hs := (endpointLarge_closed (d := d) m a).measurableSet
  rw [pathLaw_real _ h.measurable _ (badMesh_open _ _).measurableSet,
    meshLaw_real _ _ hs,pathLaw_real _ h.measurable _
      (hs.preimage (meshSample_continuous m).measurable)]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (ho.trans ?_)
  · intro ω hω
    exact bad_cross hL ha hω
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨i,hi,hc⟩
    exact endpoint_cross hL hi hc

#print axioms meshSample_walk
#print axioms WalkIID.mesh_oscillation
end
end KiwiLean.P5d
