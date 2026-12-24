import KiwiLean.P6b.TwoPartSequence

/-! Uniform two-part candidate bounds and the two finite maxima.
The real window caps D,Q may be specialized to those in the manuscript. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a KiwiLean.P6b.Extremes Filter Topology Finset
open scoped Classical
noncomputable section

/-- Burden of the pair (q,j) at order n. -/
def burden (p : ℝ) (n q j : ℕ) := edgeDeficit p n (n-(q+j)) j

def valid (p D : ℝ) (n q j : ℕ) : Prop :=
  q+j ≤ n ∧ offset p n j ∈ Set.Icc (-1) D ∧ burden p n q j < j

/-- Explicitly finite: the first coordinate is the number of isolates and
the second is the size of the small core class. -/
def candidates (p D Q : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun z ↦
    (z.1:ℝ) ≤ Q ∧ valid p D n z.1 z.2

theorem mem_candidates {p D Q : ℝ} {n q j : ℕ} :
    (q,j) ∈ candidates p D Q n ↔ (q:ℝ) ≤ Q ∧ valid p D n q j := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    have H := h.2.1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,h⟩

def maximum (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) : ℝ :=
  if hs : s.Nonempty then s.sup' hs f else 0

theorem maximum_attained {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) (f : ℕ × ℕ → ℝ) :
    ∃ z ∈ s, maximum s f = f z := by
  rw [maximum,dite_eq_left hs]
  exact Finset.exists_mem_eq_sup' hs f

def Mplus (p D Q : ℝ) (n : ℕ) :=
  maximum (candidates p D Q n) fun z ↦
    plusScore p n z.1 z.2 (burden p n z.1 z.2)

def Mminus (p D Q : ℝ) (n : ℕ) :=
  maximum (candidates p D Q n) fun z ↦
    minusScore p n z.1 z.2 (burden p n z.1 z.2)

variable {H : ℝ → ℝ} {p ε : ℝ}

/-- Compactness of the offset interval converts the sequential conclusion
to one uniform threshold for a given q. -/
private theorem fixed_isolates (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (D : ℝ) (q : ℕ) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ n in atTop, ∀ j, valid p D n q j → Constructed H p ε n q j (burden p n q j) := by
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  choose N hN W using hbad
  choose j hj hf using W
  have hd (i) : offset p (N i) (j i) ∈ Set.Icc (-1) D := (hj i).2.1
  obtain ⟨d,_,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hd
  let m := fun i ↦ N i-(q+j i)
  have htop : Tendsto (N ∘ φ) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with i hi
    exact hi.trans (hN (φ i))
  have hs : ∀ᶠ i in atTop, (m ∘ φ) i+(j ∘ φ) i+q = (N ∘ φ) i := by
    refine Eventually.of_forall fun i ↦ ?_
    have hq := (hj (φ i)).1
    dsimp only [m,Function.comp_apply]
    omega
  have H' := sequence_construction h hl hu q htop hs hlim hε hε'
  obtain ⟨i,hi⟩ := H'.exists
  exact hf (φ i) (hi _ le_rfl (hj (φ i)).2.2)

theorem uniform_construction (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (D Q : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ n in atTop, ∀ z ∈ candidates p D Q n,
      Constructed H p ε n z.1 z.2 (burden p n z.1 z.2) := by
  have hq : ∀ᶠ n in atTop, ∀ q : Fin (⌈Q⌉₊+1), ∀ j, valid p D n q.val j →
      Constructed H p ε n q.val j (burden p n q.val j) :=
    eventually_all.mpr fun q ↦ fixed_isolates h hl hu D q.val hε hε'
  filter_upwards [hq] with n hn
  rintro ⟨q,j⟩ hz
  obtain ⟨hl',hv⟩ := mem_candidates.mp hz
  have hQ : q ≤ ⌈Q⌉₊ := Nat.cast_le.mp (hl'.trans (Nat.le_ceil Q))
  exact hn ⟨q,Nat.lt_succ_of_le hQ⟩ j hv

/-- Construction sides of the two relative asymptotics. The maxima
are separate: the best candidate may depend on the objective. -/
theorem maxima_construction (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (D Q : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ n in atTop, (1-ε)*Mplus p D Q n ≤ plusRatio 1 H p n ∧
      (1-ε)*Mminus p D Q n * minusRatio 1 H p n ≤ 1 := by
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by norm_num; exact hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  filter_upwards [uniform_construction h hl hu D Q hε hε',
    movingB_pos H (t := 1) le_rfl hlo hhi] with n hn hB
  by_cases hs : (candidates p D Q n).Nonempty
  · constructor
    · obtain ⟨z,hz,he⟩ := maximum_attained hs
        (fun z ↦ plusScore p n z.1 z.2 (burden p n z.1 z.2))
      rw [Mplus,he]
      exact (hn z hz).1
    · obtain ⟨z,hz,he⟩ := maximum_attained hs
        (fun z ↦ minusScore p n z.1 z.2 (burden p n z.1 z.2))
      rw [Mminus,he]
      exact (hn z hz).2
  · simp only [Mplus,Mminus,maximum,dite_eq_right hs,mul_zero,zero_mul]
    exact ⟨by unfold plusRatio; positivity,zero_le_one⟩

#print axioms uniform_construction
#print axioms maxima_construction
end
end KiwiLean.P6b.TwoPart
