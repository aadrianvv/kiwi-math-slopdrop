import KiwiLean.P5d.HighCharge
import KiwiLean.P5d.HighCut

/-! Window and gap events. Every observed comparison across a long
gap forces a large orthant displacement on the interior of that gap.
The correction uses only regularity of two single cells. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Finset
noncomputable section

def offset (M : ℕ) (p : Span) := (p.1+1)*M
def width (M : ℕ) (p : Span) := (p.2-(p.1+1))*M
def length (M : ℕ) (w : Span) := (w.2+1-w.1)*M
def window (M : ℕ) (w : Span) (x : ℕ → VectorD d) :=
  weakLis (length M w) (shiftWord (w.1*M) x)

def regularEvent (B M : ℕ) (R : ℝ) : Set (ℕ → VectorD d) :=
  ⋂ i ∈ range B, shiftWord (i*M) ⁻¹' excursionOK M R

def crosses (n : ℕ) (R : ℝ) : Set (ℕ → VectorD d) :=
  {x | ∀ c, -(3*R) ≤ walk x n c}

def gap (M : ℕ) (R : ℝ) (p : Span) : Set (ℕ → VectorD d) :=
  shiftWord (offset M p) ⁻¹' crosses (width M p) R

def gaps (M : ℕ) (R : ℝ) (g : Finset Span) : Set (ℕ → VectorD d) :=
  ⋂ p ∈ g, gap M R p

variable {d n M L B A : ℕ} {R : ℝ} {w p : Span} {s : Finset ℕ}
    {x : ℕ → VectorD d}

theorem crosses_local (n : ℕ) (R : ℝ) : LocalEvent n (crosses (d := d) n R) := by
  constructor
  · simp only [crosses,Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i ↦ measurableSet_le measurable_const
      ((measurable_pi_apply i).comp (vector_walk_measurable _)))
  · intro x y he
    exact iff_of_eq (congrArg (fun z : VectorD d ↦ ∀ c, -(3*R) ≤ z c) (walk_local he le_rfl))

theorem mem_gaps {g : Finset Span} : x ∈ gaps M R g ↔ ∀ p ∈ g, x ∈ gap M R p := by
  simp only [gaps,Set.mem_iInter]

theorem width_end (h : p.1 < p.2) (M : ℕ) : offset M p + width M p = p.2*M := by
  unfold offset width
  rw [← Nat.add_mul,Nat.add_sub_of_le h]

theorem length_end (h : w.1 ≤ w.2) (M : ℕ) : w.1*M + length M w = (w.2+1)*M := by
  unfold length
  rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : w.1 ≤ w.2+1)]

theorem in_window (hM : 0 < M) (hw : w.1 ≤ w.2) (hc : Chain (· ≤ ·) (walk x) s)
    (ht : ∀ i ∈ s, w.1 ≤ i/M ∧ i/M ≤ w.2) :
    s.card ≤ window M w x := by
  let f (i : ℕ) := i-w.1*M
  have he (i : ℕ) (hi : i ∈ s) : w.1*M+f i = i :=
    Nat.add_sub_of_le ((Nat.le_div_iff_mul_le hM).mp (ht i hi).1)
  have hs : s.image f ⊆ range (length M w) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    apply mem_range.mpr
    suffices w.1*M+f i < w.1*M+length M w from Nat.lt_of_add_lt_add_left this
    rw [he i hi,length_end hw]
    exact (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_of_le (ht i hi).2)
  have hcard : (s.image f).card = s.card := card_image_of_injOn (by
    intro i hi j hj hij
    exact (he i hi).symm.trans ((congrArg (w.1*M+·) hij).trans (he j hj)))
  have ht' : Chain (· ≤ ·) (walk (shiftWord (w.1*M) x)) (s.image f) := by
    intro i hi j hj hij
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    have hh := Nat.add_lt_add_left hij (w.1*M)
    rw [he k hk,he l hl] at hh
    have hle := hc _ hk _ hl hh
    have hi' := walk_cut x (w.1*M) (f k)
    have hj' := walk_cut x (w.1*M) (f l)
    rw [he k hk] at hi'
    rw [he l hl] at hj'
    rw [hi',hj'] at hle
    exact le_of_add_le_add_left hle
  exact hcard.symm.trans_le (le_optimum hs ht')

theorem regular_coord (hr : x ∈ regularEvent B M R)
    {i j : ℕ} (hi : i < B) (hj : j ≤ M) (c : Fin d) :
    -R ≤ walk x (i*M+j) c - walk x (i*M) c ∧
      walk x (i*M+j) c - walk x (i*M) c ≤ R := by
  have hs : shiftWord (i*M) x ∈ excursionOK M R :=
    Set.mem_iInter.mp (Set.mem_iInter.mp hr i) (mem_range.mpr hi)
  rw [walk_cut,Pi.add_apply,add_sub_cancel_left]
  apply abs_le.mp
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (hs j hj)

theorem forced_gap (hM : 0 < M) (hs : s ⊆ range (B*M))
    (hc : Chain (· ≤ ·) (walk x) s) (hr : x ∈ regularEvent B M R)
    (h₁ : p.1 ∈ parents M s) (h₂ : p.2 ∈ parents M s) (hlt : p.1 < p.2) :
    x ∈ gap M R p := by
  have ha := mem_range.mp (parents_subset hM hs h₁)
  have hb := mem_range.mp (parents_subset hM hs h₂)
  obtain ⟨i,hi,he⟩ := mem_parents.mp h₁
  obtain ⟨j,hj,hf⟩ := mem_parents.mp h₂
  have hij : i < j := lt_of_not_ge (fun hh ↦ hlt.not_ge
    (hf.symm.trans_le ((Nat.div_le_div_right hh).trans_eq he)))
  have he' : p.1*M+i%M = i := by rw [← he,Nat.mul_comm (i/M),Nat.div_add_mod]
  have hf' : p.2*M+j%M = j := by rw [← hf,Nat.mul_comm (j/M),Nat.div_add_mod]
  change ∀ c, -(3*R) ≤ walk (shiftWord (offset M p) x) (width M p) c
  intro c
  have hleft := regular_coord hr ha (Nat.mod_lt i hM).le c
  have hright := regular_coord hr hb (Nat.mod_lt j hM).le c
  have hend := regular_coord hr ha le_rfl c
  rw [he'] at hleft
  rw [hf'] at hright
  rw [← Nat.succ_mul] at hend
  have hgap := congrFun (walk_cut x (offset M p) (width M p)) c
  rw [width_end hlt,Pi.add_apply] at hgap
  have hlast : walk x (offset M p) c - walk x (p.1*M) c ≤ R := hend.2
  linarith only [hleft.1,hright.2,hlast,hgap,hc i hi j hj hij c]

#print axioms in_window
#print axioms forced_gap
end
end KiwiLean.P5d.High
