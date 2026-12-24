module

public import KiwiLean.P5a.SpreadStream

/-! # The original clock budget covers every block residue

Trials in one residue are K steps apart. Extending an ordered schedule
to all times and summing only on the trial starts avoids charging K
copies of the compensator for a single residue. -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ProbabilityTheory

set_option maxHeartbeats 1000000

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {a : ℤ → ℝ} {K n H M : ℕ} {A : Set (ℕ → ℝ)}

open FineBins

def base (r K i : ℕ) := r + K*i

def trials (r K n : ℕ) := (n-r)/K

variable {r i : ℕ} {x : ℕ → ℝ} {s : Finset ℕ}

theorem base_mono (r K : ℕ) : Monotone (base r K) :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem base_succ (r K i : ℕ) : base r K (i+1) = base r K i + K := by
  simp only [base, Nat.mul_succ, Nat.add_assoc]

theorem trial_end (hK : 0 < K) (hi : i < trials r K n) : base r K i + K ≤ n := by
  have hd : (i+1)*K ≤ n-r := (Nat.le_div_iff_mul_le hK).mp hi
  rw [Nat.mul_comm, Nat.mul_succ] at hd
  unfold base
  omega

theorem trial_cover (hK : 0 < K) {t : ℕ} (ht : K ≤ t) (hn : t ≤ n) :
    ∃ r < K, ∃ i < trials r K n, base r K i + K = t := by
  let r := (t-K)%K
  let i := (t-K)/K
  have he : r + K*i = t-K := Nat.mod_add_div _ _
  refine ⟨r,Nat.mod_lt _ hK,i,?_,by unfold base; omega⟩
  apply (Nat.le_div_iff_mul_le hK).mpr
  rw [Nat.mul_comm, Nat.mul_succ]
  omega

noncomputable def selected (K r n : ℕ) (A : Set (ℕ → ℝ))
    (x : ℕ → ℝ) (s : Finset ℕ) : Finset ℕ := by
  classical
  exact (range (trials r K n)).filter fun i =>
    base r K i + K ∈ s ∧ shift (base r K i) x ∈ A

theorem mem_selected :
    i ∈ selected K r n A x s ↔ i < trials r K n ∧
      base r K i + K ∈ s ∧ shift (base r K i) x ∈ A := by
  classical
  simp only [selected,mem_filter,mem_range]

open Classical in
noncomputable def label (z : ℤ) (H M K r : ℕ) (A : Set (ℕ → ℝ)) (x : ℕ → ℝ)
    (i : ℕ) : ℕ :=
  if shift (base r K i) x ∈ A then bin z H M (walk x (base r K i + K)) else H*M

private theorem marked_word {B k : ℕ} (f : ℕ → ℕ) (hs : s ⊆ range n)
    (hb : ∀ i ∈ s, f i < B) (hf : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → f i ≤ f j)
    (hcard : k ≤ s.card) :
    ∃ l : List ℕ, l.length = k ∧ l.Pairwise (· ≤ ·) ∧ (∀ j ∈ l, j < B) ∧ count f l n = k := by
  let p := (List.range n).filter (fun i => decide (i ∈ s))
  have hp {i : ℕ} : i ∈ p ↔ i ∈ s := by
    simp only [p, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact and_iff_right_of_imp fun h => mem_range.mp (hs h)
  have hps : p.toFinset = s := by ext; rw [List.mem_toFinset, hp]
  have hlen : s.card = p.length := by
    rw [← hps]
    exact List.toFinset_card_of_nodup (List.nodup_range.filter _)
  have hp' : p.Sublist (List.range n) := List.filter_sublist
  have he : ((p.map f).take k).length = k := by
    rw [List.length_take, List.length_map, min_eq_left (hcard.trans_eq hlen)]
  refine ⟨(p.map f).take k, he, ?_, ?_, ?_⟩
  · apply List.Pairwise.sublist (List.take_sublist _ _)
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range.sublist hp')
    intro i j hi hj hij
    exact hf i (hp.mp hi) j (hp.mp hj) hij.le
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ((List.take_sublist _ _).subset hj)
    exact hb _ (hp.mp hi)
  · exact ((count_eq_length_iff _ _ _).mpr
      ((List.take_sublist _ _).trans (hp'.map f))).trans he

theorem selected_word {z : ℤ} (hK : 0 < K) (hM : 0 < M)
    (hr : ∀ t ≤ n, (z:ℝ) ≤ walk x t ∧ walk x t < (z:ℝ)+H)
    (hm : MonotoneOn (walk x) (s : Set ℕ))
    (hcard : 128*(H*M) ≤ (selected K r n A x s).card) :
    ∃ l ∈ words (H*M), count (label z H M K r A x) l (trials r K n) = 128*(H*M) := by
  have he (i) (hi : i ∈ selected K r n A x s) :
      label z H M K r A x i = bin z H M (walk x (base r K i + K)) := by
    exact ite_eq_left (mem_selected.mp hi).2.2
  have hb (i) (hi : i ∈ selected K r n A x s) : label z H M K r A x i < H*M := by
    obtain ⟨hl,hu⟩ := hr _ (trial_end hK (mem_selected.mp hi).1)
    rw [he i hi]
    exact bin_lt hM hl hu
  have hf (i) (hi : i ∈ selected K r n A x s) (j) (hj : j ∈ selected K r n A x s)
      (hij : i ≤ j) : label z H M K r A x i ≤ label z H M K r A x j := by
    rw [he i hi,he j hj]
    exact bin_mono _ _ (hr _ (trial_end hK (mem_selected.mp hi).1)).1
      (hm (mem_selected.mp hi).2.1 (mem_selected.mp hj).2.1
        (Nat.add_le_add_right (base_mono r K hij) _))
  obtain ⟨l,hl,ho,hb',hc⟩ := marked_word _ (n := trials r K n)
    (fun _ hi => mem_range.mpr (mem_selected.mp hi).1) hb hf hcard
  exact ⟨l,mem_words.mpr ⟨hl,ho,hb'⟩,hc⟩

theorem residue_budget {F : ℝ → ℝ} {S : ℕ → ℝ} {C : ℝ} {z : ℤ} {u : ℕ → ℤ}
    (hF : ∀ x, 0 ≤ F x) (hC : ∀ x, F x ≤ C) (hnear : ∀ x, |x| ≤ 2 → 1 ≤ F x)
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (hK : 0 < K) (hM : 0 < M)
    (hu : IsSchedule z H u) :
    (∑ i ∈ range (trials r K n), a ⌊S (base r K i) - (u i:ℝ)⌋ / M) ≤
      (∑' j, a j) * maxOccupation F S n H / M := by
  let g := fun t : ℕ => (t-r)/K
  have hg : Monotone g := fun _ _ h => Nat.div_le_div_right (Nat.sub_le_sub_right h r)
  have he (i) : g (base r K i) = i := by
    simp only [g,base,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hK]
  have hi : Function.Injective (base r K) := Function.LeftInverse.injective he
  let P (t : ℕ) := a ⌊S t - (u (g t):ℝ)⌋ / M
  have hv : IsSchedule z H (u ∘ g) := ⟨hu.1.comp hg, fun t => hu.2 _⟩
  have hb : (range (trials r K n)).image (base r K) ⊆ range n := by
    intro t ht
    obtain ⟨i,hi',rfl⟩ := mem_image.mp ht
    have := trial_end hK (mem_range.mp hi')
    exact mem_range.mpr (by omega)
  refine le_trans ?_ (sum_subset_le_maxOccupation (S := S) (P := P) hF hC hnear ha hs
    (Nat.cast_pos.mpr hM) hv hb (fun _ _ => le_rfl))
  rw [sum_image hi.injOn]
  exact le_of_eq (sum_congr rfl fun i _ => by simp only [P,he])

end KiwiLean.P5a.Spread
