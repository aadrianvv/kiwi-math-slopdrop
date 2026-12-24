module

public import KiwiLean.P5a.PolicyCode
public import Mathlib.Data.Finset.Sort

/-! Encode a prescribed subset by gaps between its successive labels.
This keeps the choice of a sparse set of blocks within the entropy cost. -/
@[expose] public section
namespace KiwiLean.P5a.PolicyCode
open Finset Real

def gaps : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, a :: l => (a-i) :: gaps a l

def restore : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, a :: l => (i+a) :: restore (i+a) l

theorem gaps_spec {i N : ℕ} (l : List ℕ) (hl : l.Pairwise (· ≤ ·))
    (hi : i ≤ N) (hb : ∀ a ∈ l, i ≤ a ∧ a ≤ N) :
    restore i (gaps i l) = l ∧ (gaps i l).length = l.length ∧ (gaps i l).sum + i ≤ N := by
  induction l generalizing i with
  | nil => simp [gaps,restore,hi]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨h₁,h₂⟩ := hb a List.mem_cons_self
    obtain ⟨h₃,h₄,h₅⟩ := ih hl h₂ (fun x hx =>
      ⟨ha x hx,(hb x (List.mem_cons_of_mem _ hx)).2⟩)
    simp only [gaps,restore,Nat.add_sub_of_le h₁,h₃,List.length_cons,h₄,List.sum_cons]
    exact ⟨trivial,trivial,by omega⟩

variable {α : Type*} {N : ℕ}
def labels (e : α ↪ Fin N) (s : Finset α) :=
  (s.map (e.trans Fin.valEmbedding)).sort (· ≤ ·)

theorem labels_spec (e : α ↪ Fin N) (s : Finset α) :
    restore 0 (gaps 0 (labels e s)) = labels e s ∧
    (gaps 0 (labels e s)).length = s.card ∧ (gaps 0 (labels e s)).sum ≤ N := by
  have h := gaps_spec (labels e s) (pairwise_sort _ _) (Nat.zero_le N) (by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp ((mem_sort _).mp hx)
    exact ⟨Nat.zero_le _,(e y).isLt.le⟩)
  simpa [labels] using h

def subsetCode (e : α ↪ Fin N) (s : Finset α) := encode (gaps 0 (labels e s))

theorem subsetCode_injective (e : α ↪ Fin N) : Function.Injective (subsetCode e) := by
  intro s t h
  have he := congrArg (restore 0) (encode_injective h)
  rw [(labels_spec e s).1,(labels_spec e t).1] at he
  unfold labels at he
  have := congrArg List.toFinset he
  simpa using this

theorem subsetCode_length (e : α ↪ Fin N) (s : Finset α) :
    ((subsetCode e s).length : ℝ) ≤
      8 * s.card * (1 + log ((N:ℝ) / s.card)) := by
  by_cases hs : s.card = 0
  · simp [card_eq_zero.mp hs, subsetCode, labels, gaps, encode]
  have hk : 0 < (s.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  have hc : s.card ≤ N := by simpa using (card_le_univ (s.map e))
  have hr : 1 ≤ (N:ℝ)/s.card := (one_le_div hk).mpr (by exact_mod_cast hc)
  obtain ⟨_,hl,hb⟩ := labels_spec e s
  have he := encode_length_of_sum_le (gaps 0 (labels e s)) (A := (N:ℝ)/s.card)
    (by positivity) (by rw [hl,mul_div_cancel₀ _ hk.ne']; exact_mod_cast hb)
  rw [hl] at he
  refine he.trans ?_
  have hlog := log_le_log (by positivity : 0 < 1+(N:ℝ)/s.card)
    (show 1+(N:ℝ)/s.card ≤ 2*((N:ℝ)/s.card) by linarith)
  rw [log_mul (by norm_num) (by positivity)] at hlog
  have hm : 1 + log (1+(N:ℝ)/s.card) ≤ 2 * (1 + log ((N:ℝ)/s.card)) := by
    linarith only [hlog, log_nonneg hr, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*(s.card:ℝ))).trans_eq (by ring)

end KiwiLean.P5a.PolicyCode
