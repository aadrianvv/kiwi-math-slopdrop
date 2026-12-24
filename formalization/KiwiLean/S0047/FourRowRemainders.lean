import KiwiLean.S0047.EnlargedTwoRow
import KiwiLean.S0047.LowHeightPacketSupport
/-! Remove either (4,3,2,1) or (6,4,2) from the row multiset of the actual
large witness. Every target of height at most four occurs in each leftover
ordinary square. This is uniform in the full admissible radius interval. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns

def seedRows (four : Bool) : List ℕ := if four then [4,3,2,1] else [6,4,2]
def smallSeed (four : Bool) := (columnShape (seedRows four)).transpose
def spareRows (four : Bool) : List ℕ := if four then [6,5] else [5,3]
def runRows (k : ℕ) := (List.range k).map (fun i => 7+i)
def lowRemaining (f : Bool) (m b s : ℕ) := [m+b+s-1,m+b-1] ++ runRows (m-8) ++ spareRows f ++
  List.replicate b 2 ++ List.replicate (if f then s-1 else s) 1
def lowResidual (f : Bool) (m b s : ℕ) := (columnShape (lowRemaining f m b s)).transpose

private lemma run_large (k j : ℕ) : (runRows k).countP (fun n => j<n) = k-(j+1-7) := by
  induction k with
  | zero => simp [runRows]
  | succ k ih =>
    change ((List.range (k+1)).map _).countP _ = _
    rw [List.range_succ,List.map_append,List.countP_append]
    change (runRows k).countP _ + ([7+k] : List ℕ).countP (fun n => j<n) = _
    rw [ih,List.countP_singleton]; split_ifs <;> simp_all <;> omega

private lemma run_count (k c : ℕ) : (runRows k).count c = if 7≤c ∧ c<7+k then 1 else 0 := by
  have hn : (runRows k).Nodup := List.nodup_range.map (show Function.Injective (fun i : ℕ => 7+i) from fun _ _ he => Nat.add_left_cancel he)
  have he : c∈runRows k ↔ 7≤c ∧ c<7+k := by
    constructor
    · intro hc; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc; have := List.mem_range.mp hi; omega
    · rintro ⟨h₁,h₂⟩; exact List.mem_map.mpr ⟨c-7,List.mem_range.mpr (by omega),by omega⟩
  by_cases h : 7≤c ∧ c<7+k
  · rw [ite_eq_left h]; exact List.count_eq_one_of_mem hn (he.mpr h)
  · rw [ite_eq_right h]; exact List.count_eq_zero.mpr (fun z=>h (he.mp z))

private lemma seed_spare (f : Bool) (s j : ℕ) (hs : 1≤s) :
    (seedRows f).countP (fun n=>j<n)+(spareRows f).countP (fun n=>j<n) +
      (if j<1 then (if f then s-1 else s) else 0) =
    (if j<1 then s else 0)+(if j<2 then 1 else 0)+(if j<3 then 1 else 0)+
      (if j<4 then 1 else 0)+(if j<5 then 1 else 0)+(if j<6 then 1 else 0) := by
  cases f <;> simp only [seedRows,spareRows,ite_true,Bool.false_eq_true,ite_false,List.countP_cons,List.countP_nil,decide_eq_true_eq]
    <;> split_ifs <;> omega

theorem low_reconstruct (f : Bool) (m b s : ℕ) (hm : 10≤m) (hs : 1≤s) :
    vAdd (smallSeed f) (lowResidual f m b s)=enlarged m b s (by omega) hs := by
  apply SetLike.ext; rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_colLen,vAdd_col,smallSeed,lowResidual,
    YoungDiagram.colLen_transpose,YoungDiagram.colLen_transpose,columnShape_rowLen,columnShape_rowLen,enlarged_colLen]
  simp only [lowRemaining,List.countP_append,run_large,List.countP_replicate,List.countP_cons,List.countP_nil,
    zero_add,decide_eq_true_eq]
  simp only [enlargedHeight]
  by_cases h : j<7
  · interval_cases j <;> cases f <;> norm_num [seedRows,spareRows] <;> split_ifs <;> omega
  · have h₁ : ¬ j<1 := by omega
    have h₂ : ¬ j<2 := by omega
    have h₃ : ¬ j<3 := by omega
    have h₄ : ¬ j<4 := by omega
    have h₅ : ¬ j<5 := by omega
    have h₆ : ¬ j<6 := by omega
    cases f <;> simp only [seedRows,spareRows,ite_true,Bool.false_eq_true,ite_false,List.countP_cons,
      List.countP_nil,decide_eq_true_eq,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_right h₄,
      ite_eq_right h₅,ite_eq_right h₆] <;> split_ifs <;> omega

theorem smallSeed_card (f : Bool) : (smallSeed f).card = if f then 10 else 12 := by
  rw [smallSeed,YoungDiagram.card_transpose,columnShape_card]; cases f <;> rfl

theorem smallSeed_four : smallSeed true=staircase 4 := by
  apply SetLike.ext; rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_colLen,smallSeed,
    YoungDiagram.colLen_transpose,columnShape_rowLen,staircase_colLen]
  change i < ([4,3,2,1] : List ℕ).countP (fun n=>j<n) ↔ _
  simp only [List.countP_cons,List.countP_nil,decide_eq_true_eq]; split_ifs <;> omega

theorem lowRemaining_positive (f : Bool) (m b s : ℕ) (hm : 10≤m) (hs : 1≤s) :
    ∀ x∈lowRemaining f m b s, 0<x := by
  intro x hx
  simp only [lowRemaining,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_replicate,
    runRows,List.mem_map] at hx
  rcases hx with ((((h|h)|⟨k,_,rfl⟩)|h)|⟨_,rfl⟩)|⟨_,rfl⟩
  · omega
  · omega
  · omega
  · cases f <;> simp only [spareRows,ite_true,Bool.false_eq_true,ite_false,List.mem_cons,List.mem_nil_iff,or_false] at h <;> omega
  · omega
  · omega

private lemma count_bound (f : Bool) (m b s c : ℕ) (hm : 10≤m) (hs : 1≤s) (hc : 0<c) :
    c*(lowRemaining f m b s).count c ≤ max (m+b+s-1) (max (2*b) s) := by
  cases f <;> simp only [lowRemaining,spareRows,ite_true,Bool.false_eq_true,ite_false,List.count_append,
    run_count,List.count_replicate,List.count_cons,List.count_nil,beq_iff_eq,zero_add]
    <;> split_ifs <;> simp_all only [Nat.mul_zero,Nat.mul_one,zero_add,add_zero] <;> subst_vars <;> omega

theorem low_packet_quota (f : Bool) (m b s : ℕ) (hm : 10≤m) (hs : 1≤s) (hs' : s≤2)
    (hb : 4*b≤3*m+5) : 0 < (lowResidual f m b s).card ∧
    ∀ c,0<c → 4*(c*(lowRemaining f m b s).count c) ≤ (lowResidual f m b s).card := by
  have C := congrArg YoungDiagram.card (low_reconstruct f m b s hm hs)
  rw [vAdd_card,smallSeed_card,enlarged_card] at C
  have N := staircase_card_double m
  obtain ⟨k,hm'⟩ := Nat.exists_eq_add_of_le hm
  have N₁ : 4*m+14 ≤ (staircase m).card := by rw [hm'] at N ⊢; nlinarith
  have N₂ : 3*m+25 ≤ (staircase m).card := by rw [hm'] at N ⊢; nlinarith
  constructor
  · split_ifs at C <;> omega
  · intro c hc; have H := count_bound f m b s c hm hs hc
    split_ifs at C <;> omega

theorem low_residual_all (f : Bool) (m b s : ℕ) (hm : 10≤m) (hs : 1≤s) (hs' : s≤2)
    (hb : 4*b≤3*m+5) (μ : YoungDiagram) (he : μ.card = (lowResidual f m b s).card) (hμ : μ.colLen 0≤4) :
    SomeSign (lowResidual f m b s) μ := by
  have H := low_packet_quota f m b s hm hs hs' hb
  exact low_height_signed_some H.1 (by decide : 0<4) (lowRemaining f m b s) (lowRemaining_positive f m b s hm hs)
    (YoungDiagram.card_transpose _).symm H.2 μ he hμ

#print axioms low_residual_all
end
end KiwiLean.S0047.Shape
