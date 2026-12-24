import KiwiLean.S0047.CriticalHookIndicators
import KiwiLean.S0047.CriticalHookTrueBudget

/-! Weighted indicators factor on the two disjoint permutation blocks.  Applied
on the actual restricted staircase, the skew-branching *character expansion*
suffices for the bound (no claim about the flip or its multiplicity spaces is
assumed). -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

lemma avg_sum {G I : Type*} [Group G] [Fintype G] [Fintype I] (f : I→G→ℂ) :
    chiAvg (fun g=>∑i,f i g)=∑i,chiAvg (f i) := by
  unfold chiAvg
  rw [Finset.sum_comm,Finset.mul_sum]

lemma avg_scale {G : Type*} [Group G] [Fintype G] (c : ℂ) (f : G→ℂ) :
    chiAvg (fun g=>c*f g)=c*chiAvg f := by
  unfold chiAvg
  rw [←Finset.mul_sum];ring

lemma avg_separate {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G→ℂ) (h : H→ℂ) : chiAvg (fun u:G×H=>f u.1*h u.2)=chiAvg f*chiAvg h := by
  unfold chiAvg
  rw [Nat.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type]
  simp only [←Finset.mul_sum,←Finset.sum_mul];ring

lemma child_card {m r : ℕ} (a : Level m r) : a.val.card=(staircase m).card-r := by
  have K:=Finset.card_sdiff_add_card_eq_card (s:=a.val.cells) (t:=(staircase m).cells) a.property.1
  have E := a.property.2
  change ((staircase m).cells \ a.val.cells).card=r at E
  change a.val.cells.card=(staircase m).cells.card-r
  omega

def leftTableau {m r : ℕ} (a : Level m r) : Tableau ((staircase m).card-r) a.val :=
  canonicalTableau _ (child_card a)

def block {N r : ℕ} (hr : r≤N) : PermN (N-r) × PermN r →* PermN N :=
  ((finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hr))).permCongrHom).toMonoidHom.comp
    (Equiv.Perm.sumCongrHom _ _)

def restrictedStair (m r : ℕ) (hr : r≤(staircase m).card) :
    Representation ℂ (PermN ((staircase m).card-r) × PermN r) (Specht (stairTableau m)) :=
  (spechtRep (stairTableau m)).comp (block hr)

def restrictedLine (a b : ℕ) : Representation ℂ (PermN a × PermN b) ℂ :=
  (testLine a true).comp (MonoidHom.fst _ _)

def restrictedRank (m r : ℕ) (hr : r≤(staircase m).card) (sgn : Bool) :=
  Module.finrank ℂ (Representation.IntertwiningMap (restrictedLine ((staircase m).card-r) r)
    (signedSquare (restrictedStair m r hr) sgn).toRepresentation)

def branchTerm {m r : ℕ} (a : Level m r) (b : Nat.Partition r) : ℂ :=
  (skewWeight a b:ℂ)*indicator (leftTableau a) true*indicator (partitionTableau b) false

/-- The remaining input is the classical LR character decomposition of the
plain restriction, prior to forming *any* tensor square or flip. -/
def SkewBranchExpansion (m r : ℕ) (hr : r≤(staircase m).card) : Prop :=
  ∀u,(restrictedStair m r hr).character u=∑a : Level m r,∑b : Nat.Partition r,
     (skewWeight a b:ℂ)*(spechtRep (leftTableau a)).character u.1*(spechtRep (partitionTableau b)).character u.2

lemma restricted_indicator {m r : ℕ} (hr : r≤(staircase m).card) :
    (restrictedRank m r hr true:ℂ)-(restrictedRank m r hr false:ℂ) =
    chiAvg (fun u=>(restrictedStair m r hr).character (u^2)*lineWeight true u.1) := by
  let : Invertible (Nat.card (PermN ((staircase m).card-r) × PermN r):ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have eval (u : PermN ((staircase m).card-r) × PermN r) :
      (restrictedLine ((staircase m).card-r) r).character u⁻¹=lineWeight true u.1 :=
    (line_character true u.1⁻¹).trans (line_inverse true u.1)
  unfold restrictedRank chiAvg
  rw [signedSquare_intertwining_rank,signedSquare_intertwining_rank,←mul_sub,←Finset.sum_sub_distrib]
  congr 1;apply Finset.sum_congr rfl;intro g _
  simp only [flipSign,ite_true,Bool.false_eq_true,ite_false,eval]
  ring

lemma trace_factorization {m r : ℕ} (hr : r≤(staircase m).card) (E : SkewBranchExpansion m r hr) :
    (restrictedRank m r hr true:ℂ)-(restrictedRank m r hr false:ℂ) =
      ∑a : Level m r,∑b : Nat.Partition r,branchTerm a b := by
  rw [restricted_indicator]
  conv_lhs =>
    arg 1
    intro u
    rw [E (u^2)]
    simp only [Finset.sum_mul]
  rw [avg_sum];apply Finset.sum_congr rfl;intro a _
  rw [avg_sum];apply Finset.sum_congr rfl;intro b _
  calc
    _ = chiAvg (fun u : PermN ((staircase m).card-r) × PermN r=> (skewWeight a b:ℂ)*(((spechtRep (leftTableau a)).character (u.1^2)*lineWeight true u.1)*
                ((spechtRep (partitionTableau b)).character (u.2^2)*lineWeight false u.2))) := by
        apply congrArg chiAvg;funext u
        have X : (u^2).1=u.1^2 := rfl
        have Y : (u^2).2=u.2^2 := rfl
        simp only [X,Y,lineWeight,Bool.false_eq_true,ite_false,ite_true];ring
    _ = _ := by
      rw [avg_scale]
      have S := avg_separate
        (fun g : PermN ((staircase m).card-r) => (spechtRep (leftTableau a)).character (g^2)*lineWeight true g)
        (fun g : PermN r => (spechtRep (partitionTableau b)).character (g^2)*lineWeight false g)
      exact (congrArg (fun z : ℂ => (skewWeight a b:ℂ)*z) S).trans (mul_assoc _ _ _).symm

lemma terms_norm {m r : ℕ} (a : Level m r) (b : Nat.Partition r) : ‖branchTerm a b‖≤(skewWeight a b:ℝ) := by
  unfold branchTerm
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (indicator_norm_le _ _) (by positivity))
    (norm_nonneg _)).trans
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (indicator_norm_le (partitionTableau b) false) (show (0:ℝ)≤skewWeight a b by positivity)

theorem restricted_diff_bound {m r : ℕ} (hr : r≤(staircase m).card) (E : SkewBranchExpansion m r hr) :
    ‖(restrictedRank m r hr true:ℂ)-(restrictedRank m r hr false:ℂ)‖≤(trueLayer m r:ℝ) := by
  rw [trace_factorization hr E]
  rw [←Fintype.sum_subtype_add_sum_subtype (fun a : Level m r=>a.val.transpose=a.val)]
  have zero : (∑a : {a : Level m r // ¬a.val.transpose=a.val},∑b : Nat.Partition r,branchTerm a.val b)=0 := by
    apply Finset.sum_eq_zero;intro a _;apply Finset.sum_eq_zero;intro b _
    simp [branchTerm,indicator_vanish (leftTableau a.val) a.property]
  rw [zero,add_zero]
  change ‖∑a : SelfAt m r,∑b : Nat.Partition r,branchTerm a.val b‖≤_
  calc
    _ ≤ ∑a : SelfAt m r,‖∑b : Nat.Partition r,branchTerm a.val b‖ := norm_sum_le _ _
    _ ≤ ∑a : SelfAt m r,∑b : Nat.Partition r,(skewWeight a.val b:ℝ) := by
      apply Finset.sum_le_sum;intro a _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _=>terms_norm a.val b))
    _ = _ := by simp [trueLayer]

#print axioms trace_factorization
#print axioms restricted_diff_bound
end
end KiwiLean.S0047.CriticalHook
