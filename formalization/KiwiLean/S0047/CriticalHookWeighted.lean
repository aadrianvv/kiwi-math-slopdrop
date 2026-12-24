import KiwiLean.S0047.CriticalHookOrdinaryLayer
import KiwiLean.S0047.CriticalHookEnvelope

/-! Multiplicity computations factor through the *ordinary character* alone.
The literal skew module and its LR tableau interpretation may therefore be
verified separately: these estimates do not assume they agree. -/
namespace KiwiLean.S0047.CriticalHook.Weighted
open OAI.Saxl Finset
noncomputable section
open scoped Classical
variable {m r:ℕ}
abbrev Row (m r:ℕ) := Level m r→Nat.Partition r→ℕ

def Expansion (W:Row m r) (hr:r≤(staircase m).card) : Prop :=
  ∀u,(restrictedStair m r hr).character u=∑a:Level m r,∑b:Nat.Partition r,
     (W a b:ℂ)*(spechtRep (leftTableau a)).character u.1*(spechtRep (partitionTableau b)).character u.2

def terms (W:Row m r) (a:Level m r) (b:Nat.Partition r):ℂ:=
  (W a b:ℂ)*indicator (leftTableau a) true*indicator (partitionTableau b) false

def selfLayer (W:Row m r) : ℕ := ∑a:SelfAt m r,∑b:Nat.Partition r,W a.val b

def ordinary (W:Row m r) : ℕ := ∑a:Level m r,∑b:Nat.Partition r,W a b*W a b.conjugate

lemma trace (W:Row m r) (hr : r≤(staircase m).card) (E : Expansion W hr) :
    (restrictedRank m r hr true:ℂ)-(restrictedRank m r hr false:ℂ) =
      ∑a : Level m r,∑b : Nat.Partition r,terms W a b := by
  rw [restricted_indicator]
  conv_lhs =>
    arg 1
    intro u
    rw [E (u^2)]
    simp only [Finset.sum_mul]
  rw [avg_sum];apply Finset.sum_congr rfl;intro a _
  rw [avg_sum];apply Finset.sum_congr rfl;intro b _
  calc
    _ = chiAvg (fun u : PermN ((staircase m).card-r) × PermN r=> (W a b:ℂ)*(((spechtRep (leftTableau a)).character (u.1^2)*lineWeight true u.1)*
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
      exact (congrArg (fun z : ℂ => (W a b:ℂ)*z) S).trans (mul_assoc _ _ _).symm

lemma norm_term (W:Row m r) (a : Level m r) (b : Nat.Partition r) : ‖terms W a b‖≤(W a b:ℝ) := by
  unfold terms
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (indicator_norm_le _ _) (by positivity))
    (norm_nonneg _)).trans
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (indicator_norm_le (partitionTableau b) false) (show (0:ℝ)≤W a b by positivity)

theorem trace_le (W:Row m r) (hr : r≤(staircase m).card) (E : Expansion W hr) :
    ‖(restrictedRank m r hr true:ℂ)-(restrictedRank m r hr false:ℂ)‖≤(selfLayer W:ℝ) := by
  rw [trace W hr E]
  rw [←Fintype.sum_subtype_add_sum_subtype (fun a : Level m r=>a.val.transpose=a.val)]
  have zero : (∑a : {a : Level m r // ¬a.val.transpose=a.val},∑b : Nat.Partition r,terms W a.val b)=0 := by
    apply Finset.sum_eq_zero;intro a _;apply Finset.sum_eq_zero;intro b _
    simp [terms,indicator_vanish (leftTableau a.val) a.property]
  rw [zero,add_zero]
  change ‖∑a : SelfAt m r,∑b : Nat.Partition r,terms W a.val b‖≤_
  calc
    _ ≤ ∑a : SelfAt m r,‖∑b : Nat.Partition r,terms W a.val b‖ := norm_sum_le _ _
    _ ≤ ∑a : SelfAt m r,∑b : Nat.Partition r,(W a.val b:ℝ) := by
      apply Finset.sum_le_sum;intro a _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _=>norm_term W a.val b))
    _ = _ := by simp [selfLayer]


theorem plain (W:Row m r) (hr : r≤(staircase m).card) (E : Expansion W hr) :
    restrictedRank m r hr true+restrictedRank m r hr false=ordinary W := by
  let I:= Level m r × Nat.Partition r
  let c (i:I) := (W i.1 i.2 : ℂ)
  let A (i:I) := (spechtRep (leftTableau i.1)).character
  let B (i:I) := (spechtRep (partitionTableau i.2)).character
  let mate (i:I) : I := (i.1,i.2.conjugate)
  have matrix (i j:I) :
      chiAvg (fun g=>A i g*A j g*lineWeight false g)*chiAvg (fun g=>B i g*B j g*lineWeight true g) =
      if j=mate i then (1:ℂ) else 0 := by
    change chiAvg (fun g=>(spechtRep _).character g*(spechtRep _).character g*lineWeight false g) *
      chiAvg (fun g=>(spechtRep _).character g*(spechtRep _).character g*lineWeight true g) = _
    rw [right_pair,right_pair]
    have L : i.1.val=j.1.val ↔ j.1=i.1 := ⟨fun e=>Subtype.ext e.symm,fun e=>congrArg Subtype.val e.symm⟩
    simp only [Bool.false_eq_true,ite_false,ite_true,L,transpose_delta]
    by_cases h1:j.1=i.1 <;> by_cases h2:j.2=i.2.conjugate
    · have h3:j=mate i:=Prod.ext h1 h2;simp only [ite_eq_left h1,ite_eq_left h2,ite_eq_left h3,mul_one]
    · have h3:j≠mate i:=fun ee=>h2 (congrArg Prod.snd ee);simp [h1,h2,h3]
    · have h3:j≠mate i:=fun ee=>h1 (show j.1 = (mate i).1 from congrArg Prod.fst ee);simp [h1,h2,h3]
    · have h3:j≠mate i:=fun ee=>h1 (show j.1 = (mate i).1 from congrArg Prod.fst ee);simp [h1,h2,h3]
  have weights (u:PermN ((staircase m).card-r) × PermN r) :
      (restrictedStair m r hr).character u=∑i:I,c i*A i u.1*B i u.2 := by
    rw [E u,Fintype.sum_prod_type]
  have T : (restrictedRank m r hr true:ℂ)+(restrictedRank m r hr false:ℂ)=
       ∑i:I,c i*c (mate i) := by
    calc
      _ = chiAvg (fun u:PermN ((staircase m).card-r) × PermN r=>
            (∑i:I,c i*A i u.1*B i u.2)^2*(lineWeight false u.1*lineWeight true u.2)) := by
          rw [actual_plain_restriction]
          apply congrArg chiAvg;funext u;rw [weights u];simp [lineWeight]
      _ = ∑i:I,∑j:I,(c i*c j)*(if j=mate i then 1 else 0) := by
          rw [average_of_sq_sum]
          apply Finset.sum_congr rfl;intro i _
          apply Finset.sum_congr rfl;intro j _;rw [matrix]
      _ = _ := by
        apply Finset.sum_congr rfl;intro i _
        rw [Finset.sum_eq_single (mate i)]
        · simp
        · intro j _ h; simp [h]
        · simp
  simp only [I,Fintype.sum_prod_type,c,mate] at T
  unfold ordinary
  exact_mod_cast T


theorem trace_envelope (W:Row m r) (hr:r≤(staircase m).card) (E:Expansion W hr)
    (bounds:∀a b,W a b≤spechtDim b) :
  ‖(restrictedRank m r hr true:ℂ)-(restrictedRank m r hr false:ℂ)‖≤(dimensionEnvelope m r:ℝ) := by
  apply (trace_le W hr E).trans;apply Nat.cast_le.mpr
  calc
    _≤∑_a:SelfAt m r,∑b:Nat.Partition r,spechtDim b :=
      Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>bounds a.val b))
    _=_:=by simp [dimensionEnvelope,Nat.mul_comm]

#print axioms trace_envelope
#print axioms plain
end
end KiwiLean.S0047.CriticalHook.Weighted
