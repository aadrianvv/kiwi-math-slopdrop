import KiwiLean.R404.Dec26WeightedSheet
/-! An effective obstruction criterion for a finite set of winding ports:
even when arbitrarily long paths are used, a reversible active weighted
network with no signed cycle has globally bounded sheet displacement.
Consequently any unbounded family of **genuine** cut-up witnesses detects
one of its finite positive programs. No bounded contour length assumption. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set
open scoped Classical BigOperators
noncomputable section

variable {ι κ:Type*} {L R:κ→ι}{w:κ→ℤ}{on:κ→Prop}
private theorem chain_sum {i j k:ι}{z t:ℤ}
    (p:Sheet L R w on i j z)(q:Sheet L R w on j k t):
    Sheet L R w on i k (z+t):=by
  induction q with
  | start => simpa using p
  | move e _ yes ih => simpa only [add_assoc] using Sheet.move e ih yes

def reversible (L R:κ→ι)(w:κ→ℤ)(on:κ→Prop):Prop:=
  ∀e,on e→∃f,on f ∧ L f=R e ∧ R f=L e ∧ w f= -w e

private theorem chain_back (rev:reversible L R w on) {i j:ι}{z:ℤ}
    (h:Sheet L R w on i j z):Sheet L R w on j i (-z):=by
  induction h with
  | start => simpa using (Sheet.start : Sheet L R w on i i 0)
  | @move z e _ yes ih =>
    obtain ⟨f,up,a,b,weight⟩:=rev e yes
    have step:Sheet L R w on (R e) (L e) (-w e):=by
      have u:Sheet L R w on (L f) (R f) (0+w f) := Sheet.move f .start up
      simpa only [a,b,weight,zero_add] using u
    convert chain_sum step ih using 1
    omega

/-- Absence of a winding loop makes displacement between two chosen
ports unique. Normalizing at one root of each connected component
gives a finite global family of offsets. -/
theorem sheet_potential [Nonempty ι] (rev:reversible L R w on)(none:¬loopVote L R w on):
    ∃v:ι→ℤ,∀{i j:ι}{z:ℤ},Sheet L R w on i j z→ z=v j-v i:=by
  classical
  let C:=fun i=>{j|∃t:ℤ,Sheet L R w on i j t}
  have me (i:ι):i∈C i:=⟨0,.start⟩
  let choosePort: Set ι→ι:=fun S=>if h:S.Nonempty then h.choose else Classical.choice inferInstance
  let base:=fun i=>choosePort (C i)
  have tip (i:ι):base i∈C i:=by
    have yes:(C i).Nonempty:=⟨i,me i⟩
    simp only [base,choosePort,dite_eq_left yes]
    exact yes.choose_spec
  have fromRoot (i:ι):∃t,Sheet L R w on (base i) i t:=by
    obtain ⟨t,p⟩:=tip i
    exact ⟨-t,chain_back rev p⟩
  let level:ι→ℤ:=fun i=>(fromRoot i).choose
  have leg (i:ι):Sheet L R w on (base i) i (level i):=(fromRoot i).choose_spec
  have same {i j:ι}{t:ℤ}(p:Sheet L R w on i j t):C i=C j:=by
    ext k
    constructor
    · rintro ⟨v,q⟩
      exact ⟨_,chain_sum (chain_back rev p) q⟩
    rintro ⟨v,q⟩
    exact ⟨_,chain_sum p q⟩
  refine ⟨level,?_⟩
  intro i j t s
  have eq:base i=base j:=congrArg choosePort (same s)
  have a:=chain_sum (leg i) s
  rw [eq] at a
  have cycle:=chain_sum a (chain_back rev (leg j))
  by_contra v
  exact none ⟨_,_,by omega,cycle⟩

theorem winding_from_unbounded_sewing [Fintype ι] [Nonempty ι]
    (rev:reversible L R w on)
    (many:∀K:ℤ,∃i j t,Sheet L R w on i j t ∧ K < |t|):loopVote L R w on:=by
  by_contra none
  obtain ⟨v,pot⟩:=sheet_potential rev none
  let B:=∑i,|v i|
  have bound (i:ι):|v i|≤B:=Finset.single_le_sum (f:=fun a=>|v a|)
    (fun a _=>abs_nonneg (v a)) (Finset.mem_univ i)
  obtain ⟨i,j,t,path,big⟩:=many (B+B)
  rw [pot path] at big
  have h:|v j-v i|≤|v j|+|v i|:=by
    rw [abs_le]
    constructor <;> linarith only [neg_abs_le (v j),le_abs_self (v j),neg_abs_le (v i),le_abs_self (v i)] 
  exact (not_lt_of_ge (h.trans (add_le_add (bound j) (bound i)))) big

#print axioms sheet_potential
#print axioms winding_from_unbounded_sewing
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
