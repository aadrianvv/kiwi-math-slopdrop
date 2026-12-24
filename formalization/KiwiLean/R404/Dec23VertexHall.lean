import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic
/-! An elementary finite *vertex* Menger argument for a directed board,
allowing intersecting terminal sets and length-zero walks. A Hall matching
on the sites plus k marked auxiliary vertices is a permutation; cutting
its orbits at the marked vertices recovers mutually vertex-disjoint tracks. -/
noncomputable section
namespace KiwiLean.R404.VertexMenger
open Set Function Relation
open scoped Classical

structure Track {V:Type*}(E:V→V→Prop)(A B:Set V) where
  len : ℕ
  site : ℕ→V
  first : site 0∈A
  last : site len∈B
  step : ∀j<len,site j=site (j+1) ∨ E (site j) (site (j+1))

def Track.used {V:Type*}{E:V→V→Prop}{A B:Set V}(t:Track E A B):Set V:=
  {x|∃n≤t.len,t.site n=x}

def Packs {V:Type*}(k:ℕ)(E:V→V→Prop)(A B:Set V):Prop:=
  ∃P:Fin k→Track E A B,Pairwise (Disjoint on (fun i=>(P i).used))

def survives {V:Type*}(k:ℕ)(E:V→V→Prop)(A B:Set V):Prop:=
  ∀Z:Finset V,Z.card<k→∃P:Track E A B,Disjoint P.used (Z:Set V)

def arrow {V:Type*}(k:ℕ)(E:V→V→Prop)(A B:Set V):Fin k⊕V→Fin k⊕V→Prop
  | .inl _,.inl _=>False
  | .inl _,.inr x=>x∈A
  | .inr x,.inl _=>x∈B
  | .inr x,.inr y=>x=y ∨ E x y

theorem hall_from_survival {V:Type*}[Fintype V]{E:V→V→Prop}{A B:Set V}{k:ℕ}(H:survives k E A B):
    ∃f:Fin k⊕V→Fin k⊕V,Injective f ∧ ∀x,arrow k E A B x (f x):=by
  let T:=Fin k⊕V
  let adj(x:T):Finset T:=Finset.univ.filter (arrow k E A B x)
  obtain ⟨f,inj,ok⟩:= (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp (by
    intro S
    let N:=S.biUnion adj
    have mem {x y:T}(hx:x∈S)(e:arrow k E A B x y):y∈N:=
      Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    have keep:S.toRight⊆N.toRight:=by
      intro x hx;apply Finset.mem_toRight.mpr
      exact mem (Finset.mem_toRight.mp hx) (Or.inl rfl)
    have size:=Finset.card_le_card keep
    have cap:S.toLeft.card≤k:=by simpa only [Fintype.card_fin] using Finset.card_le_univ S.toLeft
    have c0:=S.card_toLeft_add_card_toRight
    have c1:=N.card_toLeft_add_card_toRight
    change S.card≤N.card
    by_contra! contra
    have pos:0<S.toLeft.card:=by omega
    obtain ⟨i,ii⟩:=Finset.card_pos.mp pos
    let Z:=N.toRight\S.toRight
    have zl:Z.card<k:=by rw [show Z=N.toRight\S.toRight from rfl,Finset.card_sdiff_of_subset keep];omega
    obtain ⟨P,avoid⟩:=H Z zl
    have nz(n:ℕ)(nb:n≤P.len):P.site n∉Z:=fun hit=>Set.disjoint_left.mp avoid ⟨n,nb,rfl⟩ hit
    have stay(n:ℕ)(nb:n≤P.len):P.site n∈S.toRight:=by
      induction n with
      | zero=>
        have inN:=Finset.mem_toRight.mpr (mem (Finset.mem_toLeft.mp ii) (y:=Sum.inr (P.site 0)) P.first)
        by_contra out;exact nz 0 nb (Finset.mem_sdiff.mpr ⟨inN,out⟩)
      | succ n ih=>
        have prev:=ih (by omega)
        have inN:=Finset.mem_toRight.mpr (mem (Finset.mem_toRight.mp prev) (y:=Sum.inr (P.site (n+1))) (P.step n (by omega)))
        by_contra out;exact nz _ nb (Finset.mem_sdiff.mpr ⟨inN,out⟩)
    have all:N.toLeft=Finset.univ:=Finset.eq_univ_of_forall (fun i=>Finset.mem_toLeft.mpr
      (mem (Finset.mem_toRight.mp (stay P.len le_rfl)) (y:=Sum.inl i) P.last))
    have full:N.toLeft.card=k:=by rw [all,Finset.card_univ,Fintype.card_fin]
    omega)
  exact ⟨f,inj,fun x=>(Finset.mem_filter.mp (ok x)).2⟩

#print axioms hall_from_survival
end KiwiLean.R404.VertexMenger