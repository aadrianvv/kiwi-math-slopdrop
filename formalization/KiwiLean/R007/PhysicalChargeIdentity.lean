import KiwiLean.R007.PhysicalSizeReserve
/-! An observable-level identity for the same selected physical
letters. Any linear physical statistic splits into a statistic of
all residual information and an explicitly known linear statistic
of the independent minima. Applied to the two true sizes, this is
the triangular integer charge matrix, not a surrogate covariance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open Finset Set

theorem sum_selected_outside {r d:ℕ} (e:Fin r ↪ Fin d) (x:Fin d→ℤ):
    (∑j:Fin d,x j)=(∑i:Fin r,x (e i))+(∑k:OffSites e,x k.val) := by
  classical
  let : Fintype (Set.range e):=Subtype.fintype (fun j:Fin d=>j∈Set.range e)
  let en:=Equiv.ofInjective e e.injective
  have E: (∑i:Fin r,x (e i))=∑j:Set.range e,x j.val:=
    en.sum_comp (fun j:Set.range e=>x j.val)
  rw [E]
  exact (Fintype.sum_subtype_add_sum_subtype (fun j=>j∈Set.range e) x).symm

abbrev ResPair {r d f:ℕ} (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f):=
  ((OffSites e→ℕ)×(OffSites b→ℕ))×(Fin r→ℤ)

def linearPair {d f:ℕ} (w:Fin d→ℤ) (t:Fin f→ℤ) (x:(Fin d→ℕ)×(Fin f→ℕ)):ℤ:=
  ∑i,w i*(x.1 i:ℤ)+∑j,t j*(x.2 j:ℤ)
def residualLinear {r d f:ℕ} (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f)
    (w:Fin d→ℤ) (t:Fin f→ℤ) (z:ResPair e b):ℤ:=by
  classical
  exact ((∑j:OffSites e,w j.val*(z.1.1 j:ℤ))+(∑j:OffSites b,t j.val*(z.1.2 j:ℤ)))+
    (∑i:Fin r,(w (e i)*((z.2 i).toNat:ℤ)+t (b i)*((-z.2 i).toNat:ℤ)))
theorem linear_peel {r d f:ℕ} (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f)
    (w:Fin d→ℤ) (t:Fin f→ℤ) (x:(Fin d→ℕ)×(Fin f→ℕ)):
    linearPair w t x=residualLinear e b w t (peelWingPair e b x).1+
       ∑i:Fin r,(w (e i)+t (b i))*((peelWingPair e b x).2 i:ℤ) := by
  classical
  unfold linearPair residualLinear
  rw [sum_selected_outside e (fun j=>w j*(x.1 j:ℤ)),sum_selected_outside b (fun j=>t j*(x.2 j:ℤ))]
  dsimp only [peelWingPair]
  have J:(∑i:Fin r,w (e i)*(x.1 (e i):ℤ))+(∑i:Fin r,t (b i)*(x.2 (b i):ℤ))=
    (∑i:Fin r,(w (e i)*((↑(x.1 (e i)):ℤ)-↑(x.2 (b i))).toNat+t (b i)*(-((↑(x.1 (e i)):ℤ)-↑(x.2 (b i)))).toNat))+
    (∑i:Fin r,(w (e i)+t (b i))*(min (x.1 (e i)) (x.2 (b i)):ℤ)):=by
    simp only [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    let a:=x.1 (e i);let u:=x.2 (b i)
    have A:(a:ℤ)=((a-u:ℤ).toNat:ℤ)+(min a u:ℤ):=by omega
    have B:(u:ℤ)=((-(a-u:ℤ)).toNat:ℤ)+(min a u:ℤ):=by omega
    linear_combination w (e i)*A+t (b i)*B
  push_cast
  linarith only [J]

def physicalWeight {d:ℕ} (i:Fin d):ℤ:=i.val+1
def baseFirst {r s d f:ℕ} (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f) (g:Fin s ↪ Fin d) (h:Fin s ↪ Fin f)
    (z:ResPair e b × ResPair g h):ℤ:=
  (d:ℤ)^2+residualLinear e b physicalWeight 0 z.1+residualLinear g h physicalWeight 0 z.2
def baseSecond {r s d f:ℕ} (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f) (g:Fin s ↪ Fin d) (h:Fin s ↪ Fin f)
    (z:ResPair e b × ResPair g h):ℤ:=
  (f:ℤ)^2+residualLinear e b 0 physicalWeight z.1+residualLinear g h 0 physicalWeight z.2

private theorem area_first {d f:ℕ} (x:ArrayPair d × ArrayPair f):
    (sizeOfArrays d x.1:ℤ)=(d:ℤ)^2+linearPair physicalWeight 0 (x.1.1,x.2.1)+linearPair physicalWeight 0 (x.1.2,x.2.2):=by
  simp [sizeOfArrays,arrayMass,linearPair,physicalWeight,Nat.cast_sum,Nat.cast_mul]
private theorem area_second {d f:ℕ} (x:ArrayPair d × ArrayPair f):
    (sizeOfArrays f x.2:ℤ)=(f:ℤ)^2+linearPair 0 physicalWeight (x.1.1,x.2.1)+linearPair 0 physicalWeight (x.1.2,x.2.2):=by
  simp [sizeOfArrays,arrayMass,linearPair,physicalWeight,Nat.cast_sum,Nat.cast_mul]

theorem actual_two_sizes {r s d f:ℕ} (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f) (g:Fin s ↪ Fin d)
    (h:Fin s ↪ Fin f) (u:Fin r→ℕ) (v:Fin s→ℕ) (c:ℕ)
    (E:∀i,(e i).val+1=c*u i) (B:∀i,(b i).val+1=(c+1)*u i)
    (G:∀j,(g j).val+1=v j) (H:∀j,(h j).val+1=v j) (x:ArrayPair d × ArrayPair f):
    let y:=peelWingPair e b (x.1.1,x.2.1)
    let z:=peelWingPair g h (x.1.2,x.2.2)
    ((sizeOfArrays d x.1:ℤ)=baseFirst e b g h (y.1,z.1)+(c:ℤ)*integerCharge u y.2+integerCharge v z.2) ∧
    ((sizeOfArrays f x.2:ℤ)=baseSecond e b g h (y.1,z.1)+((c:ℤ)+1)*integerCharge u y.2+integerCharge v z.2) := by
  intro y z
  have e' (i):physicalWeight (e i)=(c:ℤ)*(u i:ℤ):=by unfold physicalWeight;exact_mod_cast E i
  have b' (i):physicalWeight (b i)=((c:ℤ)+1)*(u i:ℤ):=by unfold physicalWeight;exact_mod_cast B i
  have g' (j):physicalWeight (g j)=(v j:ℤ):=by unfold physicalWeight;exact_mod_cast G j
  have h' (j):physicalWeight (h j)=(v j:ℤ):=by unfold physicalWeight;exact_mod_cast H j
  constructor
  · rw [area_first,linear_peel e b physicalWeight 0,linear_peel g h physicalWeight 0]
    simp only [Pi.zero_apply,add_zero,e',g',mul_assoc,←mul_sum]
    unfold baseFirst integerCharge
    ring
  · rw [area_second,linear_peel e b 0 physicalWeight,linear_peel g h 0 physicalWeight]
    simp only [Pi.zero_apply,zero_add,b',h',mul_assoc,←mul_sum]
    unfold baseSecond integerCharge
    ring

#print axioms linear_peel
#print axioms actual_two_sizes
end KiwiLean.R007.BlockFourier
