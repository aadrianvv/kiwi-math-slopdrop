import KiwiLean.R007.NormalizedEndpoints
/-! Genuine finite, same-area switching on each Durfee side. The
marked transformation retains the marked index. Its inverse is unique
when it exists, but not every target mark has a conjugate-dominated
predecessor; hence the conclusion is an inequality. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Finset

abbrev Fiber (n d:ℕ):= {v:ArrayPair d // sizeOfArrays d v=n}
instance (n d:ℕ):Finite (Fiber n d):=Finite.of_equiv _ (sizedSideArrays n d)

def inc {d:ℕ} (j:Fin d) (t:ℕ) (x:Fin d→ℕ):Fin d→ℕ:=fun i=>x i+(if i=j then t else 0)
def dec {d:ℕ} (j:Fin d) (t:ℕ) (x:Fin d→ℕ):Fin d→ℕ:=fun i=>x i-(if i=j then t else 0)
def move {d:ℕ} (j:Fin d) (t:ℕ) (v:ArrayPair d):ArrayPair d:=(dec j t v.1, inc j t v.2)

theorem inc_dec {d:ℕ} (j:Fin d) (t:ℕ) (x:Fin d→ℕ) (pos:t≤x j):
    inc j t (dec j t x)=x := by
  funext i;by_cases e:i=j
  · subst i;simp [inc,dec,Nat.sub_add_cancel pos]
  · simp [inc,dec,e]

theorem dec_inc {d:ℕ} (j:Fin d) (t:ℕ) (x:Fin d→ℕ):
    dec j t (inc j t x)=x := by
  funext i;simp [inc,dec]

theorem weighted_inc {d:ℕ} (j:Fin d) (t:ℕ) (x w:Fin d→ℕ):
    (∑i,w i*inc j t x i)=(∑i,w i*x i)+w j*t := by
  simp [inc,mul_add,sum_add_distrib,mul_ite]

theorem weighted_dec {d:ℕ} (j:Fin d) (t:ℕ) (x w:Fin d→ℕ) (pos:t≤x j):
    (∑i,w i*dec j t x i)+w j*t=∑i,w i*x i := by
  rw [←weighted_inc,inc_dec j t x pos]

theorem move_area {d:ℕ} (j:Fin d) (t:ℕ) (v:ArrayPair d) (pos:t≤v.1 j):
    sizeOfArrays d (move j t v)=sizeOfArrays d v := by
  have E:=weighted_dec j t v.1 (fun i=>i.val+1) pos
  change d^2+(∑i:Fin d,(i.val+1)*dec j t v.1 i)+(∑i:Fin d,(i.val+1)*inc j t v.2 i)=
    d^2+(∑i:Fin d,(i.val+1)*v.1 i)+(∑i:Fin d,(i.val+1)*v.2 i)
  rw [weighted_inc];omega

theorem move_all_cuts {d:ℕ} (j:Fin d) (t:ℕ) (v:ArrayPair d)
    (bj:d≤2*(j.val+1)) (pos:t≤v.1 j) (good:gapTests (fun _=>0) ⟨d,v⟩):
    gapTests (fun k=>t*k) ⟨d,move j t v⟩ := by
  intro k hk
  have old:cappedMass k v.1≤cappedMass k v.2 := by simpa using good k hk
  change k≤d at hk
  have M:k≤2*min k (j.val+1):=by
    by_cases h:k≤j.val+1
    · rw [min_eq_left h];omega
    · rw [min_eq_right (by omega:j.val+1≤k)];omega
  have B:=Nat.mul_le_mul_right t M
  have E:=weighted_dec j t v.1 (fun i=>min k (i.val+1)) pos
  change (∑i,min k (i.val+1)*dec j t v.1 i)+t*k≤∑i,min k (i.val+1)*inc j t v.2 i
  rw [weighted_inc]
  unfold cappedMass at old
  rw [Nat.mul_assoc] at B
  rw [Nat.mul_comm t k]
  omega

def Prior {n d:ℕ} (w:Fiber n d):Prop:=gapTests (fun _=>0) ⟨d,w.val⟩
def Robust {n d:ℕ} (t:ℕ) (w:Fiber n d):Prop:=gapTests (fun k=>t*k) ⟨d,w.val⟩
def Late {d:ℕ} (j:Fin d):Prop:=d≤2*(j.val+1)
def Source (n d t:ℕ):= {z:Fiber n d × Fin d // Prior z.1 ∧ Late z.2 ∧ t≤z.1.val.1 z.2}
def Target (n d t:ℕ):= {z:Fiber n d × Fin d // Robust t z.1 ∧ Late z.2 ∧ t≤z.1.val.2 z.2}

def forward {n d t:ℕ} (z:Source n d t):Target n d t :=
  let v:=z.val.1.val
  let j:=z.val.2
  let x:Fiber n d:=⟨move j t v,(move_area j t v z.property.2.2).trans z.val.1.property⟩
  ⟨(x,j),move_all_cuts j t v z.property.2.1 z.property.2.2 z.property.1,z.property.2.1,
    by change t ≤ inc j t v.2 j;simp [inc]⟩

theorem forward_injective (n d t:ℕ): Function.Injective (@forward n d t) := by
  rintro ⟨⟨⟨v,hv⟩,j⟩,hs⟩ ⟨⟨⟨w,hw⟩,j'⟩,hs'⟩ e
  have H := congrArg (fun z:Target n d t=>z.val.2) e
  change j=j' at H;subst j'
  have F := congrArg (fun z:Target n d t=>
      (inc z.val.2 t z.val.1.val.1,dec z.val.2 t z.val.1.val.2)) e
  change (inc j t (dec j t v.1),dec j t (inc j t v.2))=
    (inc j t (dec j t w.1),dec j t (inc j t w.2)) at F
  rw [inc_dec j t v.1 hs.2.2,inc_dec j t w.1 hs'.2.2,dec_inc,dec_inc] at F
  have E:v=w:=F
  subst w;rfl

/-- Exact edge double-counting inequality, for every area, side and
margin t; t=1 at even area uses exactly the graphical correction. -/
theorem marked_edges_le (n d t:ℕ):Nat.card (Source n d t)≤Nat.card (Target n d t) := by
  let : Finite (Target n d t):=by unfold Target;infer_instance
  exact Nat.card_le_card_of_injective _ (forward_injective n d t)

#print axioms move_all_cuts
#print axioms marked_edges_le
end KiwiLean.R007.Switch
