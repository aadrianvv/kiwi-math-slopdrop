import KiwiLean.R007.MarkedSwitch
/-! An actual smaller configuration is injected into the target
size's robust graphical cuts plus a mark bounded by n. The mark
records precisely the mass placed in the favorable singleton count. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Finset

def pad {d:ℕ} (hd:0<d) (r:ℕ) (v:ArrayPair d):ArrayPair d :=
  (v.1,inc ⟨0,hd⟩ r v.2)

theorem pad_area {d:ℕ} (hd:0<d) (r:ℕ) (v:ArrayPair d):
    sizeOfArrays d (pad hd r v)=sizeOfArrays d v+r := by
  change d^2+(∑i:Fin d,(i.val+1)*v.1 i)+(∑i:Fin d,(i.val+1)*inc ⟨0,hd⟩ r v.2 i) =
    d^2+(∑i:Fin d,(i.val+1)*v.1 i)+(∑i:Fin d,(i.val+1)*v.2 i)+r
  rw [weighted_inc]
  simp [Nat.add_assoc]

theorem pad_cut {d:ℕ} (hd:0<d) (r k:ℕ) (v:ArrayPair d):
    cappedMass k (pad hd r v).2=cappedMass k v.2+min k 1*r :=
  weighted_inc _ _ _ _

theorem pad_cuts {d:ℕ} (hd:0<d) (r B:ℕ) (hr:B+d≤r) (v:ArrayPair d)
    (h:∀k≤d,cappedMass k v.1≤cappedMass k v.2+B):
    gapTests id ⟨d,pad hd r v⟩ := by
  intro k hk
  change k≤d at hk
  change cappedMass k v.1+k≤cappedMass k (pad hd r v).2
  rw [pad_cut]
  cases k with
  | zero => simp [cappedMass]
  | succ k =>
    rw [min_eq_right (by omega:1≤k+1),one_mul]
    have := h (k+1) hk
    omega

theorem pad_injective {d:ℕ} (hd:0<d) (r:ℕ) : Function.Injective (pad hd r) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  have E:=congrArg Prod.fst h
  have F:=congrArg Prod.snd h
  change x=x' at E
  change inc ⟨0,hd⟩ r y=inc ⟨0,hd⟩ r y' at F
  apply @Prod.ext _ _ (x,y) (x',y') E
  funext i
  exact Nat.add_right_cancel (congrFun F i)

def PaddingSource (n d B:ℕ):= {v:ArrayPair d //
  sizeOfArrays d v≤n ∧ B+d≤n-sizeOfArrays d v ∧
  ∀k≤d,cappedMass k v.1≤cappedMass k v.2+B}
def PaddingTarget (n d:ℕ):=Fin (n+1) × {w:Fiber n d // gapTests id ⟨d,w.val⟩}

def padMarked {d n B:ℕ} (hd:0<d) (x:PaddingSource n d B):PaddingTarget n d :=
  let v:=x.val
  let r:=n-sizeOfArrays d v
  let w:Fiber n d:=⟨pad hd r v,by rw [pad_area];exact Nat.add_sub_of_le x.property.1⟩
  (⟨r,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩,⟨w,pad_cuts hd r B x.property.2.1 v x.property.2.2⟩)

theorem padMarked_injective {n d B:ℕ} (hd:0<d):Function.Injective (@padMarked d n B hd) := by
  intro x y he
  have E:=congrArg (fun z:PaddingTarget n d=>z.1.val) he
  have F:=congrArg (fun z:PaddingTarget n d=>z.2.val.val) he
  change n-sizeOfArrays d x.val=n-sizeOfArrays d y.val at E
  change pad hd (n-sizeOfArrays d x.val) x.val=pad hd (n-sizeOfArrays d y.val) y.val at F
  rw [←E] at F
  exact Subtype.ext (pad_injective hd _ F)

/-- Exact finite multiplicity n+1 suffices. -/
theorem smaller_to_graphical_count (n d B:ℕ) (hd:0<d) :
    Nat.card (PaddingSource n d B)≤(n+1)*Nat.card {w:Fiber n d // gapTests id ⟨d,w.val⟩} := by
  let : Finite (PaddingTarget n d):=by unfold PaddingTarget;infer_instance
  calc
    _ ≤ Nat.card (PaddingTarget n d) := Nat.card_le_card_of_injective _ (padMarked_injective hd)
    _ = _ := by simp [PaddingTarget,Nat.card_prod]

#print axioms pad_cuts
#print axioms smaller_to_graphical_count
end KiwiLean.R007.Switch

