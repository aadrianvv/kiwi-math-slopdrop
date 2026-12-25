import KiwiLean.R404.Dec25CorridorSeamOracle

/-! The seam certificate is a single fixed finite Boolean read shared by
both meshes. It uses two direct room bits, two terminal bits per patch,
and at most one directed room bit per ordered pair of patches. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Relation
open scoped Classical
variable {ι : Type*}

abbrev Slot (ι : Type*) := Bool ⊕ (ι ⊕ (ι ⊕ (ι×ι)))

def initial (i : ι) : Slot ι := .inr (.inl i)
def terminal (i : ι) : Slot ι := .inr (.inr (.inl i))
def linkSlot (i j : ι) : Slot ι := .inr (.inr (.inr (i,j)))

def bits (W : Bool→Set Site) (P Q : Set Site) (patch : ι→Set Site)
    (side : ι→Bool) : Slot ι→Bool
  | .inl b => decide (across (W b) P Q)
  | .inr (.inl i) => decide (across (W (side i)) P (patch i))
  | .inr (.inr (.inl i)) => decide (across (W (!(side i))) (patch i) Q)
  | .inr (.inr (.inr (i,j))) => decide (across (W (side j)) (patch i) (patch j))

def hop (side : ι→Bool) (v : Slot ι→Bool) (i j : ι) : Prop :=
  side j= !(side i) ∧ v (linkSlot i j)=true

def accepts (side : ι→Bool) (v : Slot ι→Bool) : Prop :=
  (∃b,v (.inl b)=true) ∨ ∃i j,v (initial i)=true ∧ ReflTransGen (hop side v) i j ∧ v (terminal j)=true

private theorem traced {W : Bool→Set Site} {P Q : Set Site} {patch : ι→Set Site}
    {side : ι→Bool} {j : ι} : Reach W P patch side j ↔
    ∃i, bits W P Q patch side (initial i)=true ∧
       ReflTransGen (hop side (bits W P Q patch side)) i j := by
  constructor
  · intro h
    induction h with
    | start w => exact ⟨_,decide_eq_true w,.refl⟩
    | hop _ opp w ih =>
      obtain ⟨i,st,p⟩:=ih
      exact ⟨i,st,p.tail ⟨opp,decide_eq_true w⟩⟩
  rintro ⟨i,st,p⟩
  induction p with
  | refl => exact .start (of_decide_eq_true st)
  | tail _ e ih => exact .hop ih e.1 (of_decide_eq_true e.2)

theorem read_bits (W : Bool→Set Site) (P Q : Set Site) (patch : ι→Set Site) (side : ι→Bool) :
    read W P Q patch side ↔ accepts side (bits W P Q patch side) := by
  constructor
  · rintro (⟨b,w⟩|⟨j,h,w⟩)
    · exact .inl ⟨b,decide_eq_true w⟩
    obtain ⟨i,st,p⟩:=(traced (Q:=Q)).mp h
    exact .inr ⟨i,j,st,p,decide_eq_true w⟩
  rintro (⟨b,e⟩|⟨i,j,st,p,e⟩)
  · exact .inl ⟨b,of_decide_eq_true e⟩
  exact .inr ⟨j,(traced (Q:=Q)).mpr ⟨i,st,p⟩,of_decide_eq_true e⟩

theorem accepts_mono (side : ι→Bool) {v w : Slot ι→Bool}
    (inc : ∀j,v j=true → w j=true) (h : accepts side v) : accepts side w := by
  rcases h with ⟨b,e⟩|⟨i,j,l,chain,r⟩
  · exact .inl ⟨b,inc _ e⟩
  · exact .inr ⟨i,j,inc _ l,ReflTransGen.mono (fun _ _ H=>⟨H.1,inc _ H.2⟩) i j chain,inc _ r⟩

theorem slot_count [Fintype ι] : Fintype.card (Slot ι)=2+2*Fintype.card ι+(Fintype.card ι)^2 := by
  simp only [Slot,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod]
  ring

#print axioms read_bits
#print axioms accepts_mono
#print axioms slot_count
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
