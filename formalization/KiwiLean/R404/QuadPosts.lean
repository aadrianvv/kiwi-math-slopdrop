import KiwiLean.R404.QuadRoof

/-! One exterior open column on each side converts two
partial boundary segments into full shores. The one-unit offset
on the east accounts for the diagonal lattice edge. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

def cap (s : ℕ) (h l r x : ℤ) :=
  if x = (s:ℤ) then l else if x = 2*(s:ℤ) then r-1 else h

def slab (s : ℕ) (b : ℤ) := {x : Site | x ∈ attachmentRectangle s ∧ b-1 ≤ x.2}

def strip (s : ℕ) (b h : ℤ) :=
  {x : Site | (s:ℤ) < x.1 ∧ x.1 < 2*(s:ℤ) ∧ b ≤ x.2 ∧ x.2 ≤ h}

def posts (s : ℕ) (b h l r : ℤ) : Set Config :=
  {ω | ∃ x y : Site, x.1 = (s:ℤ)+1 ∧ x.2 ≤ l ∧ y.1 = 2*(s:ℤ)-1 ∧ y.2 ≤ r ∧
    Walk (strip s b h ∩ openSites ω) x y}

def wire (s : ℕ) (b : ℤ) (ω : Config) : Config := fun x =>
  if x.1 = (s:ℤ) ∨ x.1 = 2*(s:ℤ) then true else if x.2 < b then false else ω x

variable {s : ℕ} {b h l r : ℤ}

theorem wire_strip (low : -(3*(s:ℤ)) < b) (high : h ≤ 3*(s:ℤ)) (l r : ℤ) (ω : Config) :
    middleBand s ((slab s b \ roof s (cap s h l r)) ∩ openSites (wire s b ω)) =
      strip s b h ∩ openSites ω := by
  ext x
  by_cases mid : (s:ℤ) < x.1 ∧ x.1 < 2*(s:ℤ)
  · simp only [middleBand,slab,Set.mem_sdiff,roof,attachmentRectangle,Set.mem_prod,
      mem_Icc,strip,openSites,wire,cap,mem_inter_iff,Set.mem_ofPred_eq,
      mid.1.ne',mid.2.ne,false_or,ite_false]
    split <;> grind
  simp only [middleBand,mem_inter_iff,Set.mem_ofPred_eq,strip]
  exact iff_of_false (fun h => mid h.2) (fun h => mid ⟨h.1.1,h.1.2.1⟩)

theorem wired_post (big : 1 < s) (low : -(3*(s:ℤ)) < b) (high : h ≤ 3*(s:ℤ))
    (l r : ℤ) (ω : Config) :
    ω ∈ posts s b h l r ↔
      wire s b ω ∈ horizontal s (slab s b \ roof s (cap s h l r)) := by
  rw [horizontal_iff big (fun _ m => m.1.1)]
  unfold spans
  rw [wire_strip low high]
  constructor
  · rintro ⟨x,y,xl,xh,yr,yh,w⟩
    obtain ⟨_,_,a,c⟩ := w.1.1
    obtain ⟨_,_,d,e⟩ := w.target_mem.1
    refine ⟨(s,x.2),?_,(2*(s:ℤ),y.2-1),?_,rfl,rfl,x,y,?_,?_,w⟩
    · simp [slab,attachmentRectangle,roof,cap,openSites,wire]
      omega
    · have off : 2*(s:ℤ) ≠ s := by omega
      simp [slab,attachmentRectangle,roof,cap,openSites,wire,off]
      omega
    · exact Or.inl ⟨by simp [xl],rfl⟩
    exact Or.inr (Or.inr ⟨by dsimp;omega,by simp [yr]⟩)
  rintro ⟨a,ma,c,mc,west,east,x,y,ax,yc,w⟩
  have off : 2*(s:ℤ) ≠ s := by omega
  have al := ma.1.2
  have cr := mc.1.2
  simp only [roof,Set.mem_ofPred_eq,cap,west,east,off,ite_true,ite_false] at al cr
  have xx := w.1.1.1
  have yy := w.target_mem.1.2.1
  have edge {i j : Site} (e : adjacent i j) (lt : i.1 < j.1) :
      j.1 = i.1+1 ∧ j.2 ≤ i.2 ∧ i.2 ≤ j.2+1 := by
    rcases e with ⟨e,f⟩ | ⟨e,f⟩ | ⟨f,e⟩
    · rw [abs_of_pos (sub_pos.mpr lt)] at e;omega
    · omega
    rw [abs_of_pos (sub_pos.mpr lt)] at e;omega
  have i := edge ax (by omega)
  have j := edge yc (by omega)
  exact ⟨x,y,by omega,by omega,by omega,by omega,w⟩

#print axioms wired_post

end
end KiwiLean.R404.Triangular.QuadLimit
