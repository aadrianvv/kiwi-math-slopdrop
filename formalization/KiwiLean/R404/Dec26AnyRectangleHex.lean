import KiwiLean.R404.Dec26GridClamp
import KiwiLean.R398.HexSquare

/-! Ordinary finite Hex on every translated rectangle, not just squares.
Clamping the coordinates of a true square onto the rectangle sends every
triangular edge either to an edge or to a stationary vertex. Hence a
sampled color path projects to a path of the original color. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual
open Set RimRead KiwiLean.R398.Arm
open scoped Classical
noncomputable section

theorem rectangle_color_choice (a b l h:ℤ)(wide:a<b)(tall:l<h)(U:Set Site):
    across (U∩latticeAxisRectangle a b l h) {z|z.1=a} {z|z.1=b} ∨
    across (Uᶜ∩latticeAxisRectangle a b l h) {z|z.2=l} {z|z.2=h} := by
  let N := (max (b-a) (h-l)).toNat
  have dim:(N:ℤ)=max (b-a) (h-l):=Int.toNat_of_nonneg (by omega)
  have np:N>0:=by omega
  let F:=clamp a b l h
  let ω:Config:=fun z=>decide (F z∈U)
  have fits {z:Site}(hz:z∈axisRectangle 0 0 N N):F z∈latticeAxisRectangle a b l h:=by
    obtain ⟨⟨x1,x2⟩,⟨y1,y2⟩⟩:=hz
    change a ≤ a+min z.1 (b-a) ∧ a+min z.1 (b-a) ≤ b ∧
      l ≤ l+min z.2 (h-l) ∧ l+min z.2 (h-l) ≤ h
    omega
  rcases hex_square_crossing_dichotomy N np ω with horizontal|vertical
  · obtain ⟨x,y,x0,y1,path⟩:=horizontal
    refine Or.inl ⟨F x,?_,F y,?_,map_walk_eq path F ?_ (fun _ _ e=>clamp_edge a b l h e)⟩
    · change a+min x.1 (b-a)=a
      omega
    · change a+min y.1 (b-a)=b
      omega
    intro z read
    refine ⟨?_,fits read.2⟩
    have col:decide (F z∈U)=true:=read.1
    exact of_decide_eq_true col
  obtain ⟨x,y,x0,y1,path⟩:=vertical
  refine Or.inr ⟨F x,?_,F y,?_,map_walk_eq path F ?_ (fun _ _ e=>clamp_edge a b l h e)⟩
  · change l+min x.2 (h-l)=l
    omega
  · change l+min y.2 (h-l)=h
    omega
  intro z read
  refine ⟨?_,fits read.2⟩
  have col: (!decide (F z∈U))=true:=read.1
  simpa using col

#print axioms rectangle_color_choice
end
end KiwiLean.R404.Triangular.Drive.BankDual

