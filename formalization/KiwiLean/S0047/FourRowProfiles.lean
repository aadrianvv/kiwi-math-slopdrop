import KiwiLean.S0047.TwoRowFiniteInputs
/-! Height≤4 shapes as multiplicities of columns of sizes 1,2,3,4.
Componentwise subtraction is genuine row-wise Young addition. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns
structure FourProfile where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

namespace FourProfile
def cols (p : FourProfile) := List.replicate p.a 1 ++ List.replicate p.b 2 ++ List.replicate p.c 3 ++ List.replicate p.d 4
def shape (p : FourProfile) := columnShape p.cols
def weight (p : FourProfile) := p.a+2*p.b+3*p.c+4*p.d
def fits (p q : FourProfile) := p.a≤q.a ∧ p.b≤q.b ∧ p.c≤q.c ∧ p.d≤q.d
def rem (q p : FourProfile) : FourProfile := ⟨q.a-p.a,q.b-p.b,q.c-p.c,q.d-p.d⟩

theorem row (p : FourProfile) (i : ℕ) : p.shape.rowLen i =
    (if i<1 then p.a else 0)+(if i<2 then p.b else 0)+(if i<3 then p.c else 0)+(if i<4 then p.d else 0) := by
  simp [shape,cols,columnShape_rowLen,List.countP_replicate,Nat.add_assoc]

theorem card (p : FourProfile) : p.shape.card=p.weight := by simp [shape,cols,weight,columnShape_card,Nat.mul_comm,Nat.add_assoc]

theorem height (p : FourProfile) : p.shape.colLen 0≤4 := by
  by_contra he
  have H := YoungDiagram.mem_iff_lt_rowLen.mp (show (4,0)∈p.shape from YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  simp [row] at H

theorem add_rem (p q : FourProfile) (h : p.fits q) : hAdd p.shape (q.rem p).shape=q.shape := by
  apply eq_of_rows; intro k; rw [hAdd_row,row,row,row]
  obtain ⟨ha,hb,hc,hd⟩ := h
  simp only [rem]; split_ifs <;> omega

theorem card_rem (p q : FourProfile) (h : p.fits q) :
    p.shape.card+(q.rem p).shape.card=q.shape.card := by rw [←hAdd_card,add_rem _ _ h]

def ofDiagram (μ : YoungDiagram) : FourProfile := ⟨μ.rowLen 0-μ.rowLen 1,μ.rowLen 1-μ.rowLen 2,
  μ.rowLen 2-μ.rowLen 3,μ.rowLen 3⟩

theorem ofDiagram_shape (μ : YoungDiagram) (hr : μ.colLen 0≤4) : (ofDiagram μ).shape=μ := by
  apply eq_of_rows; intro k; rw [row]
  have h₀ := μ.rowLen_anti 0 1 (by decide); have h₁ := μ.rowLen_anti 1 2 (by decide); have h₂ := μ.rowLen_anti 2 3 (by decide)
  by_cases hk : k<4
  · interval_cases k <;> simp [ofDiagram] <;> omega
  · rw [rowLen_zero_of_height_le _ (by omega)]; split_ifs <;> omega

theorem ofDiagram_high (μ : YoungDiagram) (hh : 3≤μ.colLen 0) : 0<(ofDiagram μ).c+(ofDiagram μ).d := by
  have H := YoungDiagram.mem_iff_lt_rowLen.mp (show (2,0)∈μ from YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  have K := μ.rowLen_anti 2 3 (by decide); dsimp [ofDiagram]; omega

/-- The five small uniformly admissible choices: two degree-12 rectangles; the
degree-10 seeds are (5,5), (8,1,1), and (7,1,1,1). -/
inductive Seed
  | rect3 | rect4 | two | hook3 | hook4
  deriving DecidableEq

def Seed.prof : Seed → FourProfile
  | .rect3 => ⟨0,0,4,0⟩
  | .rect4 => ⟨0,0,0,3⟩
  | .two => ⟨0,5,0,0⟩
  | .hook3 => ⟨7,0,1,0⟩
  | .hook4 => ⟨6,0,0,1⟩

def Seed.useFour : Seed → Bool
  | .rect3 | .rect4 => false
  | _ => true

theorem contains_seed (p : FourProfile) (h : 65≤p.weight) (ht : 0<p.c+p.d) : ∃ T : Seed, T.prof.fits p := by
  unfold weight at h
  by_cases c : 4≤p.c
  · exact ⟨.rect3,by simp [Seed.prof,fits,c]⟩
  by_cases d : 3≤p.d
  · exact ⟨.rect4,by simp [Seed.prof,fits,d]⟩
  by_cases b : 5≤p.b
  · exact ⟨.two,by simp [Seed.prof,fits,b]⟩
  by_cases k : 0<p.c
  · exact ⟨.hook3,by simp only [Seed.prof,fits,zero_le,and_true,true_and]; omega⟩
  · exact ⟨.hook4,by simp only [Seed.prof,fits,zero_le,true_and]; omega⟩

theorem seed_rows (T : Seed) : T.prof.shape.rowLens =
    match T with
    | .rect3 => [4,4,4] | .rect4 => [3,3,3,3] | .two => [5,5]
    | .hook3 => [8,1,1] | .hook4 => [7,1,1,1] := by
  let h (t : Seed) : ℕ := match t with | .rect3 | .hook3 => 3 | .rect4 | .hook4 => 4 | .two => 2
  have ht : T.prof.shape.colLen 0=h T := by
    apply col_via_rows; intro i; rw [row]
    cases T <;> simp only [Seed.prof,h] <;> split_ifs <;> omega
  rw [YoungDiagram.rowLens,ht]
  cases T <;> simp [h,List.range_succ,Seed.prof,row]

#print axioms contains_seed
end FourProfile
end
end KiwiLean.S0047.Shape
