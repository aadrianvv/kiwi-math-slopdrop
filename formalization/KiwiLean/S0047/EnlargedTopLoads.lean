import KiwiLean.S0047.EnlargedColumnLoads
/-! Restoring the designated top parity token to the same reserved target
column preserves the four-row bound and forces an odd column when needed. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Finset
open scoped BigOperators

def extra {w:ℕ} (z:Fin w) (r:ℕ) (j:Fin w) := if j=z then r%2 else 0
def capLoad {w:ℕ} (V:ℕ→Fin w→ℕ) (c r:ℕ) (z:Fin w) (j:Fin w) := blockLoad V c 4 j + extra z r j

lemma cap_token {w c r:ℕ} (V:ℕ→Fin w→ℕ) (z:Fin w) (empty:∀i,i<4→V (c+i) z=0):
    capLoad V c r z z=r%2:=by
  simp only [capLoad,extra,ite_true]
  rw [show blockLoad V c 4 z=0 from Finset.sum_eq_zero (fun i h=>empty i (Finset.mem_range.mp h)),Nat.zero_add]

lemma cap_mass {w c r d:ℕ} (V:ℕ→Fin w→ℕ) (z:Fin w)
    (z0:(∑j,V c j)=(d+3)/4) (z1:(∑j,V (c+1) j)=(d+2)/4)
    (z2:(∑j,V (c+2) j)=(d+1)/4) (z3:(∑j,V (c+3) j)=d/4):
    (layout (capLoad V c r z)).card=d+r%2:=by
  rw [layout_size];simp only [capLoad,Finset.sum_add_distrib,block_mass]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.add_zero,Nat.zero_add,z0,z1,z2,z3,extra,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  omega

lemma cap_height {w c r:ℕ} (V:ℕ→Fin w→ℕ) (z:Fin w) (bits:∀i j,V i j≤1) (empty:∀i,i<4→V (c+i) z=0):
    (layout (capLoad V c r z)).colLen 0≤4:=by
  apply layout_height;intro j;by_cases e:j=z
  · subst j;rw [cap_token _ _ empty];omega
  · simpa only [capLoad,extra,ite_eq_right e,Nat.add_zero] using block_bounded V c 4 bits j

lemma cap_odd {w c r:ℕ} (V:ℕ→Fin w→ℕ) (z:Fin w) (empty:∀i,i<4→V (c+i) z=0) (par:r%2=1):
    ∃i,(layout (capLoad V c r z)).colLen i%2=1:=by
  apply layout_odd;exact ⟨z,by rw [cap_token _ _ empty,par]⟩
#print axioms cap_mass
#print axioms cap_height
end
end KiwiLean.S0047.ColumnLR
