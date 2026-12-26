import KiwiLean.R404.Dec26OrdinaryInterfaceComponent
import KiwiLean.R404.Dec23BoardArmMenger
import KiwiLean.R404.Dec26OrdinaryTaggedMenger

/-! A true oriented interface carries a red neighbouring site, not a
disjoint red cluster. Six tagged directed edges can use one red site;
this is enough, by finite Menger, to produce genuinely disjoint arms
from many edge-disjoint annular traversals, even of the same interface. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set VertexMenger ArmMenger KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
open scoped Matrix Classical

theorem red_edge_incidence {e h:Step} (m:rightSite e=rightSite h)
    (tag:(e.1.2,e.2)=(h.1.2,h.2)):e=h:=by
  rcases e with ⟨⟨x,d⟩,b⟩
  rcases h with ⟨⟨y,c⟩,a⟩
  have D:d=c:=congrArg Prod.fst tag
  have B:b=a:=congrArg Prod.snd tag
  subst c;subst a
  have X:x=y:=by
    cases b <;>fin_cases d <;>
      simpa [rightSite,leftSite,reverse,face₀,face₁] using m
  rw [X]

theorem red_step_adj {e h:Step} (m:last e=first h):
    rightSite e=rightSite h ∨ adjacent (rightSite e) (rightSite h):=by
  have L := (out_faces (first (reverse e)) (reverse e).1.2).1
  have R := (out_faces (first h) h.1.2).2
  rw [outEdge_first] at L R
  change rightSite e = corner (last e) (leftIndex (reverse e).1.2) at L
  rw [←m] at R
  simpa only [L,R] using corner_contact (last e) (leftIndex (reverse e).1.2) (rightIndex h.1.2)

structure Excursion (w:Config)(c:Site)(r b:ℕ) where
  len:ℕ
  edge:ℕ→Step
  colored:∀n≤len,oriented w (edge n)
  joins:∀n<len,last (edge n)=first (edge (n+1)) ∨ last (edge (n+1))=first (edge n)
  beginAt:rightSite (edge 0)∈boxAround c r
  endsFar:rightSite (edge len)∉boxAround c b

namespace Excursion
variable {w:Config} {c:Site} {r b:ℕ}
theorem hits (P:Excursion w c r b):∃n, b<latticeDist c (rightSite (P.edge n)) :=
  ⟨P.len,lt_of_not_ge P.endsFar⟩
def stop (P:Excursion w c r b):ℕ:=Nat.find P.hits
theorem stop_le (P:Excursion w c r b):P.stop≤P.len:=Nat.find_min' P.hits (lt_of_not_ge P.endsFar)
theorem site_step (P:Excursion w c r b) {j:ℕ} (hj:j<P.len):
    rightSite (P.edge j)=rightSite (P.edge (j+1)) ∨ adjacent (rightSite (P.edge j)) (rightSite (P.edge (j+1))) := by
  rcases P.joins j hj with h|h
  · exact red_step_adj h
  · exact (red_step_adj h).imp Eq.symm adjacent_symm
theorem stop_radius (P:Excursion w c r b) (rb:r≤b):latticeDist c (rightSite (P.edge P.stop))=b+1:=by
  have far:b<latticeDist c (rightSite (P.edge P.stop)):=Nat.find_spec P.hits
  have inside:latticeDist c (rightSite (P.edge 0)) ≤b:=P.beginAt.trans rb
  cases h:P.stop with
  | zero=>rw [h] at far;omega
  | succ j=>
    have narrow:=Nat.find_min P.hits (show j<P.stop by omega)
    rw [h] at far
    have lj:=P.stop_le
    rcases P.site_step (show j<P.len by omega) with same|edge
    · rw [←same] at far ⊢;omega
    · have step := (latticeDist_triangle c (rightSite (P.edge j)) (rightSite (P.edge (j+1)))).trans
          (Nat.add_le_add_left (adjacent_latticeDist_le_one edge) _)
      omega
def idx (P:Excursion w c r b)(j:ℕ):ℕ:=min j P.stop
theorem board_mem (P:Excursion w c r b)(rb:r≤b)(j:ℕ):rightSite (P.edge (P.idx j))∈boxAround c (b+1):=by
  change latticeDist c _ ≤ b+1
  rcases lt_or_ge (P.idx j) P.stop with h|h
  · exact Nat.le_succ_of_le (le_of_not_gt (Nat.find_min P.hits h))
  · have eqn:=le_antisymm (min_le_right j P.stop) h
    change latticeDist c (rightSite (P.edge (min j P.stop)))≤b+1
    rw [eqn,P.stop_radius rb]
def track (P:Excursion w c r b)(rb:r≤b):
    Track (gated edges (usable c (b+1) (openSites w))) (inner c r (b+1)∩usable c (b+1) (openSites w))
      (outer c (b+1)∩usable c (b+1) (openSites w)) where
  len:=P.stop
  site j:=⟨rightSite (P.edge (P.idx j)),P.board_mem rb j⟩
  first:=by
    change rightSite (P.edge (P.idx 0))∈boxAround c r ∧ w (rightSite (P.edge (P.idx 0)))=true
    simpa only [idx,zero_min] using And.intro P.beginAt (P.colored 0 (Nat.zero_le _)).2
  last:=by
    change latticeDist c (rightSite (P.edge (P.idx P.stop)))=b+1 ∧ w (rightSite (P.edge (P.idx P.stop)))=true
    simpa only [idx,min_self] using And.intro (P.stop_radius rb) (P.colored _ P.stop_le).2
  step:=by
    intro j ltj
    have ai:P.idx j=j:=min_eq_left ltj.le
    have bi:P.idx (j+1)=j+1:=min_eq_left ltj
    rcases P.site_step (lt_of_lt_of_le ltj P.stop_le) with same|edge
    · left;apply Subtype.ext;simpa only [ai,bi] using same
    · right
      change w (rightSite (P.edge (P.idx j)))=true ∧ w (rightSite (P.edge (P.idx (j+1))))=true ∧
        adjacent (rightSite (P.edge (P.idx j))) (rightSite (P.edge (P.idx (j+1))))
      rw [ai,bi]
      exact ⟨(P.colored _ (ltj.le.trans P.stop_le)).2,(P.colored _ ((show j+1≤P.stop from ltj).trans P.stop_le)).2,edge⟩
end Excursion

theorem red_arms_from_traversals {w:Config}{c:Site}{r b k:ℕ}(hr:r≤b)
    (P:Fin (6*k)→Excursion w c r b)
    (separate:∀ i j u v,u≤(P i).len→v≤(P j).len→(P i).edge u=(P j).edge v→i=j):
    routes k c r (b+1) (openSites w):=by
  let : Fintype (Board c (b+1)):=(finite_boxAround c (b+1)).fintype
  let tag (i:Fin (6*k))(j:ℕ):Fin 3×Bool:=(((P i).edge ((P i).idx j)).1.2,((P i).edge ((P i).idx j)).2)
  apply packs_from_tagged_visits (T:=Fin 3×Bool) (by simp [Nat.mul_comm]) (fun i=>(P i).track hr) tag
  intro i j m n _ _ eqn tags
  exact separate i j _ _ ((min_le_right _ _).trans (P i).stop_le) ((min_le_right _ _).trans (P j).stop_le)
    (red_edge_incidence (congrArg Subtype.val eqn) tags)

#print axioms red_arms_from_traversals
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end

