import KiwiLean.R398.HexInterface

/-! The two real triangular faces incident on each lattice edge.
The mod-two face sum reads only the geometric board boundary. -/

namespace KiwiLean.R404.Triangular

open Set
open scoped Classical
noncomputable section

def hexIncident (e : CutEdge) : Finset HexFace :=
  match e with
  | (x,y,.horizontal) => {(x,y,false),(x,y-1,true)}
  | (x,y,.vertical) => {(x,y,false),(x-1,y,true)}
  | (x,y,.diagonal) => {(x,y,false),(x,y,true)}

theorem mem_hexIncident_iff {e : CutEdge} {c : HexFace} :
    c ∈ hexIncident e ↔ e ∈ hexFaceEdges c := by
  obtain ⟨x,y,a⟩ := e
  obtain ⟨i,j,z⟩ := c
  cases a <;> cases z <;>
    simp [hexIncident,hexFaceEdges,faceEdges,hEdge,vEdge,dEdge] <;> omega

theorem hexParity_eq_inter (F : Finset HexFace) (e : CutEdge) :
    hexParity F e = ((F ∩ hexIncident e).card : ℕ) := by
  have H : F.filter (fun c => e ∈ hexFaceEdges c) = F ∩ hexIncident e := by
    ext c
    simp [mem_hexIncident_iff]
  rw [hexParity,H]

theorem hexParity_odd_of_two (F : Finset HexFace) {e : CutEdge} {a b : HexFace}
    (h : hexIncident e = {a,b}) (ne : a ≠ b) :
    hexParity F e = 1 ↔ (a ∈ F ∧ b ∉ F) ∨ (b ∈ F ∧ a ∉ F) := by
  rw [hexParity_eq_inter,h]
  by_cases ha : a ∈ F <;> by_cases hb : b ∈ F
  · have hh : F ∩ {a,b} = ({a,b} : Finset HexFace) := by
      ext c
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨And.right,fun hh => ⟨hh.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb),hh⟩⟩
    rw [hh]
    simp [ha,hb,ne,show (2 : ZMod 2) = 0 by decide]
  · have hh : F ∩ {a,b} = ({a} : Finset HexFace) := by
      ext c
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨fun ⟨hc,he⟩ => he.resolve_right (fun e => hb (e ▸ hc)),fun hc => ⟨hc.symm ▸ ha,Or.inl hc⟩⟩
    simp [hh,ha,hb]
  · have hh : F ∩ {a,b} = ({b} : Finset HexFace) := by
      ext c
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      exact ⟨fun ⟨hc,he⟩ => he.resolve_left (fun e => ha (e ▸ hc)),fun hc => ⟨hc.symm ▸ hb,Or.inr hc⟩⟩
    simp [hh,ha,hb]
  · have hh : F ∩ {a,b} = (∅ : Finset HexFace) := by
      ext c
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,iff_false]
      rintro ⟨hc,he|he⟩
      · exact ha (he ▸ hc)
      · exact hb (he ▸ hc)
    simp [hh,ha,hb]

#print axioms hexParity_odd_of_two

end
end KiwiLean.R404.Triangular

