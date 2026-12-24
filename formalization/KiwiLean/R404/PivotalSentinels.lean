import KiwiLean.R404.PivotalBox
import KiwiLean.R404.PivotalInterlace
import KiwiLean.R404.PivotalNet

/-! # A bounded angular partition for well-separated rim contacts

Mark one genuine boundary corner at every site of the sparse rim grid.
The two chart intervals between any well-separated midpoint contacts
both contain one of these deterministic markers. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel Nolin Nolin.Gates
open scoped Classical

variable {R m n : ℕ} {D : Pointed (boxAround 0 R)}

namespace Contact

def isMid (a : Contact D) : Prop :=
  ∃ y, Exposed (boxAround 0 R) a.x y ∧ D.edge a.angle = middle a.x y

theorem have_mid (D : Pointed (boxAround 0 R)) {x : Site} (e : latticeDist 0 x = R) :
    ∃ a : Contact D, a.x = x ∧ a.isMid := by
  obtain ⟨y,h⟩ := rim_exposed e
  have eq := D.edge_offset h.mem
  refine ⟨⟨x,e,_,⟨D.offset_pos _,D.offset_le _⟩,?_⟩,rfl,⟨y,h,eq⟩⟩
  rw [eq];exact middle_tile h.adj

theorem have_corner (D : Pointed (boxAround 0 R)) {x : Site} (e : latticeDist 0 x = R) :
    ∃ a : Contact D, a.x = x ∧ Corner (D.edge a.angle) := by
  obtain ⟨y,h⟩ := rim_exposed e
  obtain ⟨z,hz,c⟩ := D.corner_on_edge (domain_box R) h.inside h.outside h.adj
  have eq := D.edge_offset (edge_sub h.inside h.outside hz)
  refine ⟨⟨x,e,D.offset z,⟨D.offset_pos _,D.offset_le _⟩,?_⟩,rfl,?_⟩
  · rw [eq];exact hz.1
  change Corner (D.edge (D.offset z))
  rwa [eq]

variable {x y : Contact D}
theorem corner_diff (mid : x.isMid) (c : Corner (D.edge y.angle)) : x.angle ≠ y.angle := by
  obtain ⟨_,h,eq⟩ := mid
  intro same
  rw [same] at eq
  exact c.not_middle h.adj eq

theorem far_diff (far : 1 < latticeDist x.x y.x) : x.angle ≠ y.angle := by
  intro eq
  have hit := x.hit
  rw [eq] at hit
  rcases touching hit y.hit with e|adj
  · rw [e,latticeDist_self] at far
    omega
  exact far.not_ge (adjacent_latticeDist_le_one adj)

theorem key_diff (far : 0 < latticeDist x.x y.x) : x.key ≠ y.key := by
  intro eq
  have e := (rimAt_key x.rim).symm.trans ((congrArg (rimAt R) eq).trans (rimAt_key y.rim))
  rw [e,latticeDist_self] at far
  exact far.false

end Contact

structure Partition (D : Pointed (boxAround 0 R)) (m : ℕ) (T : Finset ℝ) : Prop where
  range : ∀ s ∈ T, s ∈ Ioc 0 (2*π)
  marks : ∀ s ∈ T, Corner (D.edge s)
  gaps : ∀ x y : Contact D, x.isMid → y.isMid → 2*m < latticeDist x.x y.x →
    x.angle < y.angle →
    (∃ s ∈ T, x.angle < s ∧ s < y.angle) ∧ (∃ s ∈ T, s < x.angle ∨ y.angle < s)

theorem sparse_partition (D : Pointed (boxAround 0 R))
    (hn : 32 ≤ n) (hm : 32 ≤ m) (lo : m*n ≤ R) (hi : R < m*n+n) :
    ∃ T : Finset ℝ, T.card ≤ 1000*n ∧ Partition D m T := by
  have rp : 2 ≤ R := by have := Nat.mul_le_mul_right n hm;omega
  obtain ⟨Z,card,edge,get⟩ := rim_net hn hm lo hi
  choose P site corners using fun i : Z => Contact.have_corner D (edge i i.2)
  let T := Z.attach.image (fun i => (P i).angle)
  have size : T.card ≤ 1000*n := Finset.card_image_le.trans (by rwa [Finset.card_attach])
  have mem (i : Z) : (P i).angle ∈ T := Finset.mem_image_of_mem _ (Finset.mem_attach _ i)
  refine ⟨T,size,?_,?_,?_⟩
  · intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact (P i).turn
  · intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact corners i
  intro x y mid mid' far lt
  have diff := Contact.key_diff (show 0 < latticeDist x.x y.x by omega)
  have pick : ∃ i j : Z, 1 < latticeDist (P i).x (P j).x ∧
      (x.key < (P i).key ∧ (P i).key < y.key ∨ y.key < (P i).key ∧ (P i).key < x.key) ∧
      ((P j).key < x.key ∧ (P j).key < y.key ∨ x.key < (P j).key ∧ y.key < (P j).key) := by
    rcases diff.lt_or_gt with a|a
    · obtain ⟨u,hu,v,hv,l,r,o,s⟩ := get _ _ x.rim y.rim far a
      refine ⟨⟨u,hu⟩,⟨v,hv⟩,?_⟩
      simp only [Contact.key,site]
      exact ⟨s,Or.inl ⟨l,r⟩,by omega⟩
    rw [latticeDist_comm] at far
    obtain ⟨u,hu,v,hv,l,r,o,s⟩ := get _ _ y.rim x.rim far a
    refine ⟨⟨u,hu⟩,⟨v,hv⟩,?_⟩
    simp only [Contact.key,site]
    exact ⟨s,Or.inr ⟨l,r⟩,by omega⟩
  obtain ⟨i,j,sep,inner,outer⟩ := pick
  have alt : interlace x.key (P i).key y.key (P j).key := by unfold interlace;omega
  have result := Contact.separate_angles rp lt (Contact.far_diff sep)
    (Contact.corner_diff mid (corners i)) (Contact.corner_diff mid (corners j))
    (Contact.corner_diff mid' (corners i)) (Contact.corner_diff mid' (corners j))
    diff (Contact.key_diff (by omega)) (by omega) (by omega) (by omega) (by omega) alt
  constructor
  · exact result.1.elim (fun h => ⟨_,mem i,h⟩) (fun h => ⟨_,mem j,h⟩)
  exact result.2.elim (fun h => ⟨_,mem i,h⟩) (fun h => ⟨_,mem j,h⟩)

#print axioms sparse_partition
end KiwiLean.R404.Triangular.PivotalAngle
