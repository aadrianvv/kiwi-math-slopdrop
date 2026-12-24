import KiwiLean.P25b.Templates

/-! R408 §3. Joint normalization of the two branches at a node.
The parent coordinate stays fixed. A single residual move compresses
both input guards and the names of the exceptional exterior. -/
noncomputable section
namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize
open scoped Classical Pointwise
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {A B C : State P}
    {U : Finset α} {a b : Fork A B C}

def Depicts (a : Fork A B C) (c : Code P.G A.F U × Code P.G B.F U) :=
  ∃ (p q : Equiv.Perm α) (Y : Set α), p ∈ P.G ∧ q ∈ P.G ∧ Template a p q Y ∧
    Avoids B.H Y ∧ (∀ i : A.F, p i = (c.1.1 i).val) ∧ (∀ i : B.F, q i = (c.2.1 i).val) ∧
    p '' A.S = c.1.2.1.val ∧ q '' B.S = c.2.2.1.val ∧ q '' Y = c.2.2.2.val

theorem Simple.encode (s : Simple a)
    (norm : ∀ T : Finset α, T.card ≤ A.F.card + B.F.card + 5 → ∃ g ∈ C.H, g • T ⊆ U) :
    ∃ c : Code P.G A.F U × Code P.G B.F U, Depicts a c := by
  obtain ⟨p,q,Y,N,hp,hq,t,size,st,avoid⟩ := s
  let T := p • A.F ∪ q • B.F ∪ q • N
  have sm : T.card ≤ A.F.card+B.F.card+5 := by
    refine (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans ?_) ?_)
    · rw [card_smul_finset,card_smul_finset]
    rwa [card_smul_finset]
  obtain ⟨g,hg,h⟩ := norm _ sm
  let r := g*p
  let v := g*q
  have gr : g ∈ P.G := (residual_le (P.cl.fix _) hg).1
  have hr : r ∈ P.G := P.G.mul_mem gr hp
  have hv : v ∈ P.G := P.G.mul_mem gr hq
  simp only [T,smul_finset_union,← mul_smul] at h
  have left : r • A.F ⊆ U := subset_union_left.trans (subset_union_left.trans h)
  have right : v • B.F ⊆ U := subset_union_right.trans (subset_union_left.trans h)
  have extra : v • N ⊆ U := subset_union_right.trans h
  have la : Stable (strong P.G U) (r '' A.S) :=
    (strong_stable P.cl hr A.stable).sub (strong_mono P.cl left)
  have rb : Stable (strong P.G U) (v '' B.S) :=
    (strong_stable P.cl hv B.stable).sub (strong_mono P.cl right)
  have vy : Stable (guard P.G U) (v '' Y) :=
    (st.conj hv).sub (fun _ m => ⟨m.1,fun z hz => m.2 z (extra hz)⟩)
  let c : Code P.G A.F U := (fun z => ⟨r z,left (mem_smul_finset.mpr ⟨_,z.property,rfl⟩)⟩,
    ⟨_,la⟩,⟨Set.univ,fun _ _ _ _ => Set.mem_univ _⟩)
  let d : Code P.G B.F U := (fun z => ⟨v z,right (mem_smul_finset.mpr ⟨_,z.property,rfl⟩)⟩,
    ⟨_,rb⟩,⟨_,vy⟩)
  exact ⟨(c,d),r,v,Y,hr,hv,t.rotate hg,avoid,fun _ => rfl,fun _ => rfl,rfl,rfl,rfl⟩

theorem Depicts.compare {c : Code P.G A.F U × Code P.G B.F U} (h : Depicts a c)
    (k : Depicts b c) : ∃ w, Branch.change (action P) a.code w = b.code := by
  obtain ⟨p,q,Y,hp,hq,t,_,l,r,u,v,m⟩ := h
  obtain ⟨p',q',X,hp',hq',t',av,l',r',u',v',m'⟩ := k
  exact t.compare t' av (change_unit hp hp' (fun z hz =>
    (l ⟨z,hz⟩).trans (l' ⟨z,hz⟩).symm) (u.trans u'.symm))
    (change_unit hq hq' (fun z hz => (r ⟨z,hz⟩).trans (r' ⟨z,hz⟩).symm)
      (v.trans v'.symm)) (m.trans m'.symm)

theorem bounded_operations [Infinite α] [Countable α] (P : Base α) :
    ∃ T : Finset (Branch (Colours P)), ∀ (A B C : State P) (a : Fork A B C), Simple a →
      ∃ w, Branch.change (action P) a.code w ∈ T := by
  let : Fintype (State P) := Fintype.ofFinite _
  have small (A B C : State P) : ∃ D : Finset (Branch (Colours P)),
      ∀ a : Fork A B C, Simple a → ∃ w, Branch.change (action P) a.code w ∈ D := by
    obtain ⟨U,norm⟩ := (strong_oligo (F := C.F) P.cl P.ol).normalize (A.F.card + B.F.card + 5)
    let : Finite {X : Set α // Stable (strong P.G U) X} := (strong_oligo P.cl P.ol).stable_sets
    let : Finite {X : Set α // Stable (guard P.G U) X} := (P.ol.guard U (by simp)).stable_sets
    choose code eq using (fun a : {a : Fork A B C // Simple a} => a.property.encode norm)
    obtain ⟨D,pick⟩ := finite_selection code (fun a => a.val.code)
    refine ⟨D,?_⟩
    intro a ha
    obtain ⟨b,hb,mem⟩ := pick ⟨a,ha⟩
    have h := eq ⟨a,ha⟩
    rw [hb] at h
    obtain ⟨w,ok⟩ := h.compare (eq b)
    exact ⟨w,by rw [ok]; exact mem⟩
  choose D hd using small
  refine ⟨univ.biUnion (fun A => univ.biUnion (fun B => univ.biUnion (D A B))),?_⟩
  intro A B C a ha
  obtain ⟨w,h⟩ := hd A B C a ha
  exact ⟨w,mem_biUnion.mpr ⟨A,mem_univ _,mem_biUnion.mpr
    ⟨B,mem_univ _,mem_biUnion.mpr ⟨C,mem_univ _,h⟩⟩⟩⟩

#print axioms bounded_operations
end KiwiLean.P25b
