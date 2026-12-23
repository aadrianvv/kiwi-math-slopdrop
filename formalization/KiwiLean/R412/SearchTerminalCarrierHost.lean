import KiwiLean.R412.SearchTerminalFrameTransport

/-! Changing host vertex/edge names does not alter the actual ledger
or the submitted subdivision's topology and score. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Routing
open Stretch.Cone.Run Scheme.Catalogue.Junctions
variable {X Y Y' F F' V : Type}

def Diagram.renameHost (D : Diagram Y F) (i : Y≃Y') (j : F≃F') : Diagram Y' F' :=
  ⟨i∘D.src∘j.symm,i∘D.dst∘j.symm⟩
def Diagram.Split.renameHost {D : Diagram Y F} (S : D.Split X) (i : Y≃Y') (j : F≃F') :
    (D.renameHost i j).Split X where
  vertex:=i.symm.toEmbedding.trans S.vertex
  inner:=S.inner∘j.symm
  simple:=fun e=>S.simple (j.symm e)
  fresh:=fun e x hx u=>S.fresh (j.symm e) x hx (i.symm u)
  disjoint:=fun e f x h1 h2=>j.symm.injective (S.disjoint (j.symm e) (j.symm f) x h1 h2)
  covers:=by
    intro x
    rcases S.covers x with ⟨u,h⟩|⟨e,h⟩
    · exact .inl ⟨i u,by simpa using h⟩
    · exact .inr ⟨j e,by simpa [Function.comp_def] using h⟩

namespace Frame
def reedge (Z : Frame X F) (j : F≃F') : Frame X F' :=
  ⟨Z.path∘j.symm,Z.fee∘j.symm⟩

theorem reedge_net (Z : Frame X F) (j : F≃F') : (Z.reedge j).net=Z.net := by
  funext x y n
  apply propext
  constructor
  · rintro ⟨e,h,h'⟩
    exact ⟨j.symm e,h,h'⟩
  · rintro ⟨e,h,h'⟩
    exact ⟨j e,by simpa [reedge,Function.comp_def] using h,by simpa [reedge,Function.comp_def] using h'⟩

private theorem hostPlaced_forward (Z : Frame X F) (D : Diagram Y F) (v : Y→X)
    (i : Y≃Y') (j : F≃F') (h : Z.Placed D v) :
    (Z.reedge j).Placed (D.renameHost i j) (v∘i.symm) := by
  obtain ⟨S,hv,hp⟩:=h
  refine ⟨S.renameHost i j,?_,?_⟩
  · funext x
    exact congrFun hv (i.symm x)
  · funext e
    simpa [Diagram.Split.renameHost,Diagram.Split.path,Diagram.renameHost,reedge,Function.comp_def] using congrFun hp (j.symm e)

theorem reedge_placed (Z : Frame X F) (D : Diagram Y F) (v : Y→X) (i : Y≃Y') (j : F≃F') :
    (Z.reedge j).Placed (D.renameHost i j) (v∘i.symm) ↔ Z.Placed D v := by
  constructor
  · intro H
    have H':=((Z.reedge j).hostPlaced_forward (D.renameHost i j) (v∘i.symm) i.symm j.symm H)
    have E : (Z.reedge j).reedge j.symm=Z:=by cases Z;simp [reedge,Function.comp_def]
    have F : (D.renameHost i j).renameHost i.symm j.symm=D:=by cases D;simp [Diagram.renameHost,Function.comp_def]
    simpa [E,F,Function.comp_def] using H'
  · exact Z.hostPlaced_forward D v i j

variable [Fintype F] [DecidableEq F] [Fintype F'] [DecidableEq F'] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype V] [DecidableEq V]

theorem reedge_verify (Z : Frame X F) (D : Diagram Y F) (v : Y→X) (i : Y≃Y') (j : F≃F')
    (g : Adj V) (m : V→X) (N : ℕ) :
    (Z.reedge j).verify (D.renameHost i j) (v∘i.symm) g m N=Z.verify D v g m N := by
  have H : (Z.reedge j).fixed (D.renameHost i j) (v∘i.symm)=Z.fixed D v:=by
    apply Bool.eq_iff_iff.mpr
    rw [fixed_iff,fixed_iff,reedge_placed]
  have F : (Z.reedge j).goodFees N=Z.goodFees N:=by
    apply Bool.eq_iff_iff.mpr
    rw [goodFees_iff,goodFees_iff]
    simp [Fees,reedge_net]
  have P (x y : X) : (Z.reedge j).price x y=Z.price x y:=by
    have E : ∀ k,(Z.reedge j).layer y k=Z.layer y k:=by
      intro k
      induction k with
      | zero=>rfl
      | succ k ih=>ext t;obtain ⟨x,n⟩:=t;rw [mem_layer,mem_layer,ih,reedge_net]
    have G : (Z.reedge j).totals x y=Z.totals x y:=by ext n;rw [mem_totals,mem_totals,E]
    simp [price,G]
  have G : (Z.reedge j).dominates g m=Z.dominates g m:=by
    simp [dominates,P]
  have S : (Z.reedge j).measure g m=Z.measure g m:=by
    simp [measure,slopes,P]
  simp only [verify,H,F,G,S]

#print axioms reedge_verify
end Frame
end KiwiLean.R412.Routing
