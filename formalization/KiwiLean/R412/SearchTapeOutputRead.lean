import KiwiLean.R412.SearchTapeOutputFrame
import KiwiLean.R412.GuessCode

/-! Interpretation of the emitted binary lists, not an external witness.
Round-tripping the archive yields the exact submitted placement and frame. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing
variable {n z f v y:ℕ}
def unname (h:0<n) (p:ℕ⊕ℕ):Fin n⊕Fin z:=
  match p with
  | .inl j=>if l:j<n then .inl ⟨j,l⟩ else .inl ⟨0,h⟩
  | .inr j=>if l:j<z then .inr ⟨j,l⟩ else .inl ⟨0,h⟩
theorem unname_true (h:0<n) (u:Fin n⊕Fin z):unname h (interpretedName u)=u:=by
  cases u <;>simp [unname,interpretedName,Fin.isLt]

def DiskFrame.frame (r:DiskFrame) (h:0<n):Frame (Fin n⊕Fin z) (Fin f) where
  path g:=((walkAt [] r.paths g).1.map DiskName.address).map (unname h)
  fee g u v:=(walkAt default r.prices g).1.atPair (interpretedName u) (interpretedName v)
def DiskFrame.injection (r:DiskFrame) (h:0<n) (v:Fin v):Fin n⊕Fin z:=
  unname h (DiskName.address (walkAt (false,[]) r.embedding v).1)
def DiskFrame.proposal (r:DiskFrame) (h:0<n):Proposal (Fin v):=
  ⟨Fin n⊕Fin z,Fin f,r.injection h,r.frame h⟩
theorem DiskFrame.Agrees.decoded {r:DiskFrame} {S:Frame (Fin n⊕Fin z) (Fin f)} {D:Diagram (Fin y) (Fin f)}
    {u:Fin y→Fin n⊕Fin z} {m:Fin v→Fin n⊕Fin z} (H:r.Agrees S D u m) (h:0<n):
    r.frame h=S ∧ r.injection h=m:=by
  constructor
  · have a:(r.frame h).path=S.path:=by
      funext g
      change ((walkAt [] r.paths g).1.map DiskName.address).map (unname h)=S.path g
      rw [H.path];simp [List.map_map,Function.comp_def,unname_true]
    have b:(r.frame h).fee=S.fee:=by funext g x y;exact H.fee g x y
    cases S;exact congrArg₂ Frame.mk a b
  funext i;change unname h (DiskName.address (walkAt (false,[]) r.embedding i).1)=_
  rw [H.embed,unname_true]
theorem DiskFrame.Agrees.proposal {r:DiskFrame} {S:Frame (Fin n⊕Fin z) (Fin f)} {D:Diagram (Fin y) (Fin f)}
    {u:Fin y→Fin n⊕Fin z} {m:Fin v→Fin n⊕Fin z} (H:r.Agrees S D u m) (h:0<n):
    r.proposal (z:=z) (f:=f) h=(⟨_,_,m,S⟩:Proposal (Fin v)):=by
  unfold DiskFrame.proposal;rw [(H.decoded h).1,(H.decoded h).2]
#print axioms DiskFrame.Agrees.decoded
#print axioms DiskFrame.Agrees.proposal
end KiwiLean.R412.BitWork
