import KiwiLean.R412.SearchTapeOfferWidth
import KiwiLean.R412.SearchTapeVerifiedFrame
import KiwiLean.R412.SearchTapeRestart

/-! The minimum-offer machine receives raw words, not an external
price-size certificate. Every offer the actual publisher can produce
is bounded uniformly in the source/target sizes, even on false rows. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing Stretch.Cone.Run PrivateGrid
variable {n z t e f y v:ℕ}
theorem released_sized {A:Type} (offer:Guarded (A×Fraction)×ℕ) (build:Unit→DiskFrame×ℕ)
    (w:ℕ) (H:Sized w offer.1):Sized w (release offer build).1:=by
  intro p hp
  rcases Q:offer.1 with _|(_|⟨a,z⟩)
  · simp [release,Q] at hp
  · simp [release,Q] at hp
  have E:((build ()).1,z)=p:=by simpa only [release,Q,Option.some.injEq] using hp
  exact (congrArg Prod.snd E) ▸ H (a,z) Q
theorem publishGate_sized (i:(Fin n⊕Fin z)≃Fin t) (xs:List (Fin e)) (piece:Fin e→Fin f) (src dst:Fin f→Fin n⊕Fin z)
    (closed:Fin e→Bool) (order:Fin e→List (Fin n)×ℕ) (d:Fin n→Fin n→ℕ×ℕ) (N lim:ℕ)
    (hs ht:Fin f→Fin y×ℕ) (u:Fin y→(Fin n⊕Fin z)×ℕ) (g:Adj (Fin v)) (m:Fin v→(Fin n⊕Fin z)×ℕ)
    (extras permit crowded:Bool×ℕ):
    Sized (3*(max v (t*lim)+3)+1) (publishGate i xs piece src dst closed order d N lim hs ht u g m extras permit crowded).1:=by
  let D:Diagram (Fin y) (Fin f):=⟨fun a=>(hs a).1,fun a=>(ht a).1⟩
  let P:=terminalFinish i xs piece src dst closed order d N lim D (fun a=>(u a).1) g (fun a=>(m a).1)
  apply released_sized
  intro a ha
  have h:P.1=some a:=by
    unfold terminalTry at ha;split at ha
    · split at ha
      · contradiction
      exact Option.some.inj ha
    simp at ha
  have Q:=finish_price i xs piece src dst closed order d N lim D (fun a=>(u a).1) g (fun a=>(m a).1) a h
  exact ⟨Q.1.1,Q.2⟩
#print axioms publishGate_sized
end KiwiLean.R412.BitWork
