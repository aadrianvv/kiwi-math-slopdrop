import KiwiLean.R404.TriangularPaths

/-! # Two wired boundary arcs give an actual site crossing
Wiring two banks adds just two terminal nodes. A wire-walk from one
bank to the other contains an ordinary site crossing: keep the
walk after its last visit to the first bank and before its first
visit to the second bank. This is formalized by a reachability invariant. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set Relation KiwiLean.R404.Triangular
open scoped Classical
noncomputable section

inductive ShoreNode where
  | bank : Bool → ShoreNode
  | site : Site → ShoreNode

inductive ShoreStep (O : Set Site) (S : Bool → Set Site) : ShoreNode → ShoreNode → Prop
  | same (x : ShoreNode) : ShoreStep O S x x
  | travel {x y : Site} (e : adjacent x y) (hx : x∈O) (hy : y∈O) :
      ShoreStep O S (.site x) (.site y)
  | land {i : Bool} {x : Site} (h : x∈S i) (hx : x∈O) :
      ShoreStep O S (.bank i) (.site x)
  | leave {i : Bool} {x : Site} (h : x∈S i) (hx : x∈O) :
      ShoreStep O S (.site x) (.bank i)

def SitesAcross (O : Set Site) (S : Bool → Set Site) : Prop :=
  ∃ x ∈ S false, ∃ y ∈ S true, Walk O x y

theorem wired_crossing_iff {O : Set Site} {S : Bool → Set Site} :
    ReflTransGen (ShoreStep O S) (.bank false) (.bank true) ↔ SitesAcross O S := by
  constructor
  · intro p
    let I (x : ShoreNode) : Prop :=
      match x with
      | .bank false => True
      | .bank true => SitesAcross O S
      | .site z => SitesAcross O S ∨ ∃ x∈S false, Walk O x z
    have step {a b : ShoreNode} (p : ShoreStep O S a b) (h : I a) : I b := by
      cases p with
      | same _ => exact h
      | travel e _ hy =>
        rcases h with yes|⟨x,hx,L⟩
        · exact Or.inl yes
        · exact Or.inr ⟨x,hx,L.tail e hy⟩
      | @land i x bank hx =>
        cases i
        · exact Or.inr ⟨x,bank,Walk.refl hx⟩
        · exact Or.inl h
      | @leave i y bank hy =>
        cases i
        · exact True.intro
        · rcases h with yes|⟨x,hx,L⟩
          · exact yes
          · exact ⟨x,hx,y,bank,L⟩
    have walk {y : ShoreNode} (q : ReflTransGen (ShoreStep O S) (.bank false) y) : I y := by
      induction q with
      | refl => exact True.intro
      | tail _ e ih => exact step e ih
    exact walk p
  · rintro ⟨x,hx,y,hy,⟨xo,L⟩⟩
    have path {z : Site} (p : ReflTransGen (fun u v => adjacent u v ∧ v∈O) x z) :
        ReflTransGen (ShoreStep O S) (.site x) (.site z) := by
      induction p with
      | refl => exact ReflTransGen.refl
      | @tail a b prev edge ih =>
        exact ih.tail (.travel edge.1 (show a∈O from (show Walk O x a from ⟨xo,prev⟩).target_mem) edge.2)
    exact ((ReflTransGen.single (.land hx xo)).trans (path L)).tail
      (.leave hy (show Walk O x y from ⟨xo,L⟩).target_mem)

#print axioms wired_crossing_iff

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
