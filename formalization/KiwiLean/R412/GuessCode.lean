import KiwiLean.R412.PriceSubmit

/-!
# R412: the heterogeneous table format for a compiled guess

All numerical data, including the LP, live in the ordinary finite
program tables. The marked subdivision and legal cut names concern
only their discrete record format. In particular there is no LP
feasibility or geometric premise on this type.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing
open Stretch.Cone.Run Perturbation Perturbation.Exact Bump.Exact Adaptive
open PrivateGrid Scheme.Catalogue.Junctions

structure Proposal (V : Type) where
  X : Type
  F : Type
  send : V → X
  output : Frame X F

def Proposal.Valid {V V₀ E₀ : Type} (H : Diagram V₀ E₀) (G : SimpleGraph V)
    (Q : Proposal V) (q : ℚ) : Prop :=
  0 ≤ q ∧ Certified H G Q.send q Q.output

structure Code (V : Type) {V₀ E₀ : Type} (H : Diagram V₀ E₀) where
  X : Type
  E : Type
  Y : Type
  Z : Type
  I : Type
  A : Type
  Λ : Type
  L : Type
  ι : Type
  [xFin : Fintype X]
  [xDec : DecidableEq X]
  [eFin : Fintype E]
  [eDec : DecidableEq E]
  [eNon : Nonempty E]
  [yFin : Fintype Y]
  [yDec : DecidableEq Y]
  [zFin : Fintype Z]
  [zDec : DecidableEq Z]
  [tFin : Fintype Λ]
  [pFin : Fintype ι]
  [pDec : DecidableEq ι]
  j : ℕ
  l : ℕ
  w : ℕ
  N : ℕ
  m : ℕ
  n : E → ℕ
  split : H.Split Y
  flip : split.Gap → Bool
  diagram : Diagram Y split.Gap
  agrees : diagram = split.diagram.turn flip
  vertex : Y → X ⊕ Z
  includeV : V → X ⊕ Z
  print : Blueprint X E A split.Gap Z
  chart : Menu X I E Λ
  scales : Tables X I L E N m n
  problem : System ι m
  order : List ι
  bits : ℕ
  base : X
  aux : Finset X
  legal : ∀ i, (chart.names i).Legal
  listed : ∀ y, y ∈ scales.vertices
  start : 1 ≤ j
  enough : 2*Fintype.card X ≤ 2^j

attribute [instance] Code.xFin Code.xDec Code.eFin Code.eDec Code.eNon Code.yFin
  Code.yDec Code.zFin Code.zDec Code.tFin Code.pFin Code.pDec

namespace Code
variable {V V₀ E₀ : Type} {H : Diagram V₀ E₀} (C : Code V H)

abbrev steps := RandomClock.attempts (Fintype.card C.X) (4096*C.j) C.N C.m

abbrev Tape := Supply C.X C.E (4096*C.j) C.N C.m C.l (2^C.w) C.steps (2*(C.l+4))

def words := supplyBits (Fintype.card C.X) (Fintype.card C.E)
  (4096*C.j) C.N C.m C.l C.w C.steps (2*(C.l+4))

theorem cardinal : Fintype.card C.Tape = 2^C.words :=
  card_supply _ _ _ _ _ _ _ _ _

theorem positive : 0 < 4096*C.j := Nat.mul_pos (by decide) C.start

variable [Fintype V] [DecidableEq V] [Fintype E₀] [DecidableEq E₀]
  (g : Adj V)

def box (r : Frame (C.X ⊕ C.Z) C.split.Gap × ℚ) : Proposal V × ℚ :=
  (⟨_,_,C.includeV,r.1⟩,r.2)

def run (u : C.Tape) : Guarded (Proposal V × ℚ) :=
  (C.print.submit C.chart C.scales C.problem C.order C.bits C.base C.aux C.diagram C.vertex
    g C.includeV C.positive u).map (fun c => c.map C.box)

theorem retry : prob (fun u => C.run g u = none) ≤ 7/8 := by
  simp only [run,Option.map_eq_none_iff]
  exact (C.print.submit_retry C.chart C.scales C.problem C.order C.bits C.base C.aux
    C.diagram C.vertex g C.includeV (l := C.l) (k := 2^C.w)
    C.legal C.listed C.positive C.start C.enough le_rfl le_rfl).1

theorem sound {G : SimpleGraph V} (hg : Represents g G) (hc : G.Connected)
    {u : C.Tape} {p : Proposal V × ℚ} (h : C.run g u = some (some p)) :
    p.1.Valid H G p.2 := by
  obtain ⟨a,ha,hh⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨⟨s,q⟩,hs,rfl⟩ := Option.map_eq_some_iff.mp hh
  subst a
  rw [C.agrees] at ha
  obtain ⟨hn,_,hv⟩ := C.print.submit_sound C.chart C.scales C.problem C.order C.bits
    C.base C.aux C.vertex g C.includeV hg hc C.positive u ha
  exact ⟨hn,hv⟩

#print axioms cardinal
#print axioms retry
#print axioms sound
end Code
end KiwiLean.R412.Routing
