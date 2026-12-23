import KiwiLean.R412.SearchTapePatchMarks

/-! The numerical value of a full clock patch, including both walls
on the complements, the genuine monochromatic lower marks and the
profile cut at the natural colour. All arithmetic here is on words. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Threshold
variable {X I:Type}

def PatchPorts.valueWord (p:PatchPorts X) (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ)
    (xs:List X) (z:X) (names:List I) (θ B s:Fraction) (j x:X) :=
  let mark:=p.markPage mass point xs z names θ
  let r:=p.rawClock xs θ j x
  let v:=profileWord mark.1 zeroTape θ B s r.1
  let cap:=mulQ s θ
  let a:=screenedWall xs (fun x=>negateTest (p.carrier x)) (p.old x) cap.1
  let b:=screenedWall xs (fun x=>negateTest (p.region x)) (p.profile x) cap.1
  let c:=lowQ a.1 b.1;let d:=lowQ v.1 c.1
  (d.1,mark.2+r.2+v.2+cap.2+a.2+b.2+c.2+d.2+9)

theorem PatchPorts.valueWord_read [Fintype X] [DecidableEq X] (p:PatchPorts X) (Q:Table X) (H:p.Reads Q)
    (R:Weights I X) (mass:I→Fraction×ℕ) (point:I→X→Bool×ℕ) (xs:List X) (z:X) (names:List I)
    (θ B s:Fraction) (hv:θ.valid) (bv:B.valid) (j x:X)
    (all:∀u,u∈xs) (N:names.Nodup) (labels:∀i,i∈names ↔ i∈R.labels)
    (M:∀i∈names,(mass i).1.valid ∧ (mass i).1.read=R.mass i)
    (P:∀i∈names,∀u,(point i u).1=true ↔ u∈R.points i) :
    (p.valueWord mass point xs z names θ B s j x).1.valid ∧
    (p.valueWord mass point xs z names θ B s j x).1.read=Q.value R z θ.read B.read s.read j x := by
  let marks:=p.markPage mass point xs z names θ
  let r:=p.rawClock xs θ j x
  let v:=profileWord marks.1 zeroTape θ B s r.1
  let cap:=mulQ s θ
  let ca (u:X):=negateTest (p.carrier u)
  let re (u:X):=negateTest (p.region u)
  let a:=screenedWall xs ca (p.old x) cap.1
  let b:=screenedWall xs re (p.profile x) cap.1
  have E:=p.markPage_exact Q H R mass point xs z names θ hv all N labels M P
  have U:=p.rawClock_read Q H xs all θ hv j x
  have V:v.1.read=(Q.marks R z θ.read).profile 0 θ.read B.read s.read (Q.raw θ.read j x) := by
    have q:=profileWord_read E zeroTape θ B s r.1 zeroTape_ok.2.1 hv bv U.1
    rw [zeroTape_ok.1,U.2] at q;exact q
  have av (y:X) : (ca y).1=true ↔ y∈Q.carrierᶜ := by
    simp only [ca,negateTest,Bool.not_eq_true',Bool.eq_false_iff,Finset.mem_compl]
    exact not_congr (H.carrier y)
  have rv (y:X) : (re y).1=true ↔ y∈Q.regionᶜ := by
    simp only [re,negateTest,Bool.not_eq_true',Bool.eq_false_iff,Finset.mem_compl]
    exact not_congr (H.region y)
  have A:=screenedWall_read xs all ca Q.carrierᶜ av Q.previous x (p.old x) (H.old x) cap.1 (certified_product ..).1
  have B':=screenedWall_read xs all re Q.regionᶜ rv Q.profile x (p.profile x) (H.profile x) cap.1 (certified_product ..).1
  have wv:v.1.valid:=mulQ_valid s (retainedWord marks.1 zeroTape θ B r.1).1
  change (lowQ v.1 (lowQ a.1 b.1).1).1.valid ∧ _
  have cv:(lowQ a.1 b.1).1.valid:=lowQ_holds Fraction.valid A.1 B'.1 A.1 B'.1
  refine ⟨lowQ_holds Fraction.valid wv cv wv cv,?_⟩
  change (lowQ v.1 (lowQ a.1 b.1).1).1.read=_
  rw [(lowQ_read wv cv).1,(lowQ_read A.1 B'.1).1,V,A.2,B'.2]
  change _=min _ (min _ _)
  rw [show cap.1.read=s.read*θ.read from mulQ_read ..]

#print axioms PatchPorts.valueWord_read
end KiwiLean.R412.BitWork
