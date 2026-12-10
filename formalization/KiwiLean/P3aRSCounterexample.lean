import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite

/-! # Exact fourfold representations for (1, 2, 32)

This is the concrete ternary construction from the P3a/P3 constants packet.
It does not formalize the classification or least-onset lower bound. -/

namespace KiwiLean.FlagshipP3a

/-- Natural numbers with all radix-eight digits in {0,1}. -/
inductive Sparse : ℕ → Prop
  | zero : Sparse 0
  | step {n digit : ℕ} (h : Sparse n) (hd : digit ≤ 1) : Sparse (8*n+digit)

private theorem sparse_split {n : ℕ} (h : Sparse n) : n % 8 ≤ 1 ∧ Sparse (n / 8) := by
  cases h with
  | zero => exact ⟨by decide, Sparse.zero⟩
  | @step n d hn hd =>
    have hm : (8*n+d) % 8 = d := by omega
    have hq : (8*n+d) / 8 = n := by omega
    rw [hm, hq]
    exact ⟨hd, hn⟩

private theorem sparse_join {n : ℕ} (h : n % 8 ≤ 1) (hq : Sparse (n / 8)) : Sparse n := by
  have he : 8*(n/8)+n%8 = n := by omega
  rw [← he]
  exact Sparse.step hq h

/-- Every natural number has a unique split into three bit tracks.
The mask positions are respectively 0, 1, and 2 modulo 3. -/
theorem radix_tracks (n : ℕ) :
    ∃! t : ℕ × ℕ × ℕ, Sparse t.1 ∧ Sparse t.2.1 ∧ Sparse t.2.2 ∧
      t.1 + 2*t.2.1 + 4*t.2.2 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      refine ⟨(0,0,0), ⟨Sparse.zero,Sparse.zero,Sparse.zero,rfl⟩, ?_⟩
      rintro ⟨a,b,c⟩ ⟨_,_,_,he⟩
      change a + 2*b + 4*c = 0 at he
      have ha : a=0 := by omega
      have hb : b=0 := by omega
      have hc : c=0 := by omega
      simp [ha,hb,hc]
    · have hlt : n/8 < n := by omega
      obtain ⟨⟨a,b,c⟩, ha, hu⟩ := ih (n/8) hlt
      obtain ⟨ha,hb,hc,he⟩ := ha
      let i := n % 2
      let j := n / 2 % 2
      let k := n / 4 % 2
      have hi : i ≤ 1 := by dsimp [i]; omega
      have hj : j ≤ 1 := by dsimp [j]; omega
      have hk : k ≤ 1 := by dsimp [k]; omega
      have hd : i+2*j+4*k = n%8 := by dsimp [i,j,k]; omega
      refine ⟨(8*a+i,8*b+j,8*c+k),
        ⟨Sparse.step ha hi,Sparse.step hb hj,Sparse.step hc hk,?_⟩, ?_⟩
      · change a + 2*b + 4*c = n/8 at he
        change (8*a+i) + 2*(8*b+j) + 4*(8*c+k) = n
        omega
      · rintro ⟨u,v,w⟩ ⟨hU,hV,hW,hE⟩
        obtain ⟨hu₁,hu₀⟩ := sparse_split hU
        obtain ⟨hv₁,hv₀⟩ := sparse_split hV
        obtain ⟨hw₁,hw₀⟩ := sparse_split hW
        change u + 2*v + 4*w = n at hE
        change u % 8 ≤ 1 at hu₁
        change v % 8 ≤ 1 at hv₁
        change w % 8 ≤ 1 at hw₁
        have hdigits : u%8 + 2*(v%8) + 4*(w%8) = n%8 := by omega
        have hquot : u/8 + 2*(v/8) + 4*(w/8) = n/8 := by omega
        have hp := hu (u/8,v/8,w/8) ⟨hu₀,hv₀,hw₀,hquot⟩
        have hUa := congrArg Prod.fst hp
        have hVb := congrArg (fun z => z.2.1) hp
        have hWc := congrArg (fun z => z.2.2) hp
        change u/8 = a at hUa
        change v/8 = b at hVb
        change w/8 = c at hWc
        have h1 : u = 8*a+i := by omega
        have h2 : v = 8*b+j := by omega
        have h3 : w = 8*c+k := by omega
        simp [h1,h2,h3]

/-- A positive integer in the representing set has a sparse part and one
optional binary digit in position 1. -/
def InTrack (e x : ℕ) : Prop :=
  ∃ a : ℕ, Sparse a ∧ x = 1 + a + 2*e

def positiveSet : Set ℕ := {x | ∃ e : ℕ, e ≤ 1 ∧ InTrack e x}

def Represents (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ∈ positiveSet ∧ t.2.1 ∈ positiveSet ∧ t.2.2 ∈ positiveSet ∧
  t.1 + 2*t.2.1 + 32*t.2.2 = n

theorem positiveSet_positive {x : ℕ} (h : x ∈ positiveSet) : 0 < x := by
  obtain ⟨_,_,_,_,hx⟩ := h
  omega

private theorem sparse_pow (r : ℕ) : Sparse (8^r) := by
  induction r with
  | zero => simpa using Sparse.step Sparse.zero (show 1 ≤ 1 by decide)
  | succ r ih =>
    have h := Sparse.step ih (show 0 ≤ 1 by decide)
    simpa [pow_succ, Nat.mul_comm] using h

theorem positiveSet_infinite : Set.Infinite positiveSet := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  have he : n < 1+8^n := by
    have hh : n < 8^n := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ]
        omega
    omega
  exact ⟨1+8^n,⟨0,by decide,8^n,sparse_pow n,by omega⟩,he⟩

private def extraBit (x : ℕ) : ℕ := ((x-1)%8)/2

private theorem extraBit_eq {x e : ℕ} (he : e≤1) (hx : InTrack e x) :
    extraBit x = e := by
  obtain ⟨a,hs,hx⟩ := hx
  have hh := (sparse_split hs).1
  unfold extraBit
  omega

private theorem unique_tagged (n e g : ℕ) (hn : 101≤n) (he : e≤1) (hg : g≤1) :
    ∃! t : ℕ × ℕ × ℕ, Represents n t ∧ InTrack e t.1 ∧ InTrack g t.2.2 := by
  let m := n - (35+2*e+64*g)
  have hm : m + (35+2*e+64*g) = n := by dsimp [m]; omega
  obtain ⟨⟨a,b,c⟩, hrs, hu⟩ := radix_tracks m
  obtain ⟨ha,hb,hc,hrs⟩ := hrs
  change a + 2*b + 4*c = m at hrs
  obtain ⟨hf,hq⟩ := sparse_split hc
  let x := 1+a+2*e
  let y := 1+b+2*(c%8)
  let z := 1+c/8+2*g
  have htX : InTrack e x := ⟨a,ha,rfl⟩
  have htY : InTrack (c%8) y := ⟨b,hb,rfl⟩
  have htZ : InTrack g z := ⟨c/8,hq,rfl⟩
  have hx : x ∈ positiveSet := ⟨e,he,htX⟩
  have hy : y ∈ positiveSet := ⟨c%8,hf,htY⟩
  have hz : z ∈ positiveSet := ⟨g,hg,htZ⟩
  have hn' : x+2*y+32*z=n := by dsimp [x,y,z]; omega
  refine ⟨(x,y,z),⟨⟨hx,hy,hz,hn'⟩,htX,htZ⟩,?_⟩
  rintro ⟨u,v,w⟩ ⟨⟨_,hv,_,hsum⟩,⟨a',ha',hu'⟩,⟨c',hc',hw'⟩⟩
  obtain ⟨f',hf',b',hb',hv'⟩ := hv
  change u+2*v+32*w=n at hsum
  change u=1+a'+2*e at hu'
  change w=1+c'+2*g at hw'
  change v=1+b'+2*f' at hv'
  have h' : a'+2*b'+4*(8*c'+f')=m := by omega
  have hp := hu (a',b',8*c'+f') ⟨ha',hb',Sparse.step hc' hf',h'⟩
  have hA := congrArg Prod.fst hp
  have hB := congrArg (fun t => t.2.1) hp
  have hC := congrArg (fun t => t.2.2) hp
  change a'=a at hA
  change b'=b at hB
  change 8*c'+f'=c at hC
  have hU : u=x := by dsimp [x]; omega
  have hV : v=y := by dsimp [y]; omega
  have hW : w=z := by dsimp [z]; omega
  simp [hU,hV,hW]

private theorem extraBit_le {x : ℕ} (hx : x ∈ positiveSet) : extraBit x ≤ 1 := by
  obtain ⟨e,he,ht⟩ := hx
  rw [extraBit_eq he ht]
  exact he

private theorem extraBit_tracks {x : ℕ} (hx : x ∈ positiveSet) :
    InTrack (extraBit x) x := by
  obtain ⟨e,he,ht⟩ := hx
  rwa [extraBit_eq he ht]

private def repTags {n : ℕ} (t : {t // Represents n t}) : Fin 2 × Fin 2 :=
  (⟨extraBit t.val.1, Nat.lt_succ_iff.mpr (extraBit_le t.property.1)⟩,
   ⟨extraBit t.val.2.2, Nat.lt_succ_iff.mpr (extraBit_le t.property.2.2.1)⟩)

/-- The four representations are indexed by the two optional extra bits
in the first and third ordered coordinates. -/
noncomputable def repEquiv {n : ℕ} (hn : 101≤n) :
    {t // Represents n t} ≃ Fin 2 × Fin 2 :=
  Equiv.ofBijective repTags (by
    constructor
    · intro u v huv
      let e := extraBit u.val.1
      let g := extraBit u.val.2.2
      have he := extraBit_le u.property.1
      have hg := extraBit_le u.property.2.2.1
      have hve : e = extraBit v.val.1 := congrArg (fun d => d.1.val) huv
      have hvg : g = extraBit v.val.2.2 := congrArg (fun d => d.2.val) huv
      obtain ⟨_,_,hunique⟩ := unique_tagged n e g hn he hg
      apply Subtype.ext
      exact (hunique _ ⟨u.property,extraBit_tracks u.property.1,
        extraBit_tracks u.property.2.2.1⟩).trans
        (hunique _ ⟨v.property,hve ▸ extraBit_tracks v.property.1,
          hvg ▸ extraBit_tracks v.property.2.2.1⟩).symm
    · rintro ⟨e,g⟩
      have he : e.val≤1 := Nat.lt_succ_iff.mp e.isLt
      have hg : g.val≤1 := Nat.lt_succ_iff.mp g.isLt
      obtain ⟨t,⟨hr,htE,htG⟩,_⟩ := unique_tagged n e.val g.val hn he hg
      refine ⟨⟨t,hr⟩,Prod.ext ?_ ?_⟩
      · exact Fin.ext (extraBit_eq he htE)
      · exact Fin.ext (extraBit_eq hg htG))

theorem eventually_four (n : ℕ) (hn : 101≤n) :
    Nat.card {t // Represents n t} = 4 := by
  rw [Nat.card_congr (repEquiv hn),Nat.card_prod]
  simp

/-- Rué–Spiegel's consecutive-power requirement fails: the ordered weights
are (1, 2, 32) rather than (1, k, k^2), but the representation function
of an infinite positive set is eventually four. -/
theorem rue_spiegel_counterexample :
    (¬ ∃ k : ℕ, (1,2,32) = (1,k,k^2)) ∧
      positiveSet.Infinite ∧
      (∀ x ∈ positiveSet, 0 < x) ∧
      ∀ n ≥ 101, Nat.card {t // Represents n t} = 4 := by
  refine ⟨?_,positiveSet_infinite,fun _ => positiveSet_positive,eventually_four⟩
  rintro ⟨k,h⟩
  have hk : 2=k := congrArg (fun t => t.2.1) h
  subst k
  have hn : (1,2,32) ≠ (1,2,(2:ℕ)^2) := by decide
  exact hn h

#print axioms radix_tracks
#print axioms eventually_four
#print axioms rue_spiegel_counterexample

end KiwiLean.FlagshipP3a
