import KiwiLean.R404.Dec24SortedAxialPaths
/-! Nolin's (4.1): six disjoint paths in the annulus, their colors
prescribed only in the open annulus and up to cyclic rotation. Sorting
uses the final edges, so a shared uncolored marker does not cause a tie.
The two literal conventions for touching uncolored markers give the same
one-sided bridge; *no equality* of their probabilities is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Function
/-- `freeEnds` allows different paths to use the same uncolored boundary
marker (colored interiors nevertheless must be disjoint). Keeping the
parameter documents exactly why that convention cannot affect this proof. -/
def cyclicArmEvent (freeEnds:Bool) (c:Site)(r t:ℕ)(word:Fin 6→Bool) : Set Config :=
 {ω| ∃ (V:Fin 6→Set Site)(P:∀ i,AxialPath c r t (V i)),
   Pairwise (Disjoint on (fun i=>V i∩axialInterior c r t)) ∧
   (freeEnds=false → Pairwise (Disjoint on V)) ∧
   Monotone (fun i=>landingIndex c t (P i).last (P i).leave) ∧
   ∃ k:Fin 6,∀ i z,z∈V i∩axialInterior c r t → ω z=word (i+k)}

theorem word_subset_cyclic (free:Bool) (c:Site)(r t:ℕ)(s:Fin 6→Bool) :
    wordEvent c r t s ⊆ cyclicArmEvent free c r t s := by
  rintro ω ⟨V,P,dis,ord,col⟩
  refine ⟨V,P,fun i j ne=>(dis ne).mono inter_subset_left inter_subset_left,fun _=>dis,ord,0,?_⟩
  intro i z h; simpa using col i z h

theorem cyclic_subset_relaxed (free:Bool) (c:Site)(r t:ℕ)(s:Fin 6→Bool) :
    cyclicArmEvent free c r t s ⊆ relaxedGroup c r t s := by
  rintro ω ⟨V,P,dis,_,_,k,col⟩
  let e:Equiv.Perm (Fin 6):=Equiv.addRight k
  refine ⟨fun i=>V (e.symm i),fun i=>P (e.symm i),fun i j ne=>dis (e.symm.injective.ne ne),?_⟩
  intro i z h
  have wh:=col (e.symm i) z h
  change ω z=s (e (e.symm i)) at wh
  simpa only [e.apply_symm_apply] using wh

/-- The ordinary source theorem compares *the same* cyclic event at the two
biases. The stronger-to-weaker comparison supplied to our union bound is
now a proved consequence for either endpoint convention. -/
theorem strong_weak_of_cyclic {free:Bool} {p q:Set.Icc (0:ℝ) 1}{c:Site}{r t:ℕ}{s:Fin 6→Bool}{K:ℝ}
    (kp:0≤K)(cmp:(siteLaw p).real (cyclicArmEvent free c r t s)≤K*(siteLaw q).real (cyclicArmEvent free c r t s)) :
   (siteLaw p).real (wordEvent c r t s)≤K*(siteLaw q).real (relaxedGroup c r t s) :=
   (measureReal_mono (word_subset_cyclic free c r t s)).trans (cmp.trans
     (mul_le_mul_of_nonneg_left (measureReal_mono (cyclic_subset_relaxed free c r t s)) kp))
#print axioms strong_weak_of_cyclic
end KiwiLean.R404.Triangular.OrdinaryArms
