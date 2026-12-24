import KiwiLean.R418.UnaryTraceException
import KiwiLean.R418.StronglyMinimalOrbitGeometry

/-! A true common anchor for *all* singleton formulas at once: on a previously
indiscernible infinite set, one named real leaves a common actual point-stabilizer
orbit on all but at most one point. If that set is invariant, the exceptional
element is literally fixed by that stabilizer. -/
namespace KiwiLean.R418.CanonicalLayers
open Finset Filter StronglyMinimalAction
universe u
variable {α:Type u}

private theorem infinite_stabilizer_class [Infinite α] (G:Subgroup (Equiv.Perm α)) (A:Set α) [Infinite A]
    (oligo:∀n,Finite (TupleOrbits G α n)) (D:Finset α):
    ∃a:A,{b:A | b.val∈over G D a.val}.Infinite := by
  classical
  let e:=D.equivFin
  let u (i:Fin D.card):α:=(e.symm i).val
  have allD:parameterEntries u=D:=by
    ext x; constructor
    · intro h; obtain ⟨i,_,rfl⟩:=mem_image.mp h; exact (e.symm i).property
    · intro hx; have h:=mem_image_of_mem u (mem_univ (e ⟨x,hx⟩)); simpa only [u,parameterEntries,e.symm_apply_apply] using h
  let O:=Quotient (namedTupleSetoid G u (Fin 1))
  let : Finite O:=finite_named_orbits G u (Fin 1) oligo
  let q (a:A):O:=Quotient.mk _ (fun _=>a.val)
  have ex:∃o:O,{a:A | q a=o}.Infinite:=by
    by_contra! h
    exact Set.infinite_univ ((Set.finite_iUnion h).subset (fun a _=>Set.mem_iUnion.mpr ⟨q a,rfl⟩))
  obtain ⟨o,large⟩:=ex
  obtain ⟨a,ha⟩:=large.nonempty
  refine ⟨a,large.mono ?_⟩
  intro b hb
  obtain ⟨g,hg,fg,move⟩:=Quotient.exact (show q a=q b from ha.trans hb.symm)
  exact ⟨⟨g,hg⟩,fun x hx=>fg x (by rwa [allD]),move 0⟩

theorem finite_rate_one_stabilizer_anchor [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (A:Set α) [Infinite A] (oligo:∀n,Finite (TupleOrbits G α n))
    (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (D:Finset α) (ind:SetIndiscernible G A D) (y:α):
    ∃a:A,{b:A | b.val∈over G (insert y D) a.val}.Infinite ∧
      {b:A | b.val∉over G (insert y D) a.val}.Subsingleton := by
  classical
  obtain ⟨a,large⟩:=infinite_stabilizer_class G A oligo (insert y D)
  let R:=pairOrbit G D y a.val
  have inv (g:G) (fg:∀d∈D,g.val d=d) (s t:α):R (g.val s) (g.val t) ↔ R s t:=by
    constructor
    · rintro ⟨h,fh,hs,ht⟩
      exact ⟨g⁻¹*h,fixes_mul G (fixes_inv G fg) fh,g.val.symm_apply_eq.mpr hs,g.val.symm_apply_eq.mpr ht⟩
    · rintro ⟨h,fh,hs,ht⟩
      exact ⟨g*h,fixes_mul G fg fh,congrArg g.val hs,congrArg g.val ht⟩
  have slice (t:α):R y t↔t∈over G (insert y D) a.val:=by
    constructor
    · rintro ⟨h,fh,hy,ht⟩
      exact ⟨h,fun z hz=>(mem_insert.mp hz).elim (fun eq=>eq ▸ hy) (fh z),ht⟩
    · rintro ⟨h,fh,ht⟩
      exact ⟨h,fixes_of_subset G fh (subset_insert _ _),fh _ (mem_insert_self _ _),ht⟩
  obtain small|small:=finite_rate_unary_trace_single_exception G A oligo low D ind R inv y
  · exact (large (small.finite.subset (fun x hx=>(slice x.val).mpr hx))).elim
  · exact ⟨a,large,fun x hx t ht=>small ((slice x.val).not.mpr hx) ((slice t.val).not.mpr ht)⟩

/-- On an invariant home set the exception is an actual definable point under
the parameter stabilizer, not merely an exceptional colour relative to an array. -/
theorem named_anchor_fixed [DecidableEq α] (G:Subgroup (Equiv.Perm α)) (A:Set α)
    (pres:∀g:G,∀x∈A,g.val x∈A) (D:Finset α) (y:α) (a e:A)
    (unique:{b:A | b.val∉over G (insert y D) a.val}.Subsingleton)
    (off:e.val∉over G (insert y D) a.val):∀g:G,Fixes G (insert y D) g → g.val e.val=e.val := by
  intro g fg
  let b:A:=⟨g.val e.val,pres g e.val e.property⟩
  have no:b.val∉over G (insert y D) a.val:=by
    rintro ⟨h,fh,mv⟩
    exact off ⟨g⁻¹*h,fixes_mul G (fixes_inv G fg) fh,g.val.symm_apply_eq.mpr mv⟩
  exact congrArg Subtype.val (unique no off)

#print axioms finite_rate_one_stabilizer_anchor
#print axioms named_anchor_fixed
end KiwiLean.R418.CanonicalLayers
