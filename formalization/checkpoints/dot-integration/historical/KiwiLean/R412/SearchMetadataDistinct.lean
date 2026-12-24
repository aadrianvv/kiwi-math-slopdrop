import KiwiLean.R412.SearchForestProbes
/-! Remove repeated label keys with explicit finite equality tests.
The resulting unique supported-label list is the literal input to markSeeds. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
variable {A:Type} [DecidableEq A]
def distinctKeys (k:ℕ) : List A→List A×ℕ
  | []=>([],1)
  | a::r=>let s:=distinctKeys k r;let q:=anyQ (fun u=>(decide (u=a),k+2)) s.1
          (if q.1 then s.1 else a::s.1,s.2+q.2+k+5)
theorem distinctKeys_spec (k:ℕ) (l:List A): (distinctKeys k l).1.Nodup ∧ (distinctKeys k l).1.length≤l.length ∧
    ∀a,a∈(distinctKeys k l).1 ↔ a∈l := by
  induction l with
  | nil=>simp [distinctKeys]
  | cons a r ih=>
    let v:=(distinctKeys k r).1;let q:=anyQ (fun u=>(decide (u=a),k+2)) v
    have Q:q.1=true ↔ a∈v:=by simp [q,anyQ_iff]
    change (if q.1 then v else a::v).Nodup ∧ (if q.1 then v else a::v).length≤_ ∧
      ∀z,z∈(if q.1 then v else a::v) ↔ z∈a::r
    by_cases h:q.1=true
    · have h':=Q.mp h; have ar:=(ih.2.2 a).mp h'
      simp only [h,ite_true]
      refine ⟨ih.1,ih.2.1.trans (Nat.le_succ _),?_⟩
      intro z
      rw [List.mem_cons,ih.2.2]
      exact ⟨Or.inr,fun H=>H.elim (fun eq=>eq.symm ▸ ar) id⟩
    · have h':a∉v:=mt Q.mpr h
      simp only [ite_eq_right h]
      refine ⟨List.nodup_cons.mpr ⟨h',ih.1⟩,Nat.succ_le_succ ih.2.1,?_⟩
      intro z
      simp only [List.mem_cons]
      exact or_congr_right (ih.2.2 z)
theorem distinctKeys_fee (k:ℕ) (l:List A) (L:ℕ) (H:l.length≤L):
    (distinctKeys k l).2≤1+l.length*((L*((k+2)+3)+2)+k+5) := by
  induction l with
  | nil=>simp [distinctKeys]
  | cons a r ih=>
    have h:r.length≤L:=(Nat.le_succ _).trans H
    let l':=(distinctKeys k r).1
    have Q:=anyQ_work (fun u:A=>(decide (u=a),k+2)) (k+2) (fun _=>le_rfl) l'
    have V:l'.length≤L:=(distinctKeys_spec k r).2.1.trans h
    have F:=Q.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ V) 2)
    have R:=ih h
    change (distinctKeys k r).2+(anyQ _ l').2+k+5≤_
    rw [List.length_cons,Nat.succ_mul];omega
#print axioms distinctKeys_spec
#print axioms distinctKeys_fee
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
