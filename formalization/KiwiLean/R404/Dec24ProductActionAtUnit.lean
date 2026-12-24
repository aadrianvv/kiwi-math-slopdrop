import Mathlib.Topology.Constructions.SumProd
/-! Product observation where only one component of an action is known to be
jointly continuous. On the other component cofinal sequential continuity at
the identity is enough. Keeps all product/filter reductions abstract. -/
namespace KiwiLean.R404.DiskRounding
open Filter Topology
theorem product_action_at_unit {P X Y:Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    (e:P)(f:P→X→X)(g:P→Y→Y)
    (first:∀ c:ℕ→P,Tendsto c atTop (𝓝 e)→∀ s:ℕ→X,∀ z:X,Tendsto s atTop (𝓝 z)→
        Tendsto (fun n=>f (c n) (s n)) atTop (𝓝 z))
    (second:Continuous (fun z:P×Y=>g z.1 z.2))(unit:∀ y,g e y=y)
    (c:ℕ→P)(cs:Tendsto c atTop (𝓝 e))(s:ℕ→X×Y)(z:X×Y)(near:Tendsto s atTop (𝓝 z)):
    Tendsto (fun n=>(f (c n) (s n).1,g (c n) (s n).2)) atTop (𝓝 z) := by
  have a:=first c cs (fun n=>(s n).1) z.1 ((continuous_fst.tendsto z).comp near)
  have both:Tendsto (fun n=>(c n,(s n).2)) atTop (𝓝 (e,z.2)) :=
    cs.prodMk_nhds ((continuous_snd.tendsto z).comp near)
  have b:Tendsto (fun n=>g (c n) (s n).2) atTop (𝓝 (g e z.2)) := (second.tendsto _).comp both
  rw [unit] at b
  exact a.prodMk_nhds b
#print axioms product_action_at_unit
end KiwiLean.R404.DiskRounding
