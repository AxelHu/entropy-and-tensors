import PlanarStar.Stationary
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 1600000
set_option maxRecDepth 1400
variable {T : Type*} [TopologicalSpace T]

structure Moving (S : T → Scene) : Prop where
  coord : ∀ i k, Continuous fun t => (S t).X i k
  ker : ∀ i j, Continuous fun t => (S t).K i j
  mass : ∀ i, Continuous fun t => (S t).w i
  gap : ∀ i, Continuous fun t => (S t).l i
  nz : ∀ t i, (S t).l i ≠ 0

lemma moving {a b c : T → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (h : ∀ t, Inside (a t) (b t) (c t)) :
    Moving (fun t => scene (a t) (b t) (c t)) := by
  have hx (i) : Continuous fun t => angles (a t) (b t) (c t) i := by
    fin_cases i <;> simp [angles,half] <;> fun_prop
  constructor
  · intro i k
    change Continuous fun t => ray (angles (a t) (b t) (c t) i) k
    fin_cases k <;> simp [ray] <;> fun_prop
  · intro i j
    change Continuous fun t => G (angles (a t) (b t) (c t) i) (angles (a t) (b t) (c t) j)
    unfold G chord;fun_prop
  · intro i
    change Continuous fun t => masses (b t) (c t) i
    unfold masses
    refine Continuous.div ?_ (by unfold denom; fun_prop) (fun t => (h t).den.ne')
    fin_cases i <;> simp <;> fun_prop
  · intro i
    change Continuous fun t => chord (angles (a t) (b t) (c t) 0) (angles (a t) (b t) (c t) i.succ)
    unfold chord;fun_prop
  · exact fun t i => ((h t).edges i).ne'

lemma Moving.comp {U : Type*} [TopologicalSpace U] {S : T → Scene}
    (h : Moving S) {f : U → T} (hf : Continuous f) : Moving (fun u => S (f u)) :=
  ⟨fun i j => (h.coord i j).comp hf,fun i j => (h.ker i j).comp hf,
    fun i => (h.mass i).comp hf,fun i => (h.gap i).comp hf,fun t i => h.nz (f t) i⟩

lemma Moving.form {S : T → Scene} (h : Moving S) {y : T → State} (hy : Continuous y) :
    Continuous fun t => (S t).form (y t) (y t) := by
  have hc := h.coord
  have hk := h.ker
  have hm := h.mass
  have hl := h.gap
  have hE (i) : Continuous fun t => (S t).eval (y t).1 i := by unfold Scene.eval;fun_prop
  have hP (i) : Continuous fun t => (S t).proj (y t).2 i := by unfold Scene.proj;fun_prop
  have hv (i) : Continuous fun t => (S t).values (y t) i := by unfold Scene.values;fun_prop
  have hg (i) : Continuous fun t => (S t).gap ((S t).values (y t)) i := by
    unfold Scene.gap
    exact ((hv _).sub (hv _)).div (hl _) (fun t => h.nz t i)
  have hx (i) : Continuous fun t => (S t).cross i := by unfold Scene.cross;fun_prop
  have hq (i) : Continuous fun t => (S t).charge ((S t).values (y t)) (y t).2 i := by
    cases i using Fin.cases with
    | zero => simp only [Scene.charge,Fin.cons_zero,Scene.head];fun_prop
    | succ i => simp only [Scene.charge,Fin.cons_succ,Scene.tail];fun_prop
  have hs (k) : Continuous fun t => (S t).spring ((S t).values (y t)) k := by
    unfold Scene.spring;fun_prop
  unfold Scene.form Scene.A Scene.B Scene.m Scene.response
  fun_prop

end PlanarStar
