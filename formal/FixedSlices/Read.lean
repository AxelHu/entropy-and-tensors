import FixedSlices.Product
import FixedSlices.Limit

/-! Concatenation superadditivity with a common fee even as the codes change. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Block
variable (D : SIFS A E) (V : Submodule ℝ E) (p : Block A B) (q : Block A C)

def read := CE p.μ (fun x => D.rat (p.word x)) (fun x => view D V (p.word x))

lemma read_nn : 0 ≤ p.read D V := CE_nn _ _ _

lemma read_plus (h : D.Stable V) :
    p.read D V + q.read D V ≤ (p.plus q).read D V + D.toll := by
  let f (x : B) := D.rat (p.word x)
  let g (y : C) := D.rat (q.word y)
  let r (x : B × C) := (f x.1,g x.2)
  let Q (x : B × C) := view D V ((p.plus q).word x)
  have hc : CE (indep p.μ q.μ) (finer r Q) (fun x => view D V (p.word x.1)) ≤
      cellFee E (finrank ℝ E + 2*D.radius) := by
    unfold view
    refine reading_fee (indep p.μ q.μ) (finer r Q) (fun x => shadow V (center D (p.word x.1)))
      (R:=finrank ℝ E + 2*D.radius) fun x y e => ?_
    exact front_bound D V (p.word y.1) (q.word y.2) (p.word x.1) (q.word x.2)
      (Prod.mk.inj (Prod.mk.inj e).1).2 (Prod.mk.inj e).2
  have hh := join_bound p.μ q.μ f g (fun x => view D V (p.word x))
    (fun x => D.rat ((p.plus q).word x)) Q
    (fun x y hx hy => by simp only [plus,D.rat_append]; exact congrArg₂ (·*·) hx hy) hc
  have hb (x : B) : q.read D V ≤ CE q.μ g (fun y => Q (x,y)) + cellFee E (finrank ℝ E) := by
    refine CE_upper' _ _ _ _ ?_
    refine reading_fee q.μ (finer g (fun y => Q (x,y))) (fun y => shadow V (center D (q.word y)))
      (R:=finrank ℝ E) fun y z e => ?_
    rw [←back D V h (p.word x) _ _ (Prod.mk.inj e).1]
    exact bucket_bound (Prod.mk.inj e).2
  have he := mean_mono p.μ hb
  rw [mean_add,mean_const,mean_const] at he
  change p.read D V + _ ≤ (p.plus q).read D V + _ at hh
  unfold SIFS.toll
  linarith only [hh,he]

lemma read_step :
    (p.multi 1).read D V = p.read D V := by
  have hh := (maps_entry p.μ (0:Fin 1)).ce (fun x => D.rat (p.word x))
    (fun x => view D V (p.word x))
  simpa [multi,read,List.ofFn_succ] using hh

lemma read_power (m n : ℕ) :
    (p.multi (m+n)).read D V = ((p.multi m).plus (p.multi n)).read D V := by
  let q := p.multi (m+n)
  have hh := (maps_cat p.μ m n).ce (fun x => D.rat (q.word x))
    (fun x => view D V (q.word x))
  simpa only [q,read,multi,plus,cat,List.ofFn_fin_append,List.flatMap_append] using hh.symm

lemma read_multi (hp : p.RealCode) (n : ℕ) :
    (p.multi n).read D V = (p.sys D hp).proj V n := by
  change CE (words p.μ n) _ _ =
    CE (words p.μ n) (fun x => (p.sys D hp).L x)
      (fun x => (p.sys D hp).projectQ V x)
  simp only [multi,SIFS.projectQ,SIFS.P,SIFS.B,SIFS.L,p.sys_rat D hp,p.sys_trn D hp,view,center]

end Block
end FixedSlices
