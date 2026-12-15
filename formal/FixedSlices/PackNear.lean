import FixedSlices.PackBounds
import FixedSlices.Perturb

/-! A separated fixed-length pack provides both kinds of approximation in Near. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


namespace Pack
variable [Nonempty B] {D : SIFS A E} (p : Pack D B) {n : ℕ}


def even (h : ∀ x, (p.word x).length = n) : Block A B where
  μ := uniform B
  pos := uniform_pos
  word := p.word
  Tag := PUnit
  tag _ := PUnit.unit
  size x y _ := (h x).trans (h y).symm
  decode x y _ e := by
    by_contra hn
    have hz := p.far x y hn
    rw [e,sub_self,norm_zero] at hz
    exact hz.not_ge (Nat.cast_nonneg _)

variable (h : ∀ x, (p.word x).length = n)

lemma even_code : (p.even h).RealCode := by
  intro x he
  have h' : p.word x = [] := he
  have hx := p.ratio x
  rw [h',SIFS.rat] at hx
  exact p.small.ne hx.symm

lemma even_sys : (p.even h).sys D (p.even_code h) = p.sys := by
  have he : (fun x => D.rat (p.word x)) = fun _ => p.r := funext p.ratio
  unfold Block.sys sys even
  dsimp only
  congr 1

lemma even_credit : (p.even h).credit = Real.log (Fintype.card B) := by
  simp only [even,Block.credit,H_const,sub_zero,uniform_H]

variable [FiniteDimensional ℝ E]

include h in
lemma near {d : ℝ} (hsize : d*p.length < Real.log (Fintype.card B)) :
    ∃ (q : Block A B) (hq : q.RealCode), d*q.dur D < q.credit ∧ d < (q.sys D hq).dim := by
  refine ⟨p.even h,p.even_code h,?_⟩
  rw [Block.dur_eq _ _ (p.even_code h),p.even_sys,p.time,p.dim,p.even_credit,
    lt_div_iff₀ p.length_pos]
  exact ⟨hsize,hsize⟩

end Pack
end FixedSlices
