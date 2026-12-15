import FixedSlices.Block

/-! Ambient words, positive codes, and their durations. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable (D : SIFS A E)

lemma rat_pos (w : List A) : 0 < D.rat w := by
  induction w with
  | nil => exact one_pos
  | cons a w ih => exact mul_pos (D.rpos a) ih

lemma rat_le (w : List A) : D.rat w ≤ 1 := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [SIFS.rat]
    exact (mul_le_of_le_one_right (D.rpos _).le ih).trans (D.rlt a).le

lemma rat_lt (w : List A) (h : w ≠ []) : D.rat w < 1 := by
  cases w with
  | nil => contradiction
  | cons a w =>
    rw [SIFS.rat]
    exact (mul_le_of_le_one_right (D.rpos _).le (rat_le D w)).trans_lt (D.rlt a)

namespace Block
variable (p : Block A B) (q : Block A C)

def RealCode := ∀ x, p.word x ≠ []
def dur := mean p.μ (fun x => -Real.log (D.rat (p.word x)))
def sys (hp : p.RealCode) : SIFS B E where
  μ := p.μ
  pos := p.pos
  r x := D.rat (p.word x)
  U x := D.rot (p.word x)
  b x := D.trn (p.word x)
  rpos _ := rat_pos D _
  rlt x := rat_lt D _ (hp x)

lemma dur_eq (hp : p.RealCode) : p.dur D = (p.sys D hp).chi := rfl

lemma dur_plus : (p.plus q).dur D = p.dur D + q.dur D := by
  unfold dur
  rw [←maps_fst p.μ q.μ (fun x => -Real.log (D.rat (p.word x))),
    ←maps_snd p.μ q.μ (fun x => -Real.log (D.rat (q.word x))),←mean_add]
  refine mean_eq (indep p.μ q.μ) fun x _ => ?_
  change -Real.log (D.rat (p.word x.1 ++ q.word x.2)) = _
  rw [D.rat_append,Real.log_mul (rat_pos D _).ne' (rat_pos D _).ne',neg_add]

lemma dur_list (x : List B) :
    -Real.log (D.rat (x.flatMap p.word)) =
    (x.map (fun y => -Real.log (D.rat (p.word y)))).sum := by
  induction x with
  | nil => simp [SIFS.rat]
  | cons a x ih =>
    rw [List.flatMap_cons,D.rat_append,Real.log_mul (rat_pos D _).ne' (rat_pos D _).ne',
      neg_add,ih,List.map_cons,List.sum_cons]

lemma dur_multi (n : ℕ) : (p.multi n).dur D = n*p.dur D := by
  unfold dur
  rw [←mean_entries p.μ _ n]
  refine mean_eq (words p.μ n) fun x _ => ?_
  rw [multi]
  simp only [p.dur_list D,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

omit [Fintype A] in
lemma real_plus (hp : p.RealCode) : (p.plus q).RealCode := by
  intro x h
  exact hp x.1 (List.append_eq_nil_iff.mp h).1

omit [Fintype A] in
lemma real_multi {n : ℕ} (hp : p.RealCode) (hn : 0 < n) : (p.multi n).RealCode := by
  cases n with
  | zero => omega
  | succ n =>
    intro x h
    simp only [multi,List.ofFn_succ,List.flatMap_cons] at h
    exact hp _ (List.append_eq_nil_iff.mp h).1

end Block
end FixedSlices
