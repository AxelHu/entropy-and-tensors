import FixedSlices.Clock

/-! Exact composition and inherited entropy lower bounds. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable (D : SIFS A E)

def FreeMaps := Function.Injective (fun w : List A => fun z => w.foldr D.letter z)

namespace Block
variable (p : Block A B) (hp : p.RealCode)

lemma sys_rat (x : List B) : (p.sys D hp).rat x = D.rat (x.flatMap p.word) := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [SIFS.rat,ih,List.flatMap_cons,D.rat_append]; rfl

lemma sys_rot (x : List B) : (p.sys D hp).rot x = D.rot (x.flatMap p.word) := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [SIFS.rot,ih,List.flatMap_cons,D.rot_append]; rfl

lemma sys_trn (x : List B) : (p.sys D hp).trn x = D.trn (x.flatMap p.word) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [SIFS.trn,ih,List.flatMap_cons,D.trn_append]
    rfl

lemma sys_word {n : ℕ} (x : W B n) :
    (p.sys D hp).F x = fun z => ((p.multi n).word x).foldr D.letter z := by
  funext z
  rw [D.act,SIFS.F,SIFS.B,SIFS.O,SIFS.L,p.sys_rat,p.sys_trn,p.sys_rot]
  rfl

lemma sys_letter (x : B) (z : E) :
    (p.sys D hp).letter x z = (p.word x).foldr D.letter z := (D.act _ _).symm

lemma credit_ex (hf : FreeMaps D) (n : ℕ) :
    n*p.credit ≤ (p.sys D hp).exactH n := by
  let q := p.multi n
  let f := (p.sys D hp).F (n:=n)
  have he : q.μ.H id ≤ q.μ.H (finer q.tag f) := by
    apply q.μ.H_mono
    intro x y h
    obtain ⟨ht,hg⟩ := Prod.mk.inj h
    unfold f at hg
    rw [p.sys_word,p.sys_word] at hg
    exact q.decode x y ht (hf hg)
  refine (p.credit_multi n).trans (sub_le_iff_le_add'.mpr ?_)
  exact he.trans (H_pair_le q.μ q.tag f)

lemma credit_rate (hf : FreeMaps D) : p.credit ≤ (p.sys D hp).rate := by
  apply ge_of_tendsto (p.sys D hp).exact_limit
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
  exact p.credit_ex D hp hf n

end Block
end FixedSlices
