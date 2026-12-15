import FixedSlices.Paint

/-! Transporting a transversal of the block system back to original words. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]


structure Encoding (D : SIFS A E) (S : SIFS B E) (n : ℕ) where
  word : W B n → List A
  ratio : ∀ x, D.rat (word x) = S.L x
  center_eq : ∀ x, center D (word x) = S.P x
  eq : ∀ x, (fun z => (word x).foldr D.letter z) = S.F x

namespace Encoding
variable {D : SIFS A E} {S : SIFS B E} {n : ℕ}

def base (D : SIFS A E) (n : ℕ) : Encoding D D n where
  word := List.ofFn
  ratio _ := rfl
  center_eq _ := rfl
  eq _ := funext (D.eval_word _)

def multi (D : SIFS A E) (p : Block A B) (hp : p.RealCode) (n : ℕ) :
    Encoding D (p.sys D hp) n where
  word := (p.multi n).word
  ratio x := (p.sys_rat D hp (List.ofFn x)).symm
  center_eq x := by
    rw [center,SIFS.P,SIFS.L,SIFS.B,p.sys_rat,p.sys_trn]
    rfl
  eq x := (p.sys_word D hp x).symm

variable (e : Encoding D S n) (hn : 0 < n)
    (w : W B n) (s : Finset (W B n)) (hs : ∀ x ∈ s, Paint.key S (gap D) x = Paint.key S (gap D) w)
    (hi : Set.InjOn S.Q (↑s : Set (W B n)))

omit [FiniteDimensional ℝ E] in
lemma contracts (w : W B n) (hn : 0 < n) : S.L w < 1 := by
  exact (S.shrink w).trans_lt (pow_lt_one₀ (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos S.low_pos)) hn.ne')

include hn hs hi in
def pack : Pack D s where
  r := S.L w
  word x := e.word x
  pos := S.Lpos _
  small := contracts _ hn
  ratio x := (e.ratio x).trans (Paint.equal _ _ (hs _ x.2))
  far x y h := by
    rw [e.center_eq,e.center_eq]
    exact Paint.far _ _ ((hs _ x.2).trans (hs _ y.2).symm)
      (fun h' => h (Subtype.ext (hi x.2 y.2 h')))

end Encoding
end FixedSlices
