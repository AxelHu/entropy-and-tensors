import FixedSlices.Product

/-! Appending one optional letter recovers the whole invariant lattice. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable (D : SIFS A E)

def optional : Law (Option A) where
  p x := x.elim (1/2) (fun a => D.μ.p a / 2)
  nn := by
    rintro (_|a)
    · exact (by norm_num : (0:ℝ) ≤ 1/2)
    · exact div_nonneg (D.μ.nn a) (by norm_num)
  total := by
    rw [Fintype.sum_option]
    change 1/2 + (∑ a, D.μ.p a / 2) = _
    rw [←sum_div,D.μ.total]
    norm_num

def guard : Block A (Option A) where
  μ := optional D
  pos := by
    rintro (_|a)
    · exact (by norm_num : (0:ℝ) < 1/2)
    · exact div_pos (D.pos a) (by norm_num)
  word x := x.elim [] (fun a => [a])
  Tag := Option A
  tag := id
  size := by rintro x y (h : x = y); rw [h]
  decode := fun _ _ h _ => h

namespace Block
variable (p : Block A B) (hp : p.RealCode)

def Marked := ∃ x, ∀ a, ∃ y, p.word y = p.word x ++ [a]

lemma marked : (p.plus (guard D)).Marked := by
  have h : Nonempty B := by
    by_contra! he
    have h₀ := p.μ.total
    simp at h₀
  exact ⟨(Classical.choice h,none),fun a => ⟨(Classical.choice h,some a),by
    simp [plus,guard]⟩⟩

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma stable_forward (V : Submodule ℝ E) (h : D.Stable V) : (p.sys D hp).Stable V := by
  intro n w
  rw [SIFS.O,p.sys_rot D hp]
  exact stable_list D V h _

lemma stable_reflect (hm : p.Marked) (V : Submodule ℝ E) (h : (p.sys D hp).Stable V) :
    D.Stable V := by
  obtain ⟨x,hx⟩ := hm
  apply (D.stable_iff _).mpr
  intro a z hz
  obtain ⟨y,hy⟩ := hx a
  have hx' : turn V (D.rot (p.word x)) = V := (p.sys D hp).one_turn _ h x
  have hy' : turn V (D.rot (p.word y)) = V := (p.sys D hp).one_turn _ h y
  rw [hy,D.rot_append,turn_mul,hx',SIFS.rot,SIFS.rot,mul_one] at hy'
  exact (turn_mem V _).mp (hy'.symm ▸ hz)

lemma full_reflect (hm : p.Marked) (hf : D.Full) : (p.sys D hp).Full := by
  obtain ⟨w,hw⟩ := hm
  intro x V h
  let S := p.sys D hp
  have hx : S.letter w x - x ∈ V := h w _ (by simp)
  have hl : V ≤ turn V (S.U w) := by
    intro y hy
    have ht : S.letter w (y+x) - x ∈ V := h w _ (by rwa [add_sub_cancel_right])
    have hh := V.sub_mem ht hx
    rw [sub_sub_sub_cancel_right,S.letter_diff,add_sub_cancel_right] at hh
    exact (V.smul_mem_iff (S.rpos w).ne').mp hh
  have eq := Submodule.eq_of_le_of_finrank_le hl (turn_dim V _).le
  refine hf x V ?_
  intro a y hy
  obtain ⟨u,hu⟩ := hw a
  have he : S.letter u y = S.letter w (D.letter a y) := by
    unfold S; rw [p.sys_letter,p.sys_letter,hu,List.foldr_append]
    rfl
  have ht : S.letter u y - x ∈ V := h u y hy
  rw [he] at ht
  have hh := V.sub_mem ht hx
  rw [sub_sub_sub_cancel_right,S.letter_diff] at hh
  have hm' : D.letter a y - x ∈ turn V (S.U w) := (V.smul_mem_iff (S.rpos w).ne').mp hh
  rwa [←eq] at hm'

end Block
end FixedSlices
