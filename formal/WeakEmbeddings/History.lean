import WeakEmbeddings.Peers

/-! The remaining number of initial maps in any terminal fibre is bounded by a packing count. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n W T B i j k d l H : ℕ} {θ ρ : ℝ}

namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {R K z J t : ℕ} {δ : ℝ}

open AdditiveGrowth
variable {L N V : ℕ}

def infoAt (l t : ℕ) : ℝ :=
  entropy univ (e.history l t) - Real.log #(univ : Finset (Bits T))

lemma infoAt_low [FiniteDimensional ℝ F] (ht : t ≤ T) (l : ℕ) :
    Real.log B - (((T-(t-l):ℕ):ℝ)+1)*m.allowance ≤ e.infoAt l t := by
  have hn : 0 < (B:ℝ) := by exact_mod_cast e.many
  have hs : #(univ : Finset (Page B T)) = B * #(univ : Finset (Bits T)) := by
    simp [Page]
  have ht' : 0 < (#(univ : Finset (Bits T)):ℝ) :=
    real_card_pos ⟨fun _ => false,mem_univ _⟩
  rw [infoAt,le_sub_iff_add_le]
  apply le_av (pages e)
  intro a _
  rw [cost,count,← group,Real.log_div (real_card_pos (pages e)).ne'
    (real_card_pos (show (e.group a l t).Nonempty from ⟨a,e.joined a l t⟩)).ne',hs,Nat.cast_mul,Real.log_mul hn.ne' ht'.ne']
  have hl : Real.log #(e.group a l t) ≤ (((T-(t-l):ℕ):ℝ)+1)*m.allowance := by
    apply m.allowed (show (e.group a l t).Nonempty from ⟨a,e.joined a l t⟩)
      (fun b => m.Anchor (e.map b.1)) (m.apow (t-l))
    · intro b hb c hc
      exact e.peer_disp c (((e.member a).mp hb).trans ((e.member a).mp hc).symm) ht m.hz
    intro b hb c hc h
    rw [← pow_add,Nat.add_sub_of_le (by omega : t-l ≤ T)]
    apply e.apart
    intro he
    exact h (Prod.ext he ((e.equiv_history c).mp
      (((e.member a).mp hb).trans ((e.member a).mp hc).symm)).1)
  linarith only [hl]

end Book
variable [Fintype A]

def textRate (m : World E F A) : ℝ :=
  (2*(m.delay:ℝ)+1)*Real.log ((Fintype.card A:ℝ)+2)

lemma textRate_nn (m : World E F A) : 0 ≤ m.textRate := by
  exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card A)]))

lemma short_price (m : World E F A) (N : ℕ) :
    Real.log #(short A (m.delay*N)) ≤ m.textRate*(N+1) := by
  have hne : (short A (m.delay*N)).Nonempty := ⟨[],mem_short.mpr (by simp)⟩
  apply (Real.log_le_log (real_card_pos hne)
    (Nat.cast_le.mpr (card_short A (m.delay*N)))).trans
  rw [Nat.cast_pow,Real.log_pow,textRate,mul_right_comm (2*(m.delay:ℝ)+1)]
  push_cast
  apply mul_le_mul_of_nonneg_right
  · nlinarith [Nat.cast_nonneg (α:=ℝ) m.delay, Nat.cast_nonneg (α:=ℝ) N]
  exact Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card A)])

namespace Book
variable (e : m.Book θ T B) {t N : ℕ}
local instance (priority := high) hProdDec {X Y : Type*} : DecidableEq (X × Y) :=
  fun _ _ => Classical.propDecidable _
lemma infoAt_high (ht : t ≤ T) (hn : t ≤ N) (l : ℕ) :
    e.infoAt l t ≤ m.textRate*(N+1) := by
  let P := (univ : Finset (Bits T))
  let S := short A (m.delay*N)
  have hne : S.Nonempty := ⟨[],mem_short.mpr (by simp)⟩
  have h : univ.image (e.history l t) ⊆ P ×ˢ S.image (word m.ψ) := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_univ _,mem_image.mpr
      (short_node e.band (e.node_cut a l ht) (by omega : t-l ≤ N))⟩
  have hc := card_le_card h
  rw [card_product] at hc
  have hh := (entropy_upper (pages e) (e.history l t)).trans
    (Real.log_le_log (real_card_pos ((pages e).image (e.history l t)))
    (Nat.cast_le.mpr (hc.trans (Nat.mul_le_mul_left #P card_image_le))))
  rw [Nat.cast_mul,Real.log_mul (real_card_pos (show P.Nonempty from
    ⟨fun _ => false,mem_univ _⟩)).ne' (real_card_pos hne).ne'] at hh
  exact (sub_le_iff_le_add'.mpr hh).trans (short_price m N)

end Book
end World
end WeakEmbeddings
