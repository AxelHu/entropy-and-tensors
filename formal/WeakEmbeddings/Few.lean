import WeakEmbeddings.Observation

/-! If too few blocks qualify in a rich cell, its observed endpoints miss their guards with positive probability. -/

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


lemma many_failure (s : m.Desk n) (h : ¬s.many) :
    1 ≤ 4 * (av univ (fun u => pulse (u ∉ s.U))/2) := by
  have he : ∑ u : Bits n, pulse (u ∉ s.U) = (#s.Uᶜ:ℝ) := by
    rw [← show univ.filter (fun u => u ∉ s.U) = s.Uᶜ by ext;simp]
    calc
      _ = ∑ u : Bits n, if u ∉ s.U then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro u _
        by_cases hu : u ∈ s.U <;>simp [pulse,hu]
      _ = _ := sum_boole _ _
  rw [av,he,bits_card]
  have hs : (↑(2^n:ℕ):ℝ) ≤ 2*#s.Uᶜ := by
    exact_mod_cast (show 2^n ≤ 2*#s.Uᶜ by
      have hm := card_compl_add_card s.U
      rw [← card_univ,bits_card] at hm
      unfold Desk.many at h
      omega)
  field_simp
  linarith only [hs]

namespace Book
variable (e : m.Book θ T B) (a : Page B T)

def Few (l H W n i : ℕ) := e.OpenAt a l H W i ∧ ¬(e.desk a l i H n).many

lemma few_same {b : Page B T} (h : e.Same a b i H) (ha : e.Few a l H W n i) :
    e.Few b l H W n i :=
  ⟨e.same_open h ha.1,by
    rw [e.same_desk a h ha.1.2.2.1 (by have := ha.1.2.1;omega)]
    exact ha.2⟩

lemma few_day (i : ℕ) (hw : n ≤ W) (hh : n+l ≤ H) :
    av univ (fun a => pulse (e.Few a l H W n i)) ≤
      4 * av univ (fun a => pulse (¬e.gap a (i+n) H l)) := by
  rw [← av_mul]
  apply e.by_cells i H
  intro a
  rw [av_mul,e.constant_cell a (f:=fun b => pulse (e.Few b l H W n i))
    (fun b hb => congrArg pulse (propext
      ⟨e.few_same b (e.same_rev a hb),e.few_same a hb⟩))]
  rw [pulse]
  split
  · rename_i ha
    have ht : i+n ≤ T := by have := ha.1.2.1; omega
    apply (many_failure _ ha.2).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Ready.lower ha.1.2.2.2 hw (fun _ => pulse_nonneg _) ?_
    intro y hy
    apply pulse_mono
    intro hm hg
    have he := (e.same_key a).mpr hy
    apply hm
    rw [← e.same_desk a he ha.1.2.2.1 (by omega)]
    exact e.accepts _ hg hh ht
  exact mul_nonneg (by norm_num) (av_nonneg fun _ _ => pulse_nonneg _)

end Book
end World
end WeakEmbeddings
