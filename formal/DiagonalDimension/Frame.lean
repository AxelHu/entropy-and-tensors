import DiagonalDimension.System

/-! A quantitative spanning estimate using only inverse products of actual words. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

def Separate := ∀ i j : I, i ≠ j → ∃ a, D.r a i ≠ D.r a j

def invR (w : List A) (i : I) := (D.rat w i)⁻¹

variable [Fintype I]

def form (w : List A) (x : I → ℝ) := ∑ i, D.invR w i * x i
def energy (B : Finset (List A)) (x : I → ℝ) := ∑ w ∈ B, (D.form w x)^2

lemma energy_nn (B : Finset (List A)) (x : I → ℝ) : 0 ≤ D.energy B x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma energy_mono {B C : Finset (List A)} (h : B ⊆ C) (x : I → ℝ) :
    D.energy B x ≤ D.energy C x :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _

lemma filter_form (a : A) (w : List A) (x : I → ℝ) (b : ℝ) :
    D.form w (fun i => ((D.r a i)⁻¹ - b) * x i) = D.form (a::w) x - b * D.form w x := by
  simp only [form,invR,rat,Pi.mul_apply,mul_inv_rev,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

def grow (B : Finset (List A)) (a : A) := B ∪ B.image (List.cons a)

lemma energy_grow (a : A) (B : Finset (List A)) (x : I → ℝ) (b : ℝ) :
    D.energy B (fun i => ((D.r a i)⁻¹ - b) * x i) ≤ (2 + 2*b^2)*D.energy (grow B a) x := by
  let C := B.image (List.cons a)
  have hb : D.energy B x ≤ D.energy (grow B a) x := D.energy_mono subset_union_left _
  have hc : D.energy C x ≤ D.energy (grow B a) x := D.energy_mono subset_union_right _
  have he : D.energy C x = ∑ w ∈ B, (D.form (a::w) x)^2 :=
    sum_image (fun _ _ _ _ h => (List.cons.inj h).2)
  refine le_trans (b:=2*D.energy C x + 2*b^2*D.energy B x) ?_ ?_
  · rw [he,energy,energy,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    rw [filter_form]
    nlinarith [sq_nonneg (D.form (a::w) x + b * D.form w x)]
  · rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num))
      (mul_le_mul_of_nonneg_left hb (by positivity))

theorem frame_at (sep : D.Separate) (i : I) (S : Finset I) (hi : i ∉ S) :
    ∃ B : Finset (List A), ∃ c : ℝ, 0 < c ∧ ∀ x : I → ℝ,
      (∀ j ∉ insert i S, x j = 0) → x i ^ 2 ≤ c * D.energy B x := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{[]},1,one_pos,fun x hx => ?_⟩
    have he : D.form [] x = x i := by
      unfold form
      rw [sum_eq_single i]
      · simp [invR,rat]
      · intro j _ hj
        simp [hx j (by simpa)]
      · simp
    simp [energy,he]
  | @insert j S hj ih =>
    obtain ⟨a,ha⟩ := sep i j (not_or.mp (mt mem_insert.mpr hi)).1
    obtain ⟨B,c,hc,h⟩ := ih (fun he => hi (mem_insert_of_mem he))
    let d := (D.r a i)⁻¹ - (D.r a j)⁻¹
    have hd : d ≠ 0 := sub_ne_zero.mpr (fun h' => ha (inv_injective h'))
    refine ⟨grow B a,c * (2+2*((D.r a j)⁻¹)^2) / d^2,by positivity,fun x hx => ?_⟩
    let y (l : I) := ((D.r a l)⁻¹ - (D.r a j)⁻¹) * x l
    have hy : ∀ l ∉ insert i S, y l = 0 := by
      intro l hl
      by_cases he : l = j
      · simp [y,he]
      · simp [y,hx l (by simp only [mem_insert,not_or] at *;tauto)]
    have ht := (h y hy).trans (mul_le_mul_of_nonneg_left
      (D.energy_grow a B x (D.r a j)⁻¹) hc.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_ne_zero hd)]
    rw [show y i = d * x i from rfl,mul_pow] at ht
    linarith

theorem spanning (sep : D.Separate) :
    ∃ B : Finset (List A), ∃ c : ℝ, 0 < c ∧ ∀ x : I → ℝ, (∑ i, x i^2) ≤ c * D.energy B x := by
  choose B c hc h using fun i => D.frame_at sep i (univ.erase i) (notMem_erase _ _)
  let C := univ.biUnion B
  refine ⟨C,1+∑ i, c i,add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun i _ => (hc i).le),fun x => ?_⟩
  rw [add_mul,one_mul,sum_mul]
  refine le_add_of_nonneg_of_le (D.energy_nn C x) (sum_le_sum fun i _ => ?_)
  exact (h i x (by simp)).trans <| mul_le_mul_of_nonneg_left
    (D.energy_mono (subset_biUnion_of_mem B (mem_univ i)) x) (hc i).le

end DIFS

end DiagonalDimension
