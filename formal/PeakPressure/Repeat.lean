import PeakPressure.Lower
import PeakPressure.Marker

/-! A single fixed-length collection of words with common costs provides repeated packings. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

theorem repeat_family {a b : ι → ℝ} {k : ℕ} {A B : ℝ} (W : Finset (List ι))
    (hW : ∀ w ∈ W, w.length = k ∧ total a w = A ∧ total b w = B)
    (m : ℕ) : ∃ V : Finset (List ι), V.card = W.card^m ∧
      ∀ w ∈ V, w.length = m*k ∧ total a w = (m:ℝ)*A ∧ total b w = (m:ℝ)*B := by
  classical
  induction m with
  | zero => exact ⟨{[]},by simp,by simp [total]⟩
  | succ m ih =>
    obtain ⟨V,hv,hV⟩ := ih
    let f : List ι × List ι → List ι := fun p => p.1++p.2
    refine ⟨(W ×ˢ V).image f,?_,?_⟩
    · have hin : Set.InjOn f ↑(W ×ˢ V) := by
        intro p hp q hq he
        have hl := (hW _ (mem_product.mp hp).1).1.trans (hW _ (mem_product.mp hq).1).1.symm
        obtain ⟨h1,h2⟩ := List.append_inj he hl
        exact Prod.ext h1 h2
      rw [card_image_iff.mpr hin,card_product,hv,pow_succ']
    · intro u hu
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
      obtain ⟨hl,ha,hb⟩ := hW _ (mem_product.mp hp).1
      obtain ⟨hl',ha',hb'⟩ := hV _ (mem_product.mp hp).2
      unfold f
      rw [List.length_append,hl,hl',total_app,total_app,ha,ha',hb,hb',Nat.cast_succ]
      exact ⟨by ring,by ring,by ring⟩

theorem dy_repeat (m : ℕ) (x : ℝ) : dy ((m:ℝ)*x) = (dy x)^m := by
  rw [mul_comm,dy,dy, Real.rpow_mul_natCast (by norm_num)]

theorem thin_relax {P : Finset (ℝ × ℝ)} {e f : ℝ} (h : thin P e) (hef : e ≤ f) :
    thin P f := fun p hp q hq hq' => h p hp q hq (hq'.trans (dy_mono (neg_le_neg hef)))

def packed (K : Set (ℝ × ℝ)) (n t : ℝ) : Prop :=
  ∃ Q : Finset (ℝ × ℝ), separated Q n ∧ (∀ q ∈ Q, q ∈ K) ∧ dy t ≤ (Q.card:ℝ)

theorem numeric_lower {W P Q k m : ℕ} {d A B h t n : ℝ}
    (hc : W^m * P ≤ Q*(m*k+1)) (hw : dy h ≤ (W:ℝ))
    (hp : dy (d*((m:ℝ)*(B-A))) ≤ (P:ℝ))
    (hpaid : dy (t*n)*((m:ℝ)*k+1) ≤ dy ((m:ℝ)*(h+d*(B-A)))) :
    dy (t*n) ≤ (Q:ℝ) := by
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (m:ℝ)*k+1 by positivity)).mp
  refine hpaid.trans ?_
  rw [mul_add (m:ℝ) h,dy_add,dy_repeat m h,mul_left_comm (m:ℝ) d]
  refine (mul_le_mul (pow_le_pow_left₀ (dy_pos _).le hw _) hp (dy_pos _).le (by positivity)).trans ?_
  exact_mod_cast hc

end PeakPressure
