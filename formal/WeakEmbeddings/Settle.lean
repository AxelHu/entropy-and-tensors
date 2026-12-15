import WeakEmbeddings.Small

/-! The cutoff can never bind: positive prices are quantized in units of at least log two. -/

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

variable {K L R P c t s j' : ℕ} {δ ε : ℝ}

open AdditiveGrowth
open scoped Pointwise
variable {h b C : ℝ} {S : Finset F} {I : Finset ℕ} {X : Set F}


lemma settle {X Y : ℝ} (f : ℕ → ℕ) (hx : 0 ≤ X) (hb : 0 < b)
    (hy : Y < b*L*Real.log 2)
    (hh : ∀ J ⊆ I, #J ≤ L → X + b*∑ i ∈ J, Real.log (f i) ≤ Y) :
    X + b*∑ i ∈ I, Real.log (f i) ≤ Y := by
  let E := I.filter fun i => 2 ≤ f i
  have hei : E ⊆ I := filter_subset _ _
  have hsize : #E ≤ L := by
    by_contra! he
    obtain ⟨J,hj,hc⟩ := exists_subset_card_eq he.le
    have hm := hh J (hj.trans hei) hc.le
    have hd : L*Real.log 2 ≤ ∑ i ∈ J, Real.log (f i) := by
      calc
        _ = ∑ _ ∈ J, Real.log 2 := by rw [sum_const,hc,nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun j h' => Real.log_le_log (by norm_num)
          (by exact_mod_cast (mem_filter.mp (hj h')).2)
    linarith only [mul_le_mul_of_nonneg_left hd hb.le,hm,hy,hx]
  have heq : (∑ i ∈ E, Real.log (f i)) = ∑ i ∈ I, Real.log (f i) := by
    refine sum_subset hei ?_
    intro i hi hi'
    have hu : ¬ 2 ≤ f i := fun hv => hi' (mem_filter.mpr ⟨hi,hv⟩)
    rcases (by omega : f i = 0 ∨ f i = 1) with hz|hz <;> simp [hz]
  rw [← heq]
  exact hh E hei hsize

variable [FiniteDimensional ℝ F]

def Enough (m : World E F A) (h b C : ℝ) (K L : ℕ) :=
  h*(4*(K:ℝ)) + C + (4*(K:ℝ)+1)*m.allowance < b*L*Real.log 2

lemma enough (m : World E F A) (h₀ : 0 ≤ h) (hb : 0 < b) (hC : 0 ≤ C) :
    ∃ u : ℕ, 0 < u ∧ ∀ K : ℕ, 0 < K → m.Enough h b C K (u*K) := by
  have hp := mul_pos hb (Real.log_pos (by norm_num : (1:ℝ)<2))
  have ha := m.allowance_nn
  obtain ⟨u,hu⟩ := exists_nat_gt ((4*h + C + 5*m.allowance)/(b*Real.log 2))
  have hu' := lt_of_le_of_lt (div_nonneg (by positivity) hp.le) hu
  refine ⟨u,by exact_mod_cast hu',?_⟩
  intro K hK
  have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hu) (Nat.cast_pos.mpr hK)
  have h₂ := le_mul_of_one_le_right hC (show (1:ℝ) ≤ K by exact_mod_cast hK)
  have h₃ := le_mul_of_one_le_right ha (show (1:ℝ) ≤ K by exact_mod_cast hK)
  rw [Enough,Nat.cast_mul]
  linarith only [h₁,h₂,h₃]

namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {J U V : ℕ} [FiniteDimensional ℝ E]

lemma settle_day (h₀ : 0 ≤ h) (hC : 0 ≤ C) (hb : 0 < b) (hp : m.Price b C)
    (hc : m.Capped (θ*m.α^l) (4*K) P h) (hL : m.Enough h b C K L)
    (h' : m.Plan l K L R P δ ε) (hg : m.margin l ≤ 1)
    (ht : t+W ≤ T) (hr : l ≤ R) (hh : V+l ≤ H) (hw : V+P ≤ W)
    (hs : Model.Schedule n R t I) (ha : e.Current a l H W V n t I) :
    e.value l H W V K t a + b*e.takings a l H n t K δ I ≤ e.rent a l H W V t K h C := by
  apply settle (fun i => #(e.offer a l H n i t δ K)) (Real.log_natCast_nonneg _) hb
    (L:=L)
  · apply lt_of_le_of_lt _ hL
    rw [rent,pulse]
    split
    · rw [mul_one]
    rw [mul_zero]
    exact add_le_add le_rfl (by have := m.allowance_nn;positivity)
  exact fun J hj hl => e.small a h₀ hC hp hc h' hg ht hr hh hw
    (hs.sub hj) (fun i hi => ha i (hj hi)) hl

end Book
end World
end WeakEmbeddings
