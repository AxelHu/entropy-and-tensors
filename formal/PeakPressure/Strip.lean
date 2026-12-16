import PeakPressure.Limit

/-! A transverse cover alone pays the remaining case at the strip ceiling. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

open Filter

theorem strip_count {K : Set (ℝ × ℝ)} {d C n R : ℝ}
    (cover : profile K d C) (r : 0 ≤ R)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R)
    (hn : 0 ≤ n) {P : Finset (ℝ × ℝ)}
    (hp : separated P n) (hK : ∀ p ∈ P, p ∈ K) :
    (P.card:ℝ) ≤ C*(R+1)*dy ((1+d)*n) := by
  classical
  obtain ⟨F,hf,hg⟩ := cover n hn
  let T : ℝ → Finset (ℝ × ℝ) := fun x => P.filter fun p => |p.1-x| ≤ dy (-n)/2
  have hpos := dy_pos n
  have hcov : ∀ p ∈ P, ∃ x ∈ F, p ∈ T x := by
    intro p hm
    obtain ⟨x,hx,he⟩ := hg p (hK p hm)
    exact ⟨x,hx,mem_filter.mpr ⟨hm,he⟩⟩
  have ht : ∀ x ∈ F, ((T x).card:ℝ) ≤ (R+1)*dy n := by
    intro x _
    have hsep : separated (T x) n := fun p hm q hq =>
      hp p (mem_filter.mp hm).1 q (mem_filter.mp hq).1
    refine (count_column hsep (mul_nonneg hpos.le r) ?_).trans ?_
    · intro p h q g
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      obtain ⟨g1,g2⟩ := mem_filter.mp g
      rw [abs_sub_comm] at g2
      exact ⟨by linarith [abs_sub_le p.1 x q.1],
        mul_le_mul_of_nonneg_left (hR p (hK p h1) q (hK q g1)) hpos.le⟩
    · have he := dy_mono hn
      rw [dy_zero] at he
      linarith
  refine (count_cover _ hcov ht).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hf (mul_nonneg (by positivity) hpos.le)).trans ?_
  rw [add_mul 1 d,one_mul,dy_add]
  exact le_of_eq (by ring)

theorem strip_limit {K : Set (ℝ × ℝ)} {d R : ℝ}
    (cover : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ profile K (d+e) C)
    (r : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R) : upper K (1+d) := by
  intro t ht
  let e := (t-(1+d))/2
  have he : 0 < e := by unfold e;linarith
  obtain ⟨C,hc,hc'⟩ := cover e he
  have ht' := cubic_negligible (C*(R+1)) he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht'.and (eventually_ge_atTop 1))
  refine ⟨N, ?_⟩
  intro n hn P hp hK
  obtain ⟨h1,h2⟩ := hN n hn
  have h₃ := (le_mul_of_one_le_right (show 0 ≤ C*(R+1) by positivity)
    (one_le_pow₀ (show (1:ℝ) ≤ n by exact_mod_cast h2) (n:=3))).trans h1
  refine (strip_count hc' r hR (Nat.cast_nonneg n) hp hK).trans ?_
  refine (mul_le_mul_of_nonneg_right h₃ (dy_pos _).le).trans ?_
  rw [dy_scale]
  exact le_of_eq (by congr 1;unfold e;ring)

end PeakPressure
