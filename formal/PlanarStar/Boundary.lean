import PlanarStar.Smooth

/-! Pass to observers on a support direction and to antipodal pairs. -/
open Real Finset Filter Topology
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι]

lemma cont_test {T : Type*} [TopologicalSpace T] (x a : ι → ℝ) (z : Vec 2)
    {u v : T → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun t => test x a z (u t) (v t) := by
  have hf : Continuous (field x a z) := by
    change Continuous fun t => field x a z t
    simp only [field,potential,K,chord,dot_eq]
    fun_prop
  have hz : Continuous (dot z) := by
    change Continuous fun t => dot z t
    simp only [dot_eq];fun_prop
  have hc : Continuous fun t => chord (v t) (u t) := by unfold chord;fun_prop
  have hg : Continuous fun t => G (v t) (u t) := by unfold G;fun_prop
  have hq := cont_quot x a z hu hv
  unfold test fee bill
  fun_prop

def three (t : ℝ → ℝ → ℝ) (u v w : ℝ) :=
  sin (2*(w-v))*t 0 (2*u) + sin (2*v)*t (2*w) (2*u) +
    sin (2*w)*t (π+2*v) (2*u)

lemma Inside.three_test {u v w : ℝ} (h : Inside u v w)
    (x a : ι → ℝ) (z : Vec 2) : 0 ≤ three (test x a z) u v w := by
  have ht := h.test_sum x a z
  simp [Fin.sum_univ_succ,masses,angles,half,div_mul_eq_mul_div,← add_div] at ht
  have he := (le_div_iff₀ h.den).mp ht
  rw [zero_mul] at he
  unfold three
  rw [show π+2*v=2*(π/2+v) by ring,sin_two_mul,sin_two_mul,sin_two_mul]
  linarith

lemma three_test (x a : ι → ℝ) (z : Vec 2) {u v w : ℝ}
    (h₁ : 0 ≤ u) (h₂ : u ≤ v) (h₃ : v ≤ w) (h₄ : w ≤ π/2) :
    0 ≤ three (test x a z) u v w := by
  let q := fun t s r : ℝ => s+t*(r-s)
  have hc (s r : ℝ) : Continuous fun t => q t s r := by unfold q;fun_prop
  let f := fun t => three (test x a z) (q t u α₀) (q t v β₀) (q t w γ₀)
  have hf : Continuous f := by
    have ht := @cont_test ι _ ℝ _ x a z
    unfold f three
    fun_prop (disch := assumption)
  have hl : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (three (test x a z) u v w)) := by
    simpa [f,q] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))] with t ht ht'
  have hi : 0 < t := ht
  have hs (s s' r r' : ℝ) (h : s ≤ s') (k : r < r') : q t s r < q t s' r' := by
    unfold q
    linarith [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr h),
      mul_pos hi (sub_pos.mpr k)]
  refine Inside.three_test ⟨?_,hs _ _ _ _ h₂ inside₀.ab,hs _ _ _ _ h₃ inside₀.bc,?_⟩ x a z
  · simpa [q] using hs _ _ _ _ h₁ inside₀.a0
  · simpa [q] using hs _ _ _ _ h₄ inside₀.cp

lemma shifted_three (x a : ι → ℝ) (z : Vec 2) (s : Bool) (r : ℝ)
    {u v w : ℝ} (h₁ : 0 ≤ u) (h₂ : u ≤ v) (h₃ : v ≤ w) (h₄ : w ≤ π/2) :
    0 ≤ three (fun p q => test x a z (shift s r p) (shift s r q)) u v w := by
  simpa only [three,test_shift] using
    three_test (fun i => unshift s r (x i)) a (turn s r z) h₁ h₂ h₃ h₄

end PlanarStar
