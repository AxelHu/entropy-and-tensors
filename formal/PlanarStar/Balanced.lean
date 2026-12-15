import PlanarStar.Cone

/-! The four-point inequality at a fixed observer, valid for every
nonnegative balanced circular distribution, including repetitions. -/
open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι]

def Balanced (x μ : ι → ℝ) : Prop :=
  (∑ i, μ i*cos (x i)) = 0 ∧ (∑ i, μ i*sin (x i)) = 0

lemma Balanced.translate {x μ : ι → ℝ} (hb : Balanced x μ) (u : ℝ) :
    Balanced (fun i => x i-u) μ := by
  simp only [Balanced,cos_sub,sin_sub,mul_add,mul_sub,←mul_assoc,
    sum_add_distrib,sum_sub_distrib,← sum_mul,hb.1,hb.2,zero_mul,add_zero,sub_zero,and_self]

lemma Qualified.weighted {f : ℝ → ℝ} (hf : Qualified f)
    (x μ : ι → ℝ) (hp : ∀ i,0 ≤ μ i)
    (hr : ∀ i, x i ∈ Set.Ico 0 (2*π)) (hb : Balanced x μ) :
    0 ≤ ∑ i, μ i*f (x i) := by
  let s := univ.image x
  let w := fun p => ∑ i with x i=p, μ i
  have hx (i) (_ : i ∈ univ) : x i ∈ s := mem_image_of_mem x (mem_univ _)
  have hw (g : ℝ → ℝ) : ∑ p ∈ s, w p*g p = ∑ i, μ i*g (x i) := by
    rw [← sum_fiberwise_of_maps_to hx (fun i => μ i*g (x i))]
    apply sum_congr rfl; intro p _
    unfold w;rw [sum_mul]
    apply sum_congr rfl;intro i hi
    rw [(mem_filter.mp hi).2]
  rw [← hw f]
  apply hf.on_angles s w (fun p _ => sum_nonneg (fun i _ => hp i)) _
    ((hw cos).trans hb.1) ((hw sin).trans hb.2)
  intro p h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact hr i

theorem test_balanced (x μ a : ι → ℝ) (z : Vec 2) (u : ℝ) (hp : ∀ i,0 ≤ μ i)
    (hb : Balanced x μ) : 0 ≤ ∑ i, μ i * test x a z (x i) u := by
  have hex (i : ι) : ∃ v : ℝ, v ∈ Set.Ico 0 (2*π) ∧
      cos v = cos (x i-u) ∧ sin v = sin (x i-u) := by
    obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) (x i-u) 0
    simp only [zero_add,zsmul_eq_mul] at h
    exact ⟨_,h,cos_sub_int_mul_two_pi _ _,sin_sub_int_mul_two_pi _ _⟩
  choose v hv hc hs using hex
  have hvb : Balanced v μ := by
    simp only [Balanced,hc,hs]
    exact hb.translate u
  let y := fun i => unshift false u (x i)
  let t := turn false u z
  have ht := (test_qualified y a t).weighted v μ hp hv hvb
  have he (i) : test y a t (v i) 0 = test x a z (x i) u := by
    rw [test_rep y a t (hc i) (hs i) (rfl : cos 0=cos 0) rfl]
    unfold y t
    rw [test_shift]
    simp [shift]
  simpa only [he] using ht

end PlanarStar
