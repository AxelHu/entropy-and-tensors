import SimilarityDimension.Powers
import SimilarityDimension.Occupied

/-! Outputs of a fixed real linear representation need polynomially many monomials, with coefficients of only linear bit length. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module
variable {A V I : Type*} [Fintype A] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [Fintype I]

omit [FiniteDimensional ℝ V] in
lemma next_comb {K : Type*} [Fintype K] (b : Basis K ℝ V) (f : V →ₗ[ℝ] ℝ) (z : V)
    {D : Finset ℝ} {h n : ℕ} (hf : ∀ i, f (b i) ∈ D)
    (hz : ∀ i, Comb (products D n) h (b.coord i z)) :
    Comb (products D (n+1)) (Fintype.card K*h) (f z) := by
  have he : f z = ∑ i, f (b i) * b.coord i z := by
    conv_lhs => rw [←b.sum_repr z]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm,Basis.coord_apply]
  rw [he]
  exact Comb.addMany _ fun i => (hz i).raise (hf i)

theorem output_comb (z : ∀ n : ℕ, W A n → V) (F : W A 1 → V →ₗ[ℝ] V)
    (T : I → V →ₗ[ℝ] ℝ)
    (h : ∀ n (x : W A n) (a : W A 1), z (n+1) (cat (x,a)) = F a (z n x)) :
    ∃ D : Finset ℝ, ∀ n (x : W A n) i,
      Comb (products D (n+2)) ((finrank ℝ V)^(n+1)) (T i (z n x)) := by
  let K := Fin (finrank ℝ V)
  let b := finBasis ℝ V
  let D₀ := univ.image (fun p : W A 0 × K => b.coord p.2 (z 0 p.1))
  let D₁ := univ.image (fun p : W A 1 × K × K => b.coord p.2.1 (F p.1 (b p.2.2)))
  let D₂ := univ.image (fun p : I × K => T p.1 (b p.2))
  let D := D₀ ∪ D₁ ∪ D₂
  have hh (n) (x : W A n) (i : K) :
      Comb (products D (n+1)) ((finrank ℝ V)^n) (b.coord i (z n x)) := by
    induction n generalizing i with
    | zero =>
      rw [pow_zero]
      exact Comb.singleton (prod_start (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨(x,i),mem_univ _,rfl⟩))))
    | succ n ih =>
      obtain ⟨⟨y,a⟩,rfl⟩ := (Fin.appendEquiv (α:=A) n 1).surjective x
      change Comb _ _ (b.coord i (z _ (cat (y,a))))
      rw [h,pow_succ']
      refine (next_comb b ((b.coord i).comp (F a)) (z n y) (fun j =>
        mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(a,i,j),mem_univ _,rfl⟩)))
        (ih y)).mono ?_
      simp
  refine ⟨D,fun n x i => (next_comb b (T i) (z n x) (fun j =>
    mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)) (hh n x)).mono ?_⟩
  rw [pow_succ']
  simp

end SimilarityDimension
