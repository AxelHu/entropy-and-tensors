import AffineEmbeddings.Slide

/-! Arrange all the payments by observation time. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

open AdditiveGrowth

namespace Model
variable {m : Model E F A} {P : Finset m.State} {s : m.State} {T t n : ℕ}

variable {δ : ℝ} {p : m.Palette δ} {u v : Bits n} {q : ℕ}
variable {d K i a R J M U : ℕ}

structure Schedule (n R t : ℕ) (I : Finset ℕ) : Prop where
  live : ∀ i ∈ I, i+n+R ≤ t
  apart : ∀ i ∈ I, ∀ j ∈ I, i < j → i+n+R ≤ j

lemma Schedule.sub {I I' : Finset ℕ} (h : Schedule n R t I) (hs : I' ⊆ I) :
    Schedule n R t I' :=
  ⟨fun i hi => h.live i (hs hi),fun i hi j hj => h.apart i (hs hi) j (hs hj)⟩

def starts (n M : ℕ) := (range M).image fun i => 2*n*i

def eligible (n R J M t : ℕ) :=
  (starts n M).filter (fun i => i+n+R ≤ t ∧ t < i+n+R+J)

lemma eligible_schedule (hn : R ≤ n) (J M t : ℕ) :
    Schedule n R t (eligible n R J M t) := by
  refine ⟨fun _ hi => (mem_filter.mp hi).2.1,?_⟩
  intro i hi j hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
  obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
  intro h
  have hxy : x < y := by
    by_contra! he
    exact h.not_ge (Nat.mul_le_mul_left _ he)
  have hh := Nat.mul_le_mul_left (2*n) hxy
  rw [Nat.mul_succ] at hh
  omega

def offer (p : m.Palette δ) (s : m.State) (ω : Bits T) (t n K i : ℕ) :=
  packet p s ω i n (t-(i+n)) K

def dues (p : m.Palette δ) (s : m.State) (ω : Bits T) (t n K : ℕ) (I : Finset ℕ) :=
  ∑ i ∈ I, Real.log #(offer p s ω t n K i)

lemma collected_eq (p : m.Palette δ) (s : m.State) (ω : Bits T) (K : ℕ)
    (hn : 0 < n) (ht : 2*n*M+(R+J) ≤ U) :
    collected p s ω n K R J M =
    ∑ t ∈ range U, dues p s ω t n K (eligible n R J M t) := by
  unfold dues eligible
  simp_rw [sum_filter]
  rw [sum_comm]
  unfold starts
  rw [sum_image (by exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (show 0 < 2*n by omega) h)]
  apply sum_congr rfl
  intro i hi
  have hu := valid_mark (mem_range.mp hi) (le_refl (2*n*M))
  rw [← sum_filter]
  refine sum_bij (fun j _ => 2*n*i+n+R+j) ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_range.mp hj
    simp only [mem_filter,mem_range]
    omega
  · exact fun _ _ _ _ h => Nat.add_left_cancel h
  · intro t ht
    rw [mem_filter,mem_range] at ht
    exact ⟨t-(2*n*i+n+R),mem_range.mpr (by omega),Nat.add_sub_of_le ht.2.1⟩
  · intro j _
    rw [offer,show 2*n*i+n+R+j-(2*n*i+n) = R+j by omega]
    rfl

end Model
end AffineEmbeddings
