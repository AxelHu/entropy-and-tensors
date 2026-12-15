import WeakEmbeddings.Signals
import WeakEmbeddings.Harvest
import AffineEmbeddings.Schedule

/-! Prices collected at a common terminal observation, by residue of the start. -/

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
variable {U V : ℕ}

def eligible (l H W n U R J t : ℕ) :=
  (range U).filter (fun i => i+n+R ≤ t ∧ t < i+n+R+J ∧ e.Uses a l H W n i)

def strip (l H W n U R J t k : ℕ) :=
  (e.eligible a l H W n U R J t).filter (fun i => i % (2*n) = k)

lemma scheduled (hn : R ≤ n) (l H W U J t k : ℕ) :
    Model.Schedule n R t (e.strip a l H W n U R J t k) := by
  refine ⟨fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2.1,?_⟩
  intro x hx y hy h
  have := spaced_mod h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  omega

def dues (l H W n U R J t k K : ℕ) (δ : ℝ) :=
  ∑ i ∈ e.strip a l H W n U R J t k, Real.log #(e.offer a l H n i t δ K)

lemma by_strip (hn : 0 < n) (l H W U R J t K : ℕ) (δ : ℝ) :
    (∑ k ∈ range (2*n), e.dues a l H W n U R J t k K δ) =
    ∑ i ∈ e.eligible a l H W n U R J t, Real.log #(e.offer a l H n i t δ K) := by
  have hp (x : ℕ) (_ : x ∈ e.eligible a l H W n U R J t) :
      x % (2*n) ∈ range (2*n) := mem_range.mpr (Nat.mod_lt _ (by omega))
  exact sum_fiberwise_of_maps_to hp _

lemma collect_page (hn : 0 < n) (hv : U+n+R+J ≤ V)
    (l H W K : ℕ) (δ : ℝ) :
    (∑ i ∈ range U, e.wages a l H W n i δ K R J) =
    ∑ t ∈ range V, ∑ k ∈ range (2*n), e.dues a l H W n U R J t k K δ := by
  simp_rw [e.by_strip a hn,eligible,sum_filter]
  rw [sum_comm (s:=range V)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [← sum_filter]
  by_cases hh : e.Uses a l H W n i
  · refine sum_bij (fun j _ => i+n+R+j) ?_ ?_ ?_ ?_
    · intro j hj
      have := mem_range.mp hj
      simp only [mem_filter,mem_range,hh,and_true]
      omega
    · exact fun _ _ _ _ h => Nat.add_left_cancel h
    · intro t ht
      rw [mem_filter,mem_range] at ht
      exact ⟨t-(i+n+R),mem_range.mpr (by omega),Nat.add_sub_of_le ht.2.1⟩
    · intro j _
      rw [e.offer_payment a hh,show i+n+R+j-(i+n) = R+j by omega]
  simp [wages,amount,hh]

lemma collect (hn : 0 < n) (hv : U+n+R+J ≤ V) (l H W K : ℕ) (δ : ℝ) :
    total (fun a i => e.wages a l H W n i δ K R J) U =
    total (fun a t => ∑ k ∈ range (2*n), e.dues a l H W n U R J t k K δ) V := by
  unfold total
  rw [← av_sum,← av_sum]
  exact av_congr fun a _ => e.collect_page a hn hv l H W K δ

end Book
end World
end WeakEmbeddings
