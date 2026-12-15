import WeakEmbeddings.Rare
import WeakEmbeddings.Distant
import WeakEmbeddings.Information

/-! Conditional fresh bits suffice to mark states. No underlying iid transition is assumed. -/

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


open AdditiveGrowth

namespace Book
variable (e : m.Book θ T B) (a : Page B T)

def cell (i H : ℕ) :=
  fibre univ (key i (e.old a.1 i H)) (key i (e.old a.1 i H) a.2)

lemma in_cell (i H : ℕ) : a.2 ∈ e.cell a i H := in_class (mem_univ _) _

lemma cell_ne (i H : ℕ) : (e.cell a i H).Nonempty := ⟨_,e.in_cell a i H⟩

lemma cell_iff {ω : Bits T} :
    ω ∈ e.cell a i H ↔ e.Same a (a.1,ω) i H := by
  rw [cell,class_spec,e.same_key, and_iff_right (mem_univ _)]

lemma same_rev {b : Page B T} (h : e.Same a b i H) : e.Same b a i H :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

lemma by_cells (i H : ℕ) {f g : Page B T → ℝ}
    (h : ∀ a : Page B T,
      av (e.cell a i H) (fun ω => f (a.1,ω)) ≤ av (e.cell a i H) (fun ω => g (a.1,ω))) :
    av univ f ≤ av univ g := by
  rw [av_page,av_page]
  apply av_le
  intro r _
  exact on_representatives (key i (e.old r i H)) (fun ω _ => h (r,ω))

lemma constant_cell {f : Page B T → ℝ}
    (h : ∀ b, e.Same a b i H → f b = f a) :
    av (e.cell a i H) (fun ω => f (a.1,ω)) = f a := by
  refine Eq.trans ?_ (av_const (e.cell_ne a i H) (f a))
  exact av_congr (fun _ hx => h _ ((e.cell_iff a).mp hx))

def visit (K : Set (Emb E F)) (l H W i : ℕ) :=
  e.OpenAt a l H W i ∧ e.state a l i ∈ K

def marked (K : Set (Emb E F)) (u : Bits n) (l H W i : ℕ) :=
  e.visit a K l H W i ∧ block a.2 i n = u

lemma same_visit {b : Page B T} (h : e.Same a b i H) {K : Set (Emb E F)}
    (ha : e.visit a K l H W i) : e.visit b K l H W i :=
  ⟨e.same_open h ha.1,by
    rw [e.same_state a h ha.1.2.2.1 (by have := ha.1.2.1;omega)]
    exact ha.2⟩

lemma mark_day (K : Set (Emb E F)) (u : Bits n) (l H i : ℕ) (hw : n ≤ W) :
    av univ (fun a => pulse (e.visit a K l H W i)) / (2*2^n) ≤
      av univ (fun a => pulse (e.marked a K u l H W i)) := by
  rw [← av_div]
  apply e.by_cells i H
  intro a
  rw [av_div,e.constant_cell a (f:=fun b => pulse (e.visit b K l H W i))
    (fun b hb => congrArg pulse (propext
      ⟨e.same_visit b (e.same_rev a hb),e.same_visit a hb⟩))]
  by_cases ha : e.visit a K l H W i
  · have he : av univ (fun v => pulse (v = u)) = 1 / (2:ℝ)^n := by
      rw [av,bits_card,sum_eq_single u]
      · simp [pulse]
      · intro v _ hne
        simp [pulse,hne]
      simp
    rw [pulse,if_pos ha,mul_comm (2:ℝ),show 1 / (2^n*2:ℝ) = 1 / (2:ℝ)^n / 2 by ring]
    rw [← he]
    exact Ready.lower ha.1.2.2.2 hw (fun _ => pulse_nonneg _) (fun y hy =>
      pulse_mono (fun hh => ⟨e.same_visit a ((e.same_key a).mpr hy) ha,hh⟩))
  rw [pulse,if_neg ha,zero_div]
  exact av_nonneg fun _ _ => pulse_nonneg _

lemma mark_visits (K : Set (Emb E F)) (u : Bits n) (l H : ℕ) (hw : n ≤ W) :
    visits K e l H W / (2*2^n) ≤ av univ (fun a =>
      ∑ i ∈ range T, pulse (e.marked a K u l H W i)) := by
  rw [visits,av_sum,av_sum,sum_divide]
  exact sum_le_sum fun i _ => e.mark_day K u l H i hw

end Book
end World
end WeakEmbeddings
