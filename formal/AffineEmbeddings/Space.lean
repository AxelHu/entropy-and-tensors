import AffineEmbeddings.Oscillation
import AffineEmbeddings.Rates

/-! How to count separated translations at an exact cost per scale. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
variable (m : Model E F A)

def unit (n : ℕ) := (m.g / 8) * m.α^n

lemma unit_pos (n : ℕ) : 0 < m.unit n :=
  mul_pos (div_pos m.gp (by norm_num)) (m.apow n)

lemma unit_shift (n k : ℕ) : m.unit (n+k) = m.unit n * m.α^k := by
  rw [unit,unit,pow_add,mul_assoc]

lemma unit_anti : Antitone m.unit :=
  fun _ _ h => mul_le_mul_of_nonneg_left (m.pow_antitone h) (div_pos m.gp (by norm_num)).le

def State.anchor {m : Model E F A} (s : m.State) := ev s.emb m.z

lemma State.anchor_mem {m : Model E F A} (s : m.State) : s.anchor ∈ m.Y :=
  s.law.fits _ m.hz

structure Pool (m : Model E F A) (n : ℕ) (P : Finset m.State) : Prop where
  same : ∀ s ∈ P, ∀ t ∈ P, s.size = t.size
  tube : ∀ s ∈ P, ∀ t ∈ P, Osc m.X s.emb t.emb (m.unit n/4)
  apart : ∀ s ∈ P, ∀ t ∈ P, s ≠ t → m.unit n ≤ dist s.anchor t.anchor

lemma singleton_pool (n : ℕ) (s : m.State) : m.Pool n {s} := by
  refine ⟨?_,?_,?_⟩
  · simp
  · intro a ha b hb x _ y _
    rw [mem_singleton.mp ha,mem_singleton.mp hb,delta,delta,sub_self,sub_self,dist_self]
    exact (div_pos (m.unit_pos _) (by norm_num)).le
  · simp

variable [Fintype A]

lemma count_codes {Ω : Type*} (S : Finset Ω) (f : Ω → F)
    (hy : ∀ i ∈ S, f i ∈ m.Y) {r : ℝ}
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r ≤ dist (f i) (f j))
    {n : ℕ} (hn : m.M^n * m.D < r) :
    #S ≤ (Fintype.card A+2)^(2*n+1) := by
  let w := fun i => m.read (m.M^n) (f i)
  have h (i) (hi : i ∈ S) : Cut m.ψ (m.M^n) (w i) ∧ cyl m.ψ m.Y (w i) (f i) :=
    m.read_spec (pow_pos m.mp _) (hy _ hi)
  have hm : Set.MapsTo w ↑S ↑(short A n) :=
    fun _ hi => mem_short.mpr ((h _ hi).1.length m.up le_rfl)
  apply (card_le_card_of_injOn _ hm ?_).trans (card_short _ _)
  intro i hi j hj he
  by_contra hne
  have h' := (h j hj).2
  rw [← he] at h'
  exact hn.not_ge ((hd i hi j hj hne).trans ((h i hi).2.close h' (h i hi).1 m.dp.le m.dy))

lemma count_uniform (r : ℝ) (hr : 0 < r) :
    ∃ B : ℕ, ∀ {Ω : Type*} (S : Finset Ω) (f : Ω → F), (∀ i ∈ S, f i ∈ m.Y) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → r ≤ dist (f i) (f j)) → #S ≤ B := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hr m.dp) m.Mlt
  exact ⟨_,fun S f hy h => m.count_codes S f hy h ((lt_div_iff₀ m.dp).mp hn)⟩

def spend := (exists_pow_lt_of_lt_one (div_pos (div_pos m.gp (by norm_num : (0:ℝ)<8)) m.dp)
  m.Mlt).choose

lemma Pool.count {m : Model E F A} {n : ℕ} {P : Finset m.State} (h : m.Pool n P) :
    #P ≤ (Fintype.card A+2)^(2*(m.spend + m.delay*n)+1) := by
  apply m.count_codes P State.anchor (fun s _ => s.anchor_mem) h.apart
  have hs : m.M^m.spend < m.g/8 / m.D :=
    (exists_pow_lt_of_lt_one (div_pos (div_pos m.gp (by norm_num : (0:ℝ)<8)) m.dp)
      m.Mlt).choose_spec
  rw [pow_add,mul_right_comm,unit]
  exact (mul_lt_mul_of_pos_right ((lt_div_iff₀ m.dp).mp hs) (pow_pos m.mp _)).trans_le
    (mul_le_mul_of_nonneg_left (m.delayed n) (div_pos m.gp (by norm_num)).le)

end Model

end AffineEmbeddings
