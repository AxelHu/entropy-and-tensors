import WeakEmbeddings.Partition

/-! Revealing a binary prefix has exactly the expected cost. No stochastic-process axioms. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

open AdditiveGrowth
variable {T i W : ℕ} {A : Type*}

def pre (i : ℕ) (x : Bits T) := frag x 0 i

lemma pre_eq {x y : Bits T} : pre i x = pre i y ↔ block x 0 i = block y 0 i := by
  rw [pre,pre,frag,frag,List.ofFn_injective.eq_iff]

lemma pre_plus (x : Bits T) (i W : ℕ) :
    pre (i+W) x = pre i x ++ frag x i W := by simp [pre,frag_cat]

lemma pre_plus_eq {x y : Bits T} :
    pre (i+W) x = pre (i+W) y ↔ pre i x = pre i y ∧ block x i W = block y i W := by
  rw [pre_plus,pre_plus]
  constructor
  · intro h
    have h₁ := congrArg (List.take i) h
    have h₃ : pre i x = pre i y := by
      rw [List.take_append_of_le_length (by simp [pre]),
        List.take_append_of_le_length (by simp [pre])] at h₁
      rw [List.take_of_length_le (by simp [pre]),List.take_of_length_le (by simp [pre])] at h₁
      exact h₁
    rw [h₃,List.append_right_inj] at h
    exact ⟨h₃,List.ofFn_injective h⟩
  rintro ⟨h,h'⟩
  rw [h,frag,frag,h']

lemma pre_mono {j : ℕ} {x y : Bits T} (h : i ≤ j) (he : pre j x = pre j y) :
    pre i x = pre i y := by
  rw [← Nat.add_sub_of_le h] at he
  exact (pre_plus_eq.mp he).1

lemma pre_cost (h : i ≤ T) (x : Bits T) :
    cost univ (pre i) x = Real.log ((2:ℝ)^i) := by
  have hm := pulse_resample (i:=0) (n:=i) (T:=T) (by omega) (block x 0 i)
    (fun _ => True) (by simp)
  simp only [true_and] at hm
  rw [av_const univ_nonempty,av_pulse] at hm
  have hh : pulse True / (2:ℝ)^i = count (univ : Finset (Bits T)) (pre i) (pre i x) / (#(univ : Finset (Bits T)):ℝ) := by
    rw [hm,count]
    congr 3
    ext y
    simp only [fibre,mem_filter,pre_eq]
  rw [cost,← inv_inv ((#(univ : Finset (Bits T)):ℝ)/_),inv_div,← hh,inv_div]
  simp [pulse]

def surprise (i : ℕ) (g : Bits T → A) (x : Bits T) :=
  cost (fibre univ (pre i) (pre i x)) g x

def key (i : ℕ) (g : Bits T → A) (x : Bits T) := (pre i x,g x)

lemma label_step (h : i+W ≤ T) (g : Bits T → A) (x : Bits T) :
    cost (fibre univ (key i g) (key i g x)) (fun y => block y i W) x =
      Real.log ((2:ℝ)^W) + surprise (i+W) g x - surprise i g x := by
  have he : cost univ (fun y => (key i g y,block y i W)) x =
      cost univ (fun y => (pre (i+W) y,g y)) x := by
    unfold cost count
    have hf : fibre univ (fun y => (key i g y,block y i W)) (key i g x,block x i W) =
        fibre univ (fun y => (pre (i+W) y,g y)) (pre (i+W) x,g x) := by
      ext y
      simp only [fibre,mem_filter,Prod.mk.injEq,key,pre_plus_eq]
      tauto
    rw [hf]
  rw [cost_split (mem_univ x) (key i g),cost_split (mem_univ x) (pre (i+W)),show key i g = (fun z => (pre i z,g z)) by rfl,
    cost_split (mem_univ x) (pre i),pre_cost h,pre_cost (show i ≤ T by omega),
    pow_add,Real.log_mul (by positivity) (by positivity)] at he
  unfold surprise key
  linarith only [he]

end WeakEmbeddings
