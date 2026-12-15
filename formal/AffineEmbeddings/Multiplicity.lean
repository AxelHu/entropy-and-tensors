import AffineEmbeddings.Branch

/-! Even a singular nonconstant map generates a linear amount of target address information. -/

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

lemma Branch.at_most (hb : m.Branch d) (s : m.State) (I : Finset (Bits d))
    (hi : ∀ x ∈ I, ∀ y ∈ I, s.out x = s.out y) : #I ≤ 2^d-1 := by
  obtain ⟨x,y,he⟩ := hb s
  have hp : I ⊂ univ := by
    refine ⟨subset_univ _,?_⟩
    intro hu
    exact he (hi x (hu (mem_univ _)) y (hu (mem_univ _)))
  have hh := card_lt_card hp
  rw [bits_card] at hh
  omega

lemma Branch.bound (hb : m.Branch d) (s : m.State) (I : Finset (Bits n))
    (hi : ∀ x ∈ I, ∀ y ∈ I, s.out x = s.out y) (e : ℕ) (hn : n = d*e) :
    #I ≤ (2^d-1)^e := by
  induction e generalizing s n with
  | zero =>
    rw [pow_zero]
    apply (card_le_univ _).trans
    rw [← card_univ,bits_card,hn,mul_zero,pow_zero]
  | succ e ih =>
    let h := fun x : Bits n => block x 0 d
    let t := fun x : Bits n => block x d (d*e)
    let D := I.image h
    let J := fun b => I.filter (fun x => h x = b)
    have hs (x : Bits n) : List.ofFn x = List.ofFn (h x) ++ List.ofFn (t x) :=
      split_bits x (by rw [hn,Nat.mul_succ,Nat.add_comm])
    have he (x : Bits n) : s.out x = s.out (h x) ++ (s.fin (h x)).out (t x) := by
      rw [State.out,hs,State.emit_cat];rfl
    have hd : #D ≤ 2^d-1 := by
      apply hb.at_most s
      intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      have hvu := hi u hu v hv
      rw [he u,he v] at hvu
      exact Cut_equal (s.cut _) (by rw [same_radius s (h u) (h v)]; exact s.cut _) hvu
    have hc (b : Bits d) (_ : b ∈ D) : #(J b) ≤ (2^d-1)^e := by
      have ht : Set.InjOn t ↑(J b) := by
        intro x hx y hy heq
        apply List.ofFn_injective
        rw [hs x,hs y,heq,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
      rw [← card_image_of_injOn ht]
      refine ih (s.fin b) _ ?_ rfl
      intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      have hvu := hi u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
      rw [he u,he v,(mem_filter.mp hu).2,(mem_filter.mp hv).2] at hvu
      exact List.append_cancel_left hvu
    rw [card_eq_sum_card_fiberwise (f:=h) (t:=D) (fun x hx => mem_image_of_mem _ hx),pow_succ']
    apply (sum_le_card_nsmul D (fun b => #(J b)) _ hc).trans
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hd

def info (d : ℕ) := ((d:ℝ)*Real.log 2 - Real.log (↑(2^d-1:ℕ):ℝ))/d

lemma info_pos (h : 0 < d) : 0 < info d := by
  have hh : 1 < (2:ℕ)^d := one_lt_pow₀ (by norm_num) h.ne'
  have hpos : (0:ℝ) < ↑(2^d-1:ℕ) := by exact_mod_cast (show 0 < (2:ℕ)^d-1 by omega)
  have hl := Real.log_lt_log hpos (show (↑(2^d-1:ℕ):ℝ)<↑(2^d:ℕ) by
    exact_mod_cast (show (2:ℕ)^d-1 < 2^d by omega))
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hl
  exact div_pos (sub_pos.mpr hl) (Nat.cast_pos.mpr h)

lemma load_lower [Fintype A] {j e : ℕ} (p : m.Palette δ) (h : s.emb ∉ m.bad n j)
    (hq : m.D*m.α^q ≤ m.α^j) (hb : m.Branch d) (hd : 0 < d) (he : n = d*e) :
    n*info d ≤ load p s n q := by
  have hh (x : Bits n) (_ : x ∈ (univ : Finset (Bits n))) :
      #(choices p s q x) ≤ (2^d-1)^e :=
    hb.bound s _ (fun _ hy _ hz => label_output h hq
      ((mem_choices.mp hy).trans (mem_choices.mp hz).symm)) e he
  apply le_trans _ (entropy_lower univ_nonempty (f:=label p s q) hh)
  rw [bits_card,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_pow,Real.log_pow,he,info]
  push_cast
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  exact le_of_eq (by field_simp)

end Model
end AffineEmbeddings
