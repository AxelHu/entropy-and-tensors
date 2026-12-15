import AffineEmbeddings.Multiplicity

/-! Only polynomially many labels at a fixed coarse resolution. -/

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

lemma log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma cheap (b d C : ℕ) (hc : 0 < C) {v : ℝ} (ht : 0 < v) :
    ∃ Q : ℕ, ∀ n : ℕ, Q ≤ n →
      Real.log (↑((d*n+1)^b*C) : ℝ) ≤ n*v/2 := by
  obtain ⟨B,hB⟩ := exists_nat_gt (4*((b:ℝ)+1)*(d+1)/v)
  have hp : (0:ℝ) < B := lt_trans (by positivity) hB
  replace hB := (div_lt_iff₀ ht).mp hB
  obtain ⟨Q,hQ⟩ := exists_nat_gt (4*((b:ℝ)*Real.log B+Real.log C)/v)
  refine ⟨Q+1,?_⟩
  intro n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hQ' := (div_le_iff₀ ht).mp (hQ.le.trans
    (Nat.cast_le.mpr (show Q ≤ n by omega)))
  have hlin : 4*(b:ℝ)*(((d:ℝ)*n+1)/B) ≤ n*v := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    have hb := mul_le_mul_of_nonneg_right hB.le (Nat.cast_nonneg (α:=ℝ) n)
    nlinarith [show (4:ℝ)*b ≤ 4*b*n from le_mul_of_one_le_right (by positivity) hn']
  have hm := Real.log_le_sub_one_of_pos (show 0 < ((d:ℝ)*n+1)/B by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at hm
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  linarith only [hQ',hlin,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) b),
    Nat.cast_nonneg (α:=ℝ) b]

lemma entropy_codes {Ω V W : Type*} {S : Finset Ω} (hs : S.Nonempty)
    (f : Ω → V) (g : Ω → W) (D : Finset W)
    (hg : ∀ x ∈ S, g x ∈ D) (hr : ∀ x ∈ S, ∀ y ∈ S, g x = g y → f x = f y) :
    entropy S f ≤ Real.log #D := by
  refine (entropy_upper hs f).trans
    (Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr (hs.image f))) (Nat.cast_le.mpr ?_))
  exact (images_le_of_refine hr).trans
    (card_le_card (image_subset_iff.mpr hg))

lemma coarse [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Fintype A]
    (p : m.Palette δ) (r : ℕ) {v : ℝ} (ht : 0 < v) :
    ∃ Q : ℕ, ∀ n : ℕ, Q ≤ n → ∀ s : m.State, ∀ q ≤ r,
      load p s n q ≤ n*v / 2 := by
  obtain ⟨c,C,hc,hh⟩ := m.state_grid (mul_pos m.gp (m.apow r))
  obtain ⟨Q,hQ⟩ := cheap (Fintype.card A) m.delay (#p.colors*#C+1) (Nat.succ_pos _) ht
  refine ⟨Q,?_⟩
  intro n hn s q hq
  let R := (univ : Finset (Bits n)).image s.speed
  let g := fun (u : Bits n) => (s.speed u,p.paint (s.out u),c (s.fin u).emb)
  let D := R ×ˢ (p.colors ×ˢ C)
  have hm (u : Bits n) (_ : u ∈ (univ : Finset (Bits n))) : g u ∈ D :=
    mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),
      mem_product.mpr ⟨p.mem _,hc _ (s.fin u).ok⟩⟩
  have hr (u : Bits n) (_ : u ∈ (univ : Finset (Bits n))) (v : Bits n)
      (_ : v ∈ (univ : Finset (Bits n))) (h : g u = g v) : label p s q u = label p s q v := by
    simp only [g,Prod.mk.injEq] at h
    exact label_same h.1 h.2.1 ((hh _ (s.fin u).ok _ (s.fin v).ok h.2.2).mono
      (mul_le_mul_of_nonneg_left (m.pow_antitone hq) m.gp.le))
  have hR : #R ≤ (m.delay*n+1)^Fintype.card A :=
    State.rate_count univ (fun _ => s) List.ofFn (fun _ _ => by simp)
  have hD : D.Nonempty := ⟨_,hm (fun _ => true) (mem_univ _)⟩
  refine (entropy_codes univ_nonempty _ g D hm hr).trans (le_trans ?_ (hQ n hn))
  apply Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr hD))
  apply Nat.cast_le.mpr
  rw [show #D = #R*(#p.colors*#C) by simp [D]]
  exact Nat.mul_le_mul hR (Nat.le_succ _)

end Model
end AffineEmbeddings
