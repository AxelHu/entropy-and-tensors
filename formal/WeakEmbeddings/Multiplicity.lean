import WeakEmbeddings.Branch

/-! Uniform exponential multiplicity gain, losing a fixed terminal suffix depending on scale. -/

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


variable {f : Emb E F} {R c : ℝ} {t : ℕ}

lemma Branch.count (hb : m.Branch d c) (hc : 0 < c)
    (hp : 0 < ρ) (hf : m.Bounds ρ f) (y : F) (e : ℕ) (hn : n = d*e+t)
    (hr : R ≤ c*ρ*m.α^(d*e)) (I : Finset (Bits n))
    (hi : ∀ u ∈ I, ∃ x ∈ m.X, dist (ev f ((word m.φ (List.ofFn u)).act x)) y ≤ R) :
    #I ≤ (2^d-1)^e*2^t := by
  induction e generalizing ρ f n with
  | zero =>
    apply (card_le_univ _).trans
    rw [← card_univ,bits_card,hn,mul_zero,zero_add,pow_zero,one_mul]
  | succ e ih =>
    let h := fun x : Bits n => block x 0 d
    let q := fun x : Bits n => block x d (d*e+t)
    let D := I.image h
    let J := fun b => I.filter (fun x => h x = b)
    have hs (x : Bits n) : List.ofFn x = List.ofFn (h x) ++ List.ofFn (q x) :=
      split_bits x (by rw [hn,Nat.mul_succ];omega)
    have he (x : Bits n) (hx : x ∈ I) :
        ∃ z ∈ m.X, dist (ev f ((word m.φ (List.ofFn (h x))).act
          ((word m.φ (List.ofFn (q x))).act z))) y ≤ R := by
      obtain ⟨z,hz,hd⟩ := hi x hx
      rw [hs x,word_act_cat] at hd
      exact ⟨z,hz,hd⟩
    have hd : #D ≤ 2^d-1 := by
      obtain ⟨u,hu⟩ := hb ρ hp f hf y
      have hsu : D ⊂ univ := by
        refine ⟨subset_univ _,fun hh => ?_⟩
        obtain ⟨x,hx,hx'⟩ := mem_image.mp (hh (mem_univ u))
        obtain ⟨z,hz,hle⟩ := he x hx
        rw [hx'] at hle
        exact (hu _ (m.src.maps_word _ hz)).not_ge
          (hle.trans (hr.trans (mul_le_of_le_one_right (mul_pos hc hp).le (m.ale _))))
      have hlt := card_lt_card hsu
      rw [bits_card] at hlt
      omega
    have hs' (b : Bits d) (_ : b ∈ D) : #(J b) ≤ (2^d-1)^e*2^t := by
      have ht : Set.InjOn q ↑(J b) := by
        intro x hx y hy heq
        apply List.ofFn_injective
        rw [hs x,hs y,heq,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
      rw [← card_image_of_injOn ht]
      have hfb := hf.through (List.ofFn b) (Sim.unit F)
      simp only [scaleAt,List.length_ofFn,Sim.unit_r,div_one] at hfb
      refine ih (mul_pos hp (m.apow d)) hfb rfl ?_ _ ?_
      · rw [Nat.mul_succ,pow_add] at hr
        exact hr.trans_eq (by ring)
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz,hd⟩ := he u (mem_filter.mp hu).1
      rw [(mem_filter.mp hu).2] at hd
      exact ⟨z,hz,by simpa only [ev_push,Sim.unit_back] using hd⟩
    rw [card_eq_sum_card_fiberwise (f:=h) (t:=D) (fun x hx => mem_image_of_mem _ hx),
      pow_succ',mul_assoc (2^d-1)]
    apply (sum_le_card_nsmul D (fun b => #(J b)) _ hs').trans
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hd

end World
end WeakEmbeddings
