import WeakEmbeddings.Packing
import WeakEmbeddings.Region

/-! Uniform log packing and a finite ceiling for all attainable rates. -/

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


def width (m : World E F A) := 6*(m.D/m.b)

lemma width_pos (m : World E F A) : 0 < m.width :=
  mul_pos (by norm_num) (div_pos m.dp m.bp)

lemma Db (m : World E F A) : m.D ≤ m.D/m.b :=
  (le_div_iff₀ m.bp).mpr (mul_le_of_le_one_right m.dp.le m.blt.le)

variable [FiniteDimensional ℝ F]

def allowance (m : World E F A) : ℝ :=
  Real.log ((packs (Ω:=F) m m.width_pos).choose : ℝ)

lemma allowance_nn (m : World E F A) : 0 ≤ m.allowance :=
  Real.log_nonneg (by exact_mod_cast (packs (Ω:=F) m m.width_pos).choose_spec.1)

lemma allowed (m : World E F A) {Ω : Type*} {S : Finset Ω} (hs : S.Nonempty)
    (f : Ω → F) {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ m.width*r)
    (he : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r*m.α^n ≤ dist (f x) (f y)) :
    Real.log #S ≤ ((n:ℝ)+1)*m.allowance := by
  have hi : Set.InjOn f S := by
    intro x hx y hy hh
    by_contra hn
    exact (mul_pos hr (m.apow n)).not_ge ((he x hx y hy hn).trans
      (le_of_eq (dist_eq_zero.mpr hh)))
  let C := (packs (Ω:=F) m m.width_pos).choose
  have hc : m.Packs (Ω:=F) m.width C := (packs (Ω:=F) m m.width_pos).choose_spec
  have hp : #(S.image f) ≤ C^(n+1) := by
    apply hc.2 (n:=n) hr _ id
    · intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact hd a ha b hb
    intro x hx y hy h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact he a ha b hb (fun e => h (congrArg _ e))
  rw [card_image_of_injOn hi] at hp
  apply (Real.log_le_log (real_card_pos hs) (Nat.cast_le.mpr hp)).trans
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  exact le_rfl

omit [FiniteDimensional ℝ F] in
lemma anchor_width {f g : Emb E F} {r : ℝ}
    (hf : m.Bounds r f) (hg : m.Bounds r g) (hr : Band θ r m.b)
    {x y : E} (hx : x ∈ m.X) (hy : y ∈ m.X)
    (ha : ev f x ∈ m.Y) (hb : ev g y ∈ m.Y) :
    dist (m.Anchor f) (m.Anchor g) ≤ m.width := by
  have h₁ := (hf.lip m.z x).trans (mul_le_mul (hr.top m.bp) (m.dx _ m.hz _ hx)
    dist_nonneg (by exact div_nonneg zero_le_one m.bp.le))
  have h₂ := (hg.lip y m.z).trans (mul_le_mul (hr.top m.bp) (m.dx _ hy _ m.hz)
    dist_nonneg (by exact div_nonneg zero_le_one m.bp.le))
  apply (dist_triangle _ (ev f x) _).trans
  apply (add_le_add le_rfl (dist_triangle _ (ev g y) _)).trans
  rw [one_div,inv_mul_eq_div] at h₁ h₂
  unfold Anchor width
  linarith only [h₁,h₂,m.dy _ ha _ hb,m.Db,m.dp]

lemma Packet.upper (p : m.Packet θ n W B) : Real.log B ≤ ((n:ℝ)+1)*m.allowance := by
  have hne : (univ : Finset (Fin B)).Nonempty := ⟨⟨0,p.many⟩,mem_univ _⟩
  rw [← Fintype.card_fin B,← card_univ]
  apply m.allowed hne (fun a => m.Anchor (p.map a)) zero_lt_one
  · intro a _ b _
    let u := List.replicate W false
    obtain ⟨x,hx,h⟩ := p.hits a u (List.length_replicate)
    obtain ⟨y,hy,h'⟩ := p.hits b u (List.length_replicate)
    rw [mul_one]
    exact anchor_width (p.bounds a) (p.bounds b) p.band
      (m.src.maps_word _ hx) (m.src.maps_word _ hy) h h'
  intro a _ b _ hab
  rw [one_mul]
  exact p.apart a b hab

lemma Growth.limit {c : ℝ} (h : m.Growth θ c) : c ≤ 2*m.allowance := by
  obtain ⟨n,hn,hr⟩ := h 0
  obtain ⟨B,⟨p⟩,hp⟩ := hr n
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hn : 0 < (n:ℝ))
  apply hp.trans (p.upper.trans _)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    m.allowance_nn

end World
end WeakEmbeddings
