import WeakEmbeddings.Codes
import WeakEmbeddings.Paint
import AffineEmbeddings.Coarse

/-! Coarse entropy is sublinear, uniformly even for a singular moving state. -/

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


namespace Desk
variable {s : m.Desk n} {δ : ℝ}

lemma Valid.updated_ok (hs : s.Valid θ l) {u : Bits n} (hu : u ∈ s.U) :
    s.update u ∈ m.admissible := by
  obtain ⟨x,hx,hy⟩ := hs.hit u hu
  exact bounds_region (hs.next_bounds hu) (hs.next hu).pos ((hs.next hu).top m.bp) hx hy

lemma Valid.rate_count [Fintype A] (hs : s.Valid θ l) :
    #(s.U.image fun u => (s.emit u).r) ≤ (m.delay*n+1)^Fintype.card A := by
  apply le_trans _ (card_rates m.ψ (m.delay*n))
  apply card_le_card
  intro r hr
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
  obtain ⟨w,hw,he⟩ := hs.short hu
  rw [← he]
  exact mem_image_of_mem (fun v => (word m.ψ v).r) hw

lemma cheap_labels (m : World E F A) [FiniteDimensional ℝ F] [Fintype A]
    (r : ℕ) (hδ : 0 < δ) {v : ℝ} (ht : 0 < v) :
    ∃ Q : ℕ, ∀ n : ℕ, Q ≤ n → ∀ s : m.Desk n, s.Valid θ l → s.many → ∀ q ≤ r,
      s.load δ q ≤ n*v/2 := by
  obtain ⟨p⟩ := palette (F:=F) hδ
  obtain ⟨c,C,hc,hh⟩ := m.state_grid (m.apow r)
  obtain ⟨Q,hQ⟩ := Model.cheap (Fintype.card A) m.delay (#p.colors*#C+1) (Nat.succ_pos _) ht
  refine ⟨Q,?_⟩
  intro n hn s hs hm q hq
  let R := s.U.image fun u => (s.emit u).r
  let g := fun (u : Bits n) => ((s.emit u).r,p.paint (s.emit u),c (s.update u))
  let D := R ×ˢ (p.colors ×ˢ C)
  have hg (u : Bits n) (hu : u ∈ s.U) : g u ∈ D :=
    mem_product.mpr ⟨mem_image_of_mem _ hu,
      mem_product.mpr ⟨p.mem _,hc _ (hs.updated_ok hu)⟩⟩
  have hr : s.Refines δ q g := by
    intro u hu v hv h
    simp only [g,Prod.mk.injEq] at h
    rw [abs_of_pos hδ]
    exact ⟨h.1,p.matchU h.2.1, (hh _ (hs.updated_ok hu) _ (hs.updated_ok hv) h.2.2).mono
      (m.pow_antitone hq)⟩
  have hR : #R ≤ (m.delay*n+1)^Fintype.card A := hs.rate_count
  obtain ⟨u,hu⟩ := hm.ne
  have hD : D.Nonempty := ⟨_,hg u hu⟩
  refine (s.load_min g hr).trans ((Model.entropy_codes hm.ne g g D hg
    (fun _ _ _ _ h => h)).trans (le_trans ?_ (hQ n hn)))
  apply Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr hD))
  apply Nat.cast_le.mpr
  rw [show #D = #R*(#p.colors*#C) by simp [D]]
  exact Nat.mul_le_mul hR (Nat.le_succ _)

end Desk
end World
end WeakEmbeddings
