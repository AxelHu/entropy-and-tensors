import ExteriorEntropy.FrameProbe
import ExteriorEntropy.BatchStep

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable [FiniteDimensional K V]

lemma shadow_zero (hf : separated l)
    {f : Alt K V (k+1)} (hz : ∀ H ∈ l,
      f ∈ (pull (common (l.erase H)).subtype (k+1)).ker)
    (ht : t ⊆ l) (hb : f ∈ bands t (k+1)) : f = 0 := by
  induction t using Finset.induction_on with
  | empty =>
    have he : bands (∅ : Finset (Submodule K V)) (k+1) = ⊥ :=
      bot_unique (iSup_le fun H => iSup_le fun h => (notMem_empty H h).elim)
    rwa [he,Submodule.mem_bot] at hb
  | @insert H t hH ih =>
    have hHl := ht (mem_insert_self ..)
    have ht' := (subset_insert H t).trans ht
    have htl : t ⊆ l.erase H := subset_erase.mpr ⟨ht',hH⟩
    rw [bands_insert] at hb
    obtain ⟨g,hg,z,hz',he⟩ := Submodule.mem_sup.mp hb
    let p := pull (common (l.erase H)).subtype (k+1)
    have hz0 : z ∈ p.ker := pull_zero _ k (bands_le _ k (bands_mono htl _ hz'))
    have hg0 : g ∈ p.ker := by
      have hfg : g + z ∈ p.ker := he.symm ▸ hz H hHl
      simpa using p.ker.sub_mem hfg hz0
    have hbot : g ∈ strip H (k+1) ⊓ p.ker := ⟨hg,hg0⟩
    rw [transverse_ker (hf H hHl) k,Submodule.mem_bot] at hbot
    rw [hbot,zero_add] at he
    exact ih ht' (he ▸ hz')

lemma invisible (hc : ∀ A ∈ s, cod (cut S A) < k+1) :
    bands s (k+1) ≤ (pull S.subtype (k+1)).ker := by
  refine iSup_le fun A => iSup_le fun h => image_null.mp ?_
  rw [project_one]
  apply Submodule.finrank_eq_zero.mp
  rw [rank_strip]
  exact Nat.choose_eq_zero_of_lt (hc _ h)

theorem low_width (hf : separated l) (hr : uniform s r) (hr' : uniform t r)
    (hp : k+2 ≤ r)
    (hc : ∀ A ∈ s, ∀ H ∈ l, cod (cut (common (l.erase H)) A) < k+2)
    (hb : bands s (k+2) ≤ bands l (k+2) ⊔ bands t (k+2)) :
    width s ≤ t.card * r := by
  have ha : bands s (k+2) ⊓ bands l (k+2) = ⊥ := by
    apply bot_unique
    intro f h
    exact shadow_zero hf (fun H hH => invisible (fun A hA => hc A hA H hH) h.1)
      (Subset.refl l) h.2
  have h1 := (bands s (k+2)).finrank_sup_add_finrank_inf_eq (bands l (k+2))
  rw [ha,finrank_bot,add_zero] at h1
  have h2 := Submodule.finrank_mono (sup_le hb le_sup_left)
  rw [←bands_join l t] at h2
  have h3 := limited l hr' (k+2)
  have h4 : volume s (k+2) ≤ t.card * r.choose (k+2) := by
    unfold volume at *
    omega
  exact Nat.le_of_mul_le_mul_right
    ((baseline hr (k+1)).trans ((Nat.mul_le_mul_left r h4).trans (by ring_nf;exact le_rfl)))
    (Nat.choose_pos hp)


end ExteriorEntropy
end
