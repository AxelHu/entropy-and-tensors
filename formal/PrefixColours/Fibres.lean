import PrefixColours.Square

/-! Each symbol separately uses at most one edge at each row and column vertex. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

noncomputable section

variable {α : Type*} [DecidableEq α]
def symbols (C : ℕ × ℕ → α) (N : ℕ) := (square N).image C

def separate (C : ℕ × ℕ → α) :=
  ∀ e e' : ℕ × ℕ, 0 < e.1 → 0 < e.2 → e.1 ≠ e.2 →
    0 < e'.1 → 0 < e'.2 → e'.1 ≠ e'.2 → C e = C e' →
      (e.1 = e'.1 → e = e') ∧ (e.2 = e'.2 → e = e')


def marked (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → α) (N : ℕ) := (square N ∩ S).image C

def properOn (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → α) :=
  ∀ e ∈ S, ∀ e' ∈ S, C e = C e' → (e.1 = e'.1 → e = e') ∧ (e.2 = e'.2 → e = e')

variable {S : Finset (ℕ × ℕ)}

def fibre (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → α) (N : ℕ) (c : α) := (square N ∩ S).filter (fun e => C e = c)

lemma marked_mono (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → α) : Monotone (marked S C) :=
  fun _ _ h => image_subset_image (inter_subset_inter (square_mono h) (Subset.refl _))

lemma symbols_mono (C : ℕ × ℕ → α) : Monotone (symbols C) :=
  fun _ _ h => image_subset_image (square_mono h)

lemma endpoint_price {S : Finset (ℕ × ℕ)} {t N : ℕ} (ht : 0 < t)
    (f : ℕ × ℕ → ℕ) (hi : Set.InjOn f S) (hm : ∀ e ∈ S, f e ∈ pts N) :
    ∑ e ∈ S, price t (f e) ≤ 2 * (1/(t:ℝ)) := by
  rw [← sum_image hi]
  refine le_trans ?_ (price_total ht N)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (price_pos ht).le)
  exact image_subset_iff.mpr hm

lemma fibre_weight {C : ℕ × ℕ → α} (hs : properOn S C) {N t : ℕ} {c : α}
    (ht : 0 < t) (h : ∀ e ∈ fibre S C N c, t ≤ max e.1 e.2) :
    ∑ e ∈ fibre S C N c, value e ≤ 4 * (1 / (t:ℝ)) := by
  have hm {e} (he : e ∈ fibre S C N c) := square_mem.mp (mem_inter.mp (mem_filter.mp he).1).1
  have hsep {e e'} (he : e ∈ fibre S C N c) (he' : e' ∈ fibre S C N c) :=
    hs e (mem_inter.mp (mem_filter.mp he).1).2 e' (mem_inter.mp (mem_filter.mp he').1).2
      ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm)
  have hrow := endpoint_price ht Prod.fst (S := fibre S C N c) (N := N)
    (fun _ he _ he' => (hsep he he').1) (fun _ he => (hm he).1)
  have hcol := endpoint_price ht Prod.snd (S := fibre S C N c) (N := N)
    (fun _ he _ he' => (hsep he he').2) (fun _ he => (hm he).2.1)
  have hh := sum_le_sum (s := fibre S C N c) fun e he => price_pair ht (hm he).2.2 (h e he)
  rw [sum_add_distrib] at hh
  linarith

lemma fibre_birth {C : ℕ × ℕ → α} {N : ℕ} {c : α} (hc : c ∈ marked S C N) :
    ∃ t ∈ pts N, (∀ e ∈ fibre S C N c, t ≤ max e.1 e.2) ∧ c ∈ marked S C t := by
  let support := (fibre S C N c).image (fun e => max e.1 e.2)
  obtain ⟨e,he,hc'⟩ := mem_image.mp hc
  have hn : support.Nonempty :=
    ⟨_,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hc'⟩,rfl⟩⟩
  let t := support.min' hn
  obtain ⟨v,hv,hvt⟩ := mem_image.mp (support.min'_mem hn)
  change max v.1 v.2 = t at hvt
  obtain ⟨hi,hj,hne⟩ := square_mem.mp (mem_inter.mp (mem_filter.mp hv).1).1
  simp only [pts,mem_Ico] at hi hj
  refine ⟨t,mem_Ico.mpr ⟨by omega, by omega⟩,fun x hx =>
    support.min'_le _ (mem_image.mpr ⟨x,hx,rfl⟩),mem_image.mpr ⟨v,?_,(mem_filter.mp hv).2⟩⟩
  refine mem_inter.mpr ⟨?_,(mem_inter.mp (mem_filter.mp hv).1).2⟩
  exact square_mem.mpr ⟨mem_Ico.mpr ⟨hi.1,by omega⟩,mem_Ico.mpr ⟨hj.1,by omega⟩,hne⟩

def charge (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → α) (N : ℕ) (c : α) :=
  1 / ((N:ℝ)+1) + ∑ n ∈ pts N, if c ∈ marked S C n then g n else 0

lemma fibre_charge {C : ℕ × ℕ → α} (hs : properOn S C) {N : ℕ} {c : α}
    (hc : c ∈ marked S C N) : ∑ e ∈ fibre S C N c, value e ≤ 4 * charge S C N c := by
  obtain ⟨t,ht,h,hm⟩ := fibre_birth hc
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht
  have hig : ∑ n ∈ Ico t (N+1), g n ≤ ∑ n ∈ pts N, if c ∈ marked S C n then g n else 0 := by
    rw [←sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => (g_pos
      (mem_Ico.mp (mem_filter.mp hi).1).1).le)
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁.trans hn₁,hn₂⟩,marked_mono S C hn₁ hm⟩
  rw [total_g h₁ h₂.le,Nat.cast_add,Nat.cast_one] at hig
  unfold charge
  linarith [fibre_weight hs h₁ h]
end

end PrefixColours
