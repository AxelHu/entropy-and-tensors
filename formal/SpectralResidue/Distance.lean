import SpectralResidue.FiveAmp

/-! Distance and the disjoint-support test for the ten-party example. -/
namespace SpectralResidue.Five
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {k : ℕ}

lemma two_roots {a b c r s : ZMod 5} (hrs : r ≠ s)
    (hr : a + r*b + r^2*c = 0) (hs : a + s*b + s^2*c = 0) :
    b + (r+s)*c = 0 := by
  refine (mul_eq_zero.mp (show (r-s) * (b + (r+s)*c) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hrs)
  calc
    _ = (a + r*b + r^2*c) - (a + s*b + s^2*c) := by ring
    _ = 0 := by rw [hr, hs, sub_self]

lemma three_roots {a b c r s t : ZMod 5} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : a + r*b + r^2*c = 0) (hs : a + s*b + s^2*c = 0)
    (ht : a + t*b + t^2*c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hu := two_roots hrs hr hs
  have hv := two_roots hrt hr ht
  have hc : c = 0 := by
    refine (mul_eq_zero.mp (show (s-t)*c = 0 from ?_)).resolve_left (sub_ne_zero.mpr hst)
    calc
      _ = (b + (r+s)*c) - (b + (r+t)*c) := by ring
      _ = 0 := by rw [hu,hv,sub_self]
  simp [hc] at hu
  exact ⟨by simpa [hu,hc] using hr, hu, hc⟩

lemma identify {x : V k × V k × V k} {r s t : ZMod 5}
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : code k x r = 0) (hs : code k x s = 0) (ht : code k x t = 0) : x = 0 := by
  have h (i : Fin k) := three_roots (a := x.1 i) (b := x.2.1 i) (c := x.2.2 i)
    hrs hrt hst (congrFun hr i) (congrFun hs i) (congrFun ht i)
  exact Prod.ext (funext fun i ↦ (h i).1)
    (Prod.ext (funext fun i ↦ (h i).2.1) (funext fun i ↦ (h i).2.2))

theorem code_injective (k : ℕ) : Function.Injective (code k) := by
  intro x y h
  have h' (r : ZMod 5) : code k (x-y) r = 0 := by rw [map_sub,h,sub_self]; rfl
  exact sub_eq_zero.mp <| identify (by decide) (by decide) (by decide) (h' 0) (h' 1) (h' 2)

noncomputable def zeros (x : V k × V k × V k) := univ.filter fun r ↦ code k x r = 0

lemma few_zeros {x : V k × V k × V k} (hx : x ≠ 0) : (zeros x).card ≤ 2 := by
  by_contra! h
  obtain ⟨r,hr,s,hs,t,ht,hrs,hrt,hst⟩ := Finset.two_lt_card.mp h
  exact hx <| identify hrs hrt hst (mem_filter.mp hr).2 (mem_filter.mp hs).2 (mem_filter.mp ht).2

theorem disjoint {x y : V k × V k × V k}
    (h : ∀ r, code k x r = 0 ∨ code k y r = 0) : x = 0 ∨ y = 0 := by
  by_contra! hn
  have hu : zeros x ∪ zeros y = univ := by ext; simp [zeros, h]
  have h' := (card_union_le (zeros x) (zeros y)).trans (Nat.add_le_add (few_zeros hn.1)
    (few_zeros hn.2))
  rw [hu, card_univ, ZMod.card] at h'
  exact (by decide : ¬ (5 ≤ 2 + 2)) h'

end SpectralResidue.Five
