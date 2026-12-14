import SecretForcing.Checks

/-! # Privacy at each stage of the cyclic test -/
namespace SecretForcing.Amp
open Thirty Site RankGap

private def u (i j : I) : F := if j = i then 1 else 0
private def v (i j : I) : F := if j = i+1 then 1 else 0
private def u' (i j : I) : F := if j = i ∨ j = i+1 then 1 else 0
private def v' (i j : I) : F := if j = i+2 then 1 else 0

lemma hide_edge (i : I) : Free53 (Sel i ∪ Sel (i+1) ∪ ((↑Edges : Set Site) \ {edge i})) := by
  refine ⟨0,(u' i, v' i,0),?_⟩
  rintro s ((hx|hx)|⟨he,hn⟩)
  · obtain rfl : s = sel i := hx
    simp [raw,τzero]
    revert i; decide +kernel
  · obtain rfl : s = sel (i+1) := hx
    simp [raw,τzero]
    revert i; decide +kernel
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    have hij : j ≠ i := fun e => hn (congrArg edge e)
    simp [raw,τzero]
    exact (by decide +kernel : ∀ i j : I, j ≠ i → u' i j + v' i (j+1) = 0) i j hij

lemma hide_leg (l m : Leg) : Free53 (Sel 0 ∪ X l ∪
    ((↑(Legs m) : Set Site) \ {leg l} ∪ ↑Edges)) := by
  obtain ⟨x,hx⟩ := role_private l
  let b : Leg → F := fun k => if k = l then 0 else 1
  refine ⟨x,(u 0, v 0,b),?_⟩
  rintro s ((h|h)|(⟨h,hn⟩|h))
  · obtain rfl : s = sel 0 := h
    simp [raw,τzero]; decide +kernel
  · obtain rfl : s = old (role l) := h
    exact (fits_role _ _ _).mpr ⟨hx _ rfl, by simp [b]⟩
  · have he : ∃ k, s = leg k := by
      simp only [Legs,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at h
      exact h.elim (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)
    obtain ⟨k,rfl⟩ := he
    have hk : k ≠ l := fun e => hn (congrArg leg e)
    simp [raw,τzero,b,hk]; decide +kernel
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    simp [raw,τzero]
    revert j; decide +kernel

lemma hide_last (i : I) (m : Leg) : Free53 (Sel i ∪
    ((↑Last : Set Site) \ {last i} ∪ ((↑(Legs m) : Set Site) ∪ ↑Edges))) := by
  refine ⟨0,(u i,v i, fun _ => u i 0),?_⟩
  rintro s (h|(⟨h,hn⟩|h|h))
  · obtain rfl : s = sel i := h
    simp [raw,τzero]
    revert i; decide +kernel
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    have hij : j ≠ i := fun e => hn (congrArg last e)
    simp [raw,u,hij]
  · simp only [Legs,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> simp [raw,τzero] <;> revert i <;> decide +kernel
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    simp [raw,τzero]
    revert i j; decide +kernel

end SecretForcing.Amp
