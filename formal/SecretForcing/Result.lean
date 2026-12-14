import SecretForcing.Toll
import SecretForcing.Mixed

/-! # Strict gaps for contributions and maximum information ratio -/
namespace SecretForcing
open RankGap
universe u v
noncomputable section

def Rank.rename {α β : Type*} (r : Rank β) (f : α → β) : Rank α where
  h A := r.h (f '' A)
  empty := by simp [r.empty]
  mono := fun _ _ h => r.mono (Set.image_mono h)
  submod A B := by
    rw [Set.image_union]
    exact (add_le_add le_rfl (r.mono (Set.image_inter_subset _ _ _))).trans (r.submod _ _)

theorem contribution_gap {r : Rank Thirty.Label} {δ : ℝ} (a : Thirty.Fit r δ)
    (hm : Mixed.{u,v,0} r.h) : 1 ≤ 750 * δ := by
  apply Thirty.separation.{u,v} a
  have h := hm.closed_test Thirty.packet ∅
  rw [show Thirty.projected r = test Thirty.packet ∅ r.h by
    funext U; simp [test,r.empty,Thirty.projected,Thirty.collect]]
  exact h

namespace Amp
open Thirty Thirty.Label Thirty.Form Site
variable {r : Rank Site} {ε : ℝ}

def shrink (r : Rank Site) := (r.contract E).rename old

lemma shrink_c (r : Rank Site) (A : Set Label) :
    (shrink r).c Dlr A = r.c D (old '' A ∪ E) := by
  have e : (shrink r).c Dlr A = (r.contract E).c D (old '' A) := by
    simp only [shrink,Rank.rename,Rank.c,Set.image_union,Dlr,D,Set.image_singleton]
  rw [e,Rank.contract_c]

lemma shrink_access (a : Access53 r) : Access (shrink r) := by
  constructor
  · intro A ha
    rw [shrink_c]
    exact a.hide ((old_free _).mpr ha)
  · intro A ha
    rw [shrink_c]
    exact a.read (mt (old_free _).mp ha)

lemma shrink_single (r : Rank Site) (l : Label) :
    (shrink r).h {l} = r.c {old l} E := by
  change r.c (old '' {l}) E = _
  rw [Set.image_singleton]

lemma shrink_caps (a : Fit53 r ε) : Caps (shrink r) (5*ε) := by
  have b (l : Label) : r.c {old l} E ≤ 2 + 5*ε :=
    (r.bound _ _).trans ((a.cap _).trans (by linarith only [a.nn]))
  constructor
  · rintro (i|i) <;> rw [Y,shrink_single]
    · exact b _
    · exact a.paid (i,false)
  · rintro (i|i) <;> rw [T,shrink_single]
    · exact b _
    · exact a.paid (i,true)

lemma shrink_project (r : Rank Site) :
    projected (shrink r) = test (fun i => old '' packet i) E r.h := by
  funext U
  have he : old '' collect U = ⋃ i ∈ U, old '' packet i := by
    simp [collect,Set.image_iUnion]
  change r.c (old '' collect U) E = _
  rw [he]
  rfl

theorem ratio_gap (a : Fit53 r ε) (hm : Mixed.{u,v,0} r.h) : 1 ≤ 3750 * ε := by
  have h : Fit (shrink r) (5*ε) :=
    ⟨shrink_access a.toAccess53,shrink_caps a,by linarith only [a.nn]⟩
  have t := hm.closed_test (fun i => old '' packet i) E
  rw [← shrink_project] at t
  linarith only [Thirty.separation h t]

theorem large_share (a : Access53 r) (hm : Mixed.{u,v,0} r.h) :
    ∃ l : Site, l ≠ old dealer ∧ 2 + 1/3750 ≤ r.h {l} := by
  obtain ⟨l,_,h⟩ := Finset.exists_max_image Finset.univ (fun l => r.h {l})
    (by exact ⟨old dealer,Finset.mem_univ _⟩)
  have hs := ratio_gap (r := r) (ε := max 0 (r.h {l} - 2))
    ⟨a,le_max_left _ _,fun j => (h j (Finset.mem_univ _)).trans
      (by linarith only [le_max_right (0:ℝ) (r.h {l} - 2)])⟩ hm
  have hl : 2 + 1/3750 ≤ r.h {l} := by
    rcases max_choice (0:ℝ) (r.h {l} - 2) with h|h <;> rw [h] at hs <;> linarith
  refine ⟨l,fun he => ?_,hl⟩
  subst l
  change 2 + 1/3750 ≤ r.h D at hl
  linarith only [hl,a.unit]

/-- The same access structure has a two-bit abelian realization but no
mixed-linear realization, even in closure, below 2 + 1/3750. -/
theorem separation53 : Fintype.card Site = 54 ∧ Fit53 original53 0 ∧
    ∀ s : Rank Site, Access53 s → Mixed.{u,v,0} s.h →
      ∃ l : Site, l ≠ old dealer ∧ 2 + 1/3750 ≤ s.h {l} :=
  ⟨Amp.count,original_fits,fun _ a hm => large_share a hm⟩

end Amp
end
end SecretForcing
