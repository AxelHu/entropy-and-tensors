import ExteriorEntropy.FrameLow

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable [FiniteDimensional K V]

/-- Localize to polynomial width. This statement does not even assume
that K is finite. -/
theorem local_class (hs : uniform s r) (hp : k+2 ≤ r) :
    ∃ u ⊆ s, (width s + r) * u.card ≥ r*s.card ∧
      width u ≤ (1 + pressure s r (k+2)) * r := by
  obtain ⟨l,hl,t,ht,hw,hc,hb⟩ := frame_cover hs k
  have hf := full_width (s := l) (r := r) (fun _ h => hs _ (hl h)) hw
  let good := fun (H A : Submodule K V) => k+2 ≤ cod (cut (common (l.erase H)) A)
  let group := fun H => s.filter (good H)
  let bad := s.filter fun A => ∀ H ∈ l, ¬good H A
  have hgood (H) (hH : H ∈ l) : width (group H) ≤ (1 + pressure s r (k+2))*r := by
    have hx : H ⊓ common t ≤ common (group H) := by
      refine le_iInf fun A => le_iInf fun hA => ?_
      obtain ⟨ha,he⟩ := mem_filter.mp hA
      have hy : strip A (k+2) ≤ bands s (k+2) := le_iSup_of_le A (le_iSup_of_le ha le_rfl)
      exact detect hH he (hy.trans hb)
    have h1 := cod_lattice H (common t)
    rw [hs _ (hl hH)] at h1
    have h2 := (width_limit (s := t) (r := r) (fun _ h => hs _ (ht h))).trans
      (Nat.mul_le_mul_right r hc)
    have h3 := cod_antitone hx
    rw [add_mul,one_mul]
    unfold width at *
    omega
  have hbad : width bad ≤ (1 + pressure s r (k+2))*r := by
    have hlow : ∀ A ∈ bad, ∀ H ∈ l, cod (cut (common (l.erase H)) A) < k+2 :=
      fun _ hA _ hH => not_le.mp ((mem_filter.mp hA).2 _ hH)
    apply (low_width hf (fun _ h => hs _ (mem_filter.mp h).1) (fun _ h => hs _ (ht h))
      hp hlow ((bands_mono (filter_subset _ s) _).trans hb)).trans
    exact Nat.mul_le_mul_right _ (by omega)
  let g := insert bad (l.image group)
  have hg : g.Nonempty := ⟨bad,mem_insert_self ..⟩
  obtain ⟨u,hu,hmax⟩ := exists_max_image g Finset.card hg
  have hsub : s ⊆ g.biUnion id := by
    intro A hA
    by_cases hex : ∃ H ∈ l, good H A
    · obtain ⟨H,hH,ha⟩ := hex
      exact mem_biUnion.mpr ⟨group H,mem_insert_of_mem (mem_image_of_mem group hH),
        mem_filter.mpr ⟨hA,ha⟩⟩
    push Not at hex
    exact mem_biUnion.mpr ⟨bad,mem_insert_self ..,mem_filter.mpr ⟨hA,hex⟩⟩
  have hmax' : s.card ≤ (l.card+1)*u.card := calc
    _ ≤ (g.biUnion id).card := card_le_card hsub
    _ ≤ ∑ Y ∈ g, Y.card := card_biUnion_le
    _ ≤ ∑ _ ∈ g, u.card := sum_le_sum fun _ h => hmax _ h
    _ = g.card*u.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _
      ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _))
  have hsol : r*s.card ≤ (width s + r)*u.card := by
    apply (Nat.mul_le_mul_left r hmax').trans
    rw [←mul_assoc,mul_comm r,Nat.succ_mul,←hw]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (width_mono hl) _)
  rcases mem_insert.mp hu with rfl|hu
  · exact ⟨_,filter_subset _ _,hsol,hbad⟩
  obtain ⟨H,hH,rfl⟩ := mem_image.mp hu
  exact ⟨_,filter_subset _ _,hsol,hgood H hH⟩


end ExteriorEntropy
end
