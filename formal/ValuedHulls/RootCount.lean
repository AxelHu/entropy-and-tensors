import ValuedHulls.Alternates

/-! Multiply the fixed-root count by at least r pairwise distinct singleton roots. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {B E D K Γ : Type*} [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]
  [Field K] [LinearOrderedCommGroupWithZero Γ] {ν : Valuation K Γ}
  {v : E → D → K} {π : Equiv.Perm (Pos B (Option D))} {n : ℕ} {a : Γ}

lemma Peak.family (b : Pos B (Option D) ≃ E)
    (p : Peak ν (deform (lift v ∘ b)) n a)
    (hw : (winners ν (deform (lift v ∘ b)) π n a).Nonempty)
    (hd : 0 < Fintype.card D) :
    ∃ F : Finset (Finset (Finset E)),
      (Fintype.card B).factorial ^ Fintype.card D ≤ #F ∧
      ∀ P ∈ F, Tverberg ν v (Fintype.card B+1) P ∧
        ∀ e, {e} ∈ P ↔ e = b (π none) := by
  let u := π.trans b
  let H := winners ν (deform (lift v ∘ b)) π n a
  have hm (σ) (hσ : σ ∈ H) : Balanced (Fintype.card D+1) σ := by
    rw [← Fintype.card_option]
    apply balanced_large _ σ hσ
    simpa [height] using p.pos
  have hc := p.many hw
  rw [Fintype.card_option] at hc
  refine ⟨H.image (parts u),unlabel u H hm hc,?_⟩
  intro P hp
  obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hp
  have hs := hm σ hσ
  have hh := p.centered_at hσ
  constructor
  · apply (parts_good (ν:=ν) (v:=v) u hs ?_).1
    intro c
    obtain ⟨t,ht,he⟩ := hh c
    exact hull_of_center u c t ht he
  intro e
  change {e} ∈ parts u σ ↔ e = u none
  constructor
  · intro h
    rcases mem_parts.mp h with h | ⟨c,hc⟩
    · simpa using h
    have ht := congrArg Finset.card hc
    rw [cell,card_map,hs c,card_singleton] at ht
    omega
  rintro rfl
  simp

theorem amplified [Fintype E] (ν : Valuation K Γ) (v : E → D → K) {k : ℕ}
    (hd : 0 < Fintype.card D)
    (h : Fintype.card E = k * (Fintype.card D + 1) + 1) :
    ∃ F : Finset (Finset (Finset E)), (k+1) * k.factorial ^ Fintype.card D ≤ #F ∧
      ∀ P ∈ F, Tverberg ν v (k+1) P := by
  let b : Pos (Fin k) (Option D) ≃ E :=
    Fintype.equivOfCardEq (by simp [Pos,Fintype.card_prod,h])
  obtain ⟨j,a,π,p,hw⟩ := peak_exists ν (lift v ∘ b)
  obtain ⟨f,hi,hf⟩ := p.roots hw none (fun _ => rfl)
  choose G hg ht using fun c => p.family b (hf c) hd
  refine ⟨univ.biUnion G,?_,?_⟩
  · have hd' : (↑(univ : Finset (Option (Fin k))) : Set _).PairwiseDisjoint G := by
      intro c _ c' _ he
      apply disjoint_left.mpr
      intro P hp hp'
      have hx := ((ht c P hp).2 _).mpr rfl
      exact he (hi (b.injective (((ht c' P hp').2 _).mp hx)))
    rw [card_biUnion hd']
    simpa using sum_le_sum (s:=univ) (fun i _ => hg i)
  intro P hp
  obtain ⟨c,_,hc⟩ := mem_biUnion.mp hp
  simpa using (ht c P hc).1

#print axioms amplified

end ValuedHulls
