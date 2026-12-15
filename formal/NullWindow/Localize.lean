import NullWindow.Slice

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {s t : Finset (Submodule K V)} {A H T : Submodule K V}

def testbase (s : Finset (Submodule K V)) (T : Submodule K V) (k : ℕ) :=
  strip T k ⊔ bands s k

lemma probe_band (s : Finset (Submodule K V)) (x : V) (hx : x ∈ T) (k : ℕ) :
    (testbase s T (k+1)).map (probe k x) ≤ bands s k := by
  rw [testbase,Submodule.map_sup,probe_zero hx k,bot_sup_eq]
  exact probe_cost s k x

variable [FiniteDimensional K V]

/-- Exact loss on an axis is the sum of the individual intersections.
With e independent axes and all pieces far from A this gives a gain
linear in e with a positive constant. -/
theorem far (A T : Submodule K V) (hs : separated s)
    (he : cod (A ⊔ T) + d ≤ cod A) (k : ℕ) :
    d * ((cod A-d).choose (k+2) - ∑ H ∈ s, (cod (A ⊔ H)).choose (k+2)) ≤
      residue (testbase s T (k+3)) (strip A (k+3)) := by
  apply slicing A T _ _ (fun x hx => probe_band s x hx (k+2)) he
  intro B hAB _ hc
  unfold residue
  rw [rank_strip,block_intersection B hs k]
  apply tsub_le_tsub (Nat.choose_le_choose _ (by omega))
  exact sum_le_sum fun H _ => Nat.choose_le_choose _
    (cod_antitone (sup_le_sup_right hAB H))

omit [FiniteDimensional K V] in
lemma near_free (s : Finset (Submodule K V)) (hT : T ≤ H) (k : ℕ) :
    ∀ x ∈ T, (testbase (insert H s) T (k+2)).map (probe (k+1) x) ≤ bands s (k+1) := by
  intro x hx
  rw [testbase,bands_insert,Submodule.map_sup,Submodule.map_sup,probe_zero hx,
    probe_zero (hT hx),bot_sup_eq,bot_sup_eq]
  exact probe_cost s (k+1) x

theorem near (A T H : Submodule K V) (hH : H ⊔ common s = ⊤)
    (hT : T ≤ H) (k : ℕ) :
    (cod A-cod (A ⊔ T)) * (cod (A ⊔ H)).choose (k+1) ≤
      residue (testbase (insert H s) T (k+2)) (strip A (k+2)) := by
  have hcod := cod_antitone (le_sup_left : A ≤ A ⊔ T)
  apply slicing A T _ _ (near_free s hT k) (by omega)
  intro B _ hB _
  have h1 : B ≤ A ⊔ H := hB.trans (sup_le_sup_left hT A)
  have h2 := res_le (bands s (k+1)) (below h1 k)
  have hd := (separate_zero hH k).mono_left (below (le_sup_right : H ≤ A ⊔ H) k)
  unfold residue at h2
  rw [hd.eq_bot,finrank_bot,Nat.sub_zero,rank_strip] at h2
  exact h2


end NullWindow
end
