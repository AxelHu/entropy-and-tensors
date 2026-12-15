import BilinearBulk.View
import BilinearBulk.Silent

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [Fintype ι] [FiniteDimensional K V]
variable (U : ι → Submodule K (Dual K V)) (Y : Submodule K V)
variable (A : Submodule K (ι → Bi K V))

abbrev fee := ∑ i, cod (rest (channels U Y) i) * finrank K (drop U i)
abbrev radius := cod (joined U Y)

omit [Fintype ι] [FiniteDimensional K V] in
lemma add_budgets {v c w a z e u f b l : ℕ}
    (h : 2*v + a ≤ z) (g : w + v = b) (p : w ≤ c + f)
    (q : 2*c + l ≤ 2*(e*u)+l^2) :
    2*b + a + l ≤ z + 2*f + 2*(e*u)+l^2 := by omega

theorem Fits.dimension (hp : Fits U Y A) (hs : split (drop U)) (i : ι) :
    2*finrank K A + (∑ j, meet U Y j) + finrank K (view U Y i) ≤
      (∑ j, (meet U Y j)^2) + 2*fee U Y + 2*(radius U Y * finrank K (freeCost U Y i)) +
      (finrank K (view U Y i))^2 :=
  add_budgets (hp.mute_cost U Y A) (total_cost Y A) (hp.cost U Y A hs) (hp.core_cost U Y A i)

/-- Extension by a final site with annihilator Y: choose at i any probing
coordinate. The hidden and visible dimensions u and l sharpen the
bound when the ambient relation space is small. -/
theorem Fits.breakdown (hp : Fits U Y A) (hs : split (drop U)) (i : ι) :
    ∃ u l : ℕ, u ≤ meet U Y i + finrank K (drop U i) ∧ l ≤ radius U Y ∧
        l + u = finrank K (narrowed U Y) ∧ l + u ≤ finrank K (relations U) ∧
        2*finrank K A + (∑ j, meet U Y j) + l ≤
        (∑ j, (meet U Y j)^2) + 2*fee U Y + 2*(radius U Y*u) + l^2 := by
  refine ⟨_,_,hidden_size U Y i, shown_size U Y i, ?_, total_size U Y i,
    hp.dimension U Y A hs i⟩
  exact FactorialThreshold.image_cost (K:=K) (V:=ι → Dual K V)
    (W:=Dual K Y) (probe Y i) (narrowed U Y)


end BilinearBulk
end
