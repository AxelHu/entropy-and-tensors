import BlockDescent.Both
import BlockDescent.Coin

/-! Simultaneous labels at every integer depth, with constant overhead. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


variable {U : Submodule ℤ X} {V : Submodule ℤ Y} {n : ℕ}

def Detect (U : Submodule ℤ X) (V : Submodule ℤ Y)
    (C : Type*) [AddCommGroup C]
    (K : Submodule ℤ (Fin n → X)) (L : Submodule ℤ (Fin n → Y)) :=
  ∀ (a : ℤ) x y, a • x ∈ K → a • y ∈ L →
    ∀ (f : family U V C) (i j : Fin n), a • f.val (x i) (y j) = 0

def Fits (U : Submodule ℤ X) (V : Submodule ℤ Y)
    (K : Submodule ℤ (Fin n → X)) (k : ℕ) :=
  K ≤ block U n ∧ Finite ((Fin n → X) ⧸ K) ∧
    Nat.card ((Fin n → X) ⧸ K) ≤ Nat.card (X ⧸ U) ^ n * Nat.card (Y ⧸ V) ^ k

variable [Finite (X ⧸ U)] [Finite (Y ⧸ V)]

lemma fits_label [Finite C] [IsAddCyclic C] {k : ℕ} (f : Fin k → Fin n → family U V C) :
    Fits U V (label f) k :=
  ⟨fun _ h => (block_iff _).mpr h.1,price f⟩

theorem labels (U : Submodule ℤ X) (V : Submodule ℤ Y)
    (C : Type*) [AddCommGroup C] [Finite (X ⧸ U)] [Finite (Y ⧸ V)]
    [Finite C] [IsAddCyclic C] (hp : 0 < p) (hq : 0 < q) :
    ∃ c d : ℕ, ∀ n k l : ℕ, n * q ≤ k * p → n * p ≤ l * q →
      ∃ (K : Submodule ℤ (Fin n → X)) (L : Submodule ℤ (Fin n → Y)),
        Fits U V K (k+c) ∧ Fits V U L (l+d) ∧ Detect U V C K L := by
  obtain ⟨m,b,hb⟩ := representatives U V C
  choose S T opt using (fun i => best (test U V C b i) p q)
  obtain ⟨c,hc⟩ := samples hp hq opt
  obtain ⟨d,hd⟩ := samples hq hp (fun i => (opt i).swap)
  refine ⟨c,d,fun n k l hk hl => ?_⟩
  obtain ⟨w,hw⟩ := hc n k hk
  obtain ⟨z,hz⟩ := hd n l hl
  refine ⟨_,_,fits_label (fun j i => realize (w j i)),
    fits_label (fun j i => reverse (realize (z j i))),?_⟩
  intro a x y hx hy
  exact both hb (fun i => (opt i).zero) hw hz hx hy

end
end BlockDescent
