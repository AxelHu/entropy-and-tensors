import BlockDescent.Assemble
import BlockDescent.ExactSample

/-! Universal finite-group labels attain the two-sided weighted tradeoff on integral blocks. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


theorem exact_labels (U : Submodule ℤ X) (V : Submodule ℤ Y)
    (C : Type*) [AddCommGroup C] [Finite (X ⧸ U)] [Finite (Y ⧸ V)]
    [Finite C] [IsAddCyclic C] (hp : 0 < p) (hq : 0 < q) :
    ∃ b : ℕ, ∀ m ≥ b,
      ∃ (K : Submodule ℤ (Fin (p*q*m) → X)) (L : Submodule ℤ (Fin (p*q*m) → Y)),
        Fits U V K (q*q*m) ∧ Fits V U L (p*p*m) ∧ Detect U V C K L := by
  obtain ⟨a,b,hb⟩ := representatives U V C
  choose S T opt using (fun i => best (test U V C b i) p q)
  obtain ⟨c,wx⟩ := exact_samples hp hq opt
  obtain ⟨d,wy⟩ := exact_samples hq hp (fun i => (opt i).swap)
  refine ⟨c+d,fun m hm => ?_⟩
  obtain ⟨w,hw⟩ := wx (q*m) ((show c ≤ m by omega).trans (Nat.le_mul_of_pos_left m hq)) (p*q*m) (q*q*m) (by ring) (by ring)
  obtain ⟨z,hz⟩ := wy (p*m) ((show d ≤ m by omega).trans (Nat.le_mul_of_pos_left m hp)) (p*q*m) (p*p*m) (by ring) (by ring)
  refine ⟨_,_,fits_label (fun j i => realize (w j i)),
    fits_label (fun j i => reverse (realize (z j i))),?_⟩
  intro a x y hx hy
  exact both hb (fun i => (opt i).zero) hw hz hx hy

end
end BlockDescent
