import LerayColours.Order

/-! Passing between relative cochains of a join and a rectangle. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

variable [Fintype V] {X Y Z : Finset V}

def joinAt (Y : Finset V) (P Q : Family V) : Family V :=
  {r | r \ Y ∈ P ∧ r ∩ Y ∈ Q}

def pack (Y : Finset V) (z : Pair V k) : Co V k := fun r => z (r \ Y) (r ∩ Y)

omit [Fintype V] [Field k] in
lemma pack_eq (hs : Disjoint s Y) (ht : t ⊆ Y) :
    pack Y z (s ∪ t) = z s t := by
  have e : (s ∪ t) \ Y = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
      exact (mem_union.mp hu).resolve_right (fun h' => hn (ht h'))
    intro hx
    exact mem_sdiff.mpr ⟨mem_union_left _ hx,disjoint_left.mp hs hx⟩
  have h : (s ∪ t) ∩ Y = t := by
    ext x
    constructor
    · intro hx
      obtain ⟨hu,hn⟩ := mem_inter.mp hx
      exact (mem_union.mp hu).resolve_left (fun h' => disjoint_left.mp hs h' hn)
    intro hx
    exact mem_inter.mpr ⟨mem_union_right _ hx,ht hx⟩
  rw [pack,e,h]

omit [Fintype V] in
lemma unpack {r : Finset V} : (r \ Y) ∪ (r ∩ Y) = r := by
  ext; simp; tauto

lemma join_step (z : Pair V k) (hs : Disjoint s Y) (ht : t ⊆ Y) :
    (Arrow.block Y).δ (pack Y z) (s ∪ t) =
      (Arrow.block Y).δ (column z t) s + eps k s * (Arrow.block Y).δ (z s) t := by
  have hd : Disjoint s t := disjoint_left.mpr (fun _ hx hy => disjoint_left.mp hs hx (ht hy))
  rw [Arrow.δ,sum_union hd,Arrow.δ,Arrow.δ,mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro x hx
    have hn := disjoint_left.mp hd hx
    rw [erase_union_distrib,erase_eq_of_notMem hn,pack_eq
      (Disjoint.mono_left (erase_subset x s) hs) ht,union_comm s t,Arrow.last hx ht hs]
    rfl
  apply sum_congr rfl
  intro x hx
  have hn := disjoint_left.mp hd.symm hx
  rw [erase_union_distrib,erase_eq_of_notMem hn,pack_eq hs
    ((erase_subset _ _).trans ht),union_comm s t,Arrow.first hx ht hs,mul_assoc]

end LerayColours
