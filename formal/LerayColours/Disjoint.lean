import LerayColours.Join
import LerayColours.ProductBound

/-! Cardinality regularity is subadditive for a join on disjoint labels. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

variable [Fintype V] {X Y Z : Finset V}

theorem Bound.joinAt (hY : ∀ s ∈ P, Disjoint s Y) (hQ : ∀ t ∈ Q, t ⊆ Y)
    (hp : Middle P) (hq : Middle Q) (ha : Bound k P d) (hb : Bound k Q m) :
    Bound k (joinAt Y P Q) (d+m) := by
  apply Bound.of_one (Arrow.block Y)
  intro r hr f cf df zf
  let z : Pair V k := fun u v => if u ∈ P ∧ v ∈ Q then f (u ∪ v) else 0
  have sz : Supported P Q z := fun u v he => by_contra (fun hn => he (if_neg hn))
  have hz : pack Y z = f := by
    funext u
    unfold pack z
    split
    · rw [unpack]
    next hn => exact (cf.out hn).symm
  have h : Rect (Arrow.block Y) P Q r z := by
    refine ⟨sz,?_,?_⟩
    · intro u v he
      obtain ⟨hu,hv⟩ := sz u v he
      have hx : f (u ∪ v) ≠ 0 := by rwa [← hz,pack_eq (hY _ hu) (hQ _ hv)]
      rw [←card_union_of_disjoint (Disjoint.mono_right (hQ _ hv) (hY _ hu))]
      exact df _ hx
    intro u hu v hv
    rw [← join_step z (hY u hu) (hQ v hv),hz]
    apply zf
    have e := pack_eq (z:=fun x y => (x,y)) (hY u hu) (hQ v hv)
    change (u ∪ v) \ Y ∈ P ∧ (u ∪ v) ∩ Y ∈ Q
    rw [show (u ∪ v) \ Y = u from congrArg Prod.fst e,
        show (u ∪ v) ∩ Y = v from congrArg Prod.snd e]
    exact ⟨hu,hv⟩
  obtain ⟨w,cw,ew⟩ := h.fill hp hq ha hb hr
  refine ⟨pack Y w,fun s hs => cw _ _ hs,?_⟩
  intro u hu
  have e := join_step w (sdiff_disjoint : Disjoint (u \ Y) Y)
    (inter_subset_right (s₁:=u) (s₂:=Y))
  rw [unpack,← step_yes (P:=P) (Q:=Q) _ _ hu.1 hu.2,ew] at e
  exact e.trans (congrFun hz u)

#print axioms Bound.joinAt

end LerayColours
