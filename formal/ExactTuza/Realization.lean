import ExactTuza.Block

/-! Realize each candidate on the price envelope by a uniform critical hypergraph, also giving the corresponding two-sided system. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

open ToleranceClocks

variable {a b n : ℕ} {M v : ℝ}

def Achieved (a b : ℕ) (v M : ℝ) := ∃ (ι V : Type) (_ : DecidableEq V) (s : Sys ι V a b),
  Critical b s.I s.B ∧ (∀ i ∈ s.I, #(s.B i)=a) ∧ s.space = s.I.biUnion s.B ∧ s.objective v=M

theorem realize (b : ℕ) (v : ℝ) (hn : 1 ≤ n) (ha : n ≤ a) :
    Achieved a b v (price a b v n) := by
  let V := Fin (n+b)
  let X := (univ : Finset V)
  have hx : #X=n+b := by simp [X,V]
  let I := X.powersetCard b
  let E : Finset V → Finset V := fun D => X \ D
  have ha' : b < #X := by omega
  have he (i) (hi : i ∈ I) : #(E i) = n := by
    obtain ⟨hs,hi⟩ := mem_powersetCard.mp hi
    rw [show E i = X \ i from rfl,card_sdiff_of_subset hs,hx,hi]; omega
  have hc : Critical b I E := block_critical ha'
  have hp := pad_critical hc (fun i hi => card_pos.mp (by rw [he i hi]; exact hn)) a
  have hs (i) (hi : i ∈ I) : #(pad a E i)=a := pad_size (by rw [he i hi]; exact ha)
  obtain ⟨s,hm⟩ := critical_view hp
    (fun i hi => card_pos.mp (by rw [hs _ hi]; omega)) (fun i hi => (hs i hi).le)
  refine ⟨_,_,_,s,by rw [hm.1,hm.2.1]; exact hp,by rw [hm.1,hm.2.1]; exact hs,
    by rw [hm.1,hm.2.1]; exact hm.2.2,?_⟩
  have hu : I.biUnion E = X := block_support ha'
  have hi : #I = (n+b).choose b := by rw [← hx]; exact card_powersetCard _ _
  rw [hm.read,pad_count a he,hu,hx,hi,price,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ha]
  push_cast
  ring

theorem sharp (hb : 2 ≤ b) (ha : threshold b ≤ a) (hv : 3*(threshold b:ℝ) ≤ 4*(a+v)) :
    ∃ M, Ceiling a b v M ∧ Achieved a b v M ∧
      ∀ (ι V : Type) (_ : DecidableEq V) (s : Sys ι V a b), s.objective v ≤ M ∧
        (s.objective v=M ↔ ∃ n, s.Standard n ∧ price a b v n=M) := by
  have h := (ready hb ha).ap
  obtain ⟨M,hc,n,hn,he,rfl⟩ := has_ceiling b v (by omega : 1 ≤ a)
  exact ⟨_,hc,realize b v hn he,fun _ _ _ s => s.signed hb ha hv hc⟩

#print axioms sharp

end ExactTuza
