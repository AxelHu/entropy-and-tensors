import ExactTuza.Peak
import ExactTuza.Realization

/-! The exact unweighted problem: ground set, extremizers and the Erdős–Gallai number. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

open ToleranceClocks

variable {ι V : Type} [DecidableEq V] {a b : ℕ}

lemma Sys.read_zero (s : Sys ι V a b) : s.objective 0 = (#s.space:ℝ) := by
  rw [objective,zero_mul,add_zero]

theorem Sys.tuza (s : Sys ι V a b) (hb : 2 ≤ b) (ha : threshold b ≤ a) :
    #s.space ≤ total a b (peak a b) ∧
      (#s.space = total a b (peak a b) ↔ s.Standard (peak a b)) := by
  have h := ready hb ha
  have he := s.weighted hb ha le_rfl h.max_zero
  rw [s.read_zero,Nat.cast_le,Nat.cast_inj] at he
  refine ⟨he.1,?_⟩
  rw [he.2]
  constructor
  · rintro ⟨n,hs,hp⟩
    rw [price_zero hs.1.2.1,Nat.cast_inj] at hp
    have hn : n=peak a b := by_contra fun en => (total_lt h hs.1.2.1 en).ne hp
    rwa [← hn]
  exact fun hs => ⟨_,hs,price_zero (peak_le _ _) _⟩

theorem eta_eq (hb : 2 ≤ b) (ha : threshold b ≤ a) :
    eta a (b+1) = total a b (peak a b) := by
  have h := ready hb ha
  have hp : 1 ≤ peak a b := by have := h.peak_big; omega
  have ht : 4 ≤ a := h.ap
  apply le_antisymm
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨ι,V,_,I,E,hc,he,hu⟩ := attained d b
    obtain ⟨s,hs⟩ := critical_view hc
      (fun i hi => card_pos.mp (by rw [he i hi]; omega)) (fun i hi => (he i hi).le)
    rw [hu,← hs.2.2]
    exact (s.tuza hb ha).1
  obtain ⟨ι,V,_,s,hc,he,hs,hu⟩ := realize b 0 hp (peak_le a b)
  rw [s.read_zero,hs,price_zero (peak_le _ _),Nat.cast_inj] at hu
  rw [← hu]
  exact support_le hc he

#print axioms Sys.tuza
#print axioms eta_eq

end ExactTuza
