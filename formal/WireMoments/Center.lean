import WireMoments.Labels
import WireMoments.Supply

/-! The middle rotation: a core triple, n mirrors and a tail. -/
namespace WireMoments.Labels
variable (n : ℕ)
def inner : Fin (n+1) → List (Slot n) :=
  Fin.cases [a n,b n,c n] (fun i => [A n i.val,C n i.val])

def tailList := A n n :: (List.range (n+1)).map (B n)

theorem inner_nodup (i) : (inner n i).Nodup := by
  induction i using Fin.cases
  · exact distinct n
  · simp [inner,A,C,Fin.ext_iff]
    omega

theorem inner_nonempty (i) : inner n i≠[] := by
  induction i using Fin.cases <;> simp [inner]

theorem tail_nodup : (tailList n).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro e
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp e
    rw [List.mem_range] at hi
    simp only [B,A,Fin.ext_iff] at eq
    omega
  · apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj eq
    rw [List.mem_range] at hi hj
    simp only [B,Fin.ext_iff] at eq
    omega

theorem inner_unique (i j) (x) (h : x∈inner n i) (g : x∈inner n j) : i=j := by
  induction i using Fin.cases <;> induction j using Fin.cases
  · rfl
  all_goals
    simp only [inner,Fin.cases_zero,Fin.cases_succ,List.mem_cons,List.not_mem_nil,or_false,
      Fin.ext_iff,a,b,c,A,C] at h g
    simp only [Fin.ext_iff,Fin.val_succ,Fin.val_zero]
    omega

theorem inner_sep (i x) (h : x∈inner n i) : x∉tailList n := by
  intro g
  rcases List.mem_cons.mp g with z|z
  · induction i using Fin.cases <;>
      simp only [inner,Fin.cases_zero,Fin.cases_succ,List.mem_cons,List.not_mem_nil,or_false,
        Fin.ext_iff,a,b,c,A,C] at h z <;> omega
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp z
  rw [List.mem_range] at hj
  induction i using Fin.cases <;>
    simp only [inner,Fin.cases_zero,Fin.cases_succ,List.mem_cons,List.not_mem_nil,or_false,
      Fin.ext_iff,a,b,c,A,C,B] at h eq <;> omega

theorem center :
    ∃ R : Equiv.Perm (Slot n), Triple R (a n) (b n) (c n) ∧
      (∀ i, i<n → Pair R (A n i) (C n i)) ∧
      R (A n n)=B n 0 ∧ ∀ i, i<n → R (B n i)=B n (i+1) := by
  obtain ⟨R,_,_,h,e⟩ := supply _ _ (inner_nodup n) (inner_nonempty n)
    (tail_nodup n) (List.cons_ne_nil _ _) (inner_unique n) (inner_sep n)
  refine ⟨R,triple_of (distinct n) (e 0),
    fun i hi => pair_of (e (Fin.succ ⟨i,hi⟩)),?_,?_⟩
  · simpa [tailList] using h 0 (by simp [tailList])
  · intro i hi
    simpa [tailList] using h (i+1) (by simp [tailList]; omega)

end WireMoments.Labels
