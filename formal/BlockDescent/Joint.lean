import BlockDescent.Merge

/-! Finite conjunctions of demands, including tests of different types. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H : Type*} [AddCommGroup H] {p q : ℕ}
    {ι : Type*} [Finite ι]

theorem joint (P : ι → Law H p q) (u : ∀ i, Uniform (P i))
    (a : ∀ i, Attain (P i)) :
    Attain (H:=H) (p:=p) (q:=q) (fun n w => ∀ i, P i n w) := by
  classical
  letI := Fintype.ofFinite ι
  let Q (s : Finset ι) : Law H p q := fun n w => ∀ i ∈ s, P i n w
  have U (s : Finset ι) : Uniform (Q s) := by
    constructor
    · intro n r w v hw hv i hi
      exact (u i).add w v (hw i hi) (hv i hi)
    intro n w v h
    choose b hb using (fun i : s => (u i.val).grow w v
      (h.imp (fun h => h i i.property) (fun h => h i i.property)))
    refine ⟨univ.sup b,fun B hB L len i hi => hb ⟨i,hi⟩ B ?_ L len⟩
    exact (le_sup (f:=b) (mem_univ _)).trans hB
  have aux (s : Finset ι) : Attain (Q s) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,fun _ _ => ⟨0,fun i hi => False.elim (notMem_empty i hi)⟩⟩
    | @insert i s _ ih =>
      obtain ⟨r,hr⟩ := combine (u i) (U s) (a i) ih
      refine ⟨r,fun n hn => ?_⟩
      obtain ⟨w,hw,hv⟩ := hr n hn
      refine ⟨w,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact hw
      · exact hv j hj
  obtain ⟨r,hr⟩ := aux univ
  refine ⟨r,fun n hn => ?_⟩
  obtain ⟨w,hw⟩ := hr n hn
  exact ⟨w,fun i => hw i (mem_univ i)⟩

end
end BlockDescent
