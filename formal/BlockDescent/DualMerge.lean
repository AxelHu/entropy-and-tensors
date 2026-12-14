import BlockDescent.Contract

/-! Cofinite success also holds for transposed arrays. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
  {p q n r m : ℕ}

lemma uniform_flip (p q : ℕ) [Finite A] (F : Probe H A C) :
    Uniform (H:=H) (p:=p) (q:=q) (fun _ w => Solves F (flip w)) := by
  constructor
  · intro n r w v hw hv
    rw [flip_pile]
    exact hw.pile hv
  intro n w v h
  obtain ⟨b,hb⟩ := (uniform_solves q p F).grow (flip w) (flip v) h
  refine ⟨b,fun B hB L hL => ?_⟩
  rw [flip_merge]
  exact hb B hB L hL

lemma admit_flip {F : Probe H A C} (a : Admits F q p) :
    Attain (H:=H) (p:=p) (q:=q) (fun _ w => Solves F (flip w)) := by
  obtain ⟨b,hb⟩ := a
  refine ⟨b,fun n hn => ?_⟩
  obtain ⟨w,hw⟩ := hb n hn
  exact ⟨flip w,hw⟩

end
end BlockDescent
