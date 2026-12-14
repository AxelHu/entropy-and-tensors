import PrimitiveInverse.Low

/-! From finite algebraic spans over sequence spaces to ordinary
partition-rank bounds. This direction needs no uniformization of cuts. -/
namespace PrimitiveInverse
open Set Filter Topology BiasSpectrum BiasSpectrum.Free
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {p : ℕ}
  {n : ℕ → κ → ℕ} {u : Ultrafilter ℕ} {s t : Finset κ}

variable {m : κ → ℕ} {f g : Data p m → ZMod p} {a b : ℕ} {S : Slot κ}

def RankAt (S : Slot κ) (f : Data p m → ZMod p) (a : ℕ) :=
  ∃ (c : Fin a → Cut S) (l r : Fin a → Data p m → ZMod p),
    (∀ j, Atom (c j).left (l j)) ∧ (∀ j, Atom (c j).right (r j)) ∧
    ∀ x, f x = ∑ j, l j x*r j x

lemma RankAt.add (hf : RankAt S f a) (hg : RankAt S g b) : RankAt S (f+g) (a+b) := by
  obtain ⟨c,l,r,hl,hr,he⟩ := hf
  obtain ⟨c',l',r',hl',hr',he'⟩ := hg
  refine ⟨Fin.addCases c c',Fin.addCases l l',Fin.addCases r r',?_,?_,?_⟩
  · intro j
    cases j using Fin.addCases
    · simp only [Fin.addCases_left];apply hl
    · simp only [Fin.addCases_right];apply hl'
  · intro j
    cases j using Fin.addCases
    · simp only [Fin.addCases_left];apply hr
    · simp only [Fin.addCases_right];apply hr'
  · intro x
    rw [Pi.add_apply,he,he',Fin.sum_univ_add]
    simp only [Fin.addCases_left,Fin.addCases_right]

lemma RankAt.smul (hf : RankAt S f a) (b : ZMod p) : RankAt S (b • f) a := by
  obtain ⟨c,l,r,hl,hr,he⟩ := hf
  refine ⟨c,b • l,r,?_,hr,?_⟩
  · intro j
    constructor
    · intro i hi x y z;simp only [Pi.smul_apply,(hl j).1 i hi x y z,smul_add]
    · intro i hi x y;simp only [Pi.smul_apply,(hl j).2 i hi]
  · intro x;simp only [Pi.smul_apply,he,Finset.smul_sum,smul_mul_assoc]

lemma RankAt.zero (S : Slot κ) (m : κ → ℕ) (p : ℕ) :
    RankAt S (0 : Data p m → ZMod p) 0 :=
  ⟨Fin.elim0,0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩

lemma RankAt.pad (hs : 2 ≤ S.val.card) (hf : RankAt S f a) (hle : a ≤ b) :
    RankAt S f b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨i,hi⟩ := S.property
  obtain ⟨j,hj,hji⟩ := Finset.exists_mem_ne hs i
  let c : Cut S := ⟨⟨{i},Finset.singleton_nonempty i⟩,
    ⟨S.val.erase i,⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩⟩⟩,
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _),
    (Finset.singleton_union _ _).trans (Finset.insert_erase hi)⟩
  have h : RankAt S (0 : Data p m → ZMod p) k :=
    ⟨fun _ => c,0,0,fun _ => ⟨by simp [LinearAt],by simp⟩,
      fun _ => ⟨by simp [LinearAt],by simp⟩,by simp⟩
  simpa only [add_zero] using hf.add h

lemma bounded {T : Word p n} (h : T ∈ low u p n S.val) :
    ∃ k, ∀ᶠ r in u, RankAt S (T r) k := by
  unfold low at h
  induction h using Submodule.span_induction with
  | zero => exact ⟨0,Eventually.of_forall fun r => RankAt.zero S (n r) p⟩
  | add T T' _ _ h h' =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h'
    exact ⟨a+b,(ha.and hb).mono fun _ hr => hr.1.add hr.2⟩
  | smul c T _ h =>
    obtain ⟨a,ha⟩ := h
    exact ⟨a,ha.mono fun _ hr => hr.smul c⟩
  | mem T h =>
    rcases h with ⟨_,hz⟩|⟨a,b,g,h,ha,hb,hd,he,hg,hh,rfl⟩
    · refine ⟨0,?_⟩
      filter_upwards [hz] with r hr;rw [hr];exact RankAt.zero S (n r) p
    exact ⟨1,Eventually.of_forall fun r =>
      ⟨fun _ => ⟨⟨a,ha⟩,⟨b,hb⟩,hd,he⟩,fun _ => g r,fun _ => h r,
        fun _ => forms_at hg r,fun _ => forms_at hh r,by intro x;rw [Fin.sum_univ_one];rfl⟩⟩

end
end PrimitiveInverse
