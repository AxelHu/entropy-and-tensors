import CharacterProfile.Probe
import MatchTPP.Coordinates

/-! A complete probing schedule gives bilinear coordinates with small palettes. -/
noncomputable section
namespace CharacterProfile.Pairing
open MatchTPP Finset
open scoped Classical
variable {G W : Type*} [Group G] [AddCommGroup W] [Fintype W]
variable (b : Pairing G W) (Y : W → Finset G)

abbrev Slot := (Σ c, ↥(Y c)) × W

def cost (i : Σ c, ↥(Y c)) := (Y i.1).card
def available (c : W) : Finset (Slot Y) :=
  univ.filter (fun i => c = 0 ∨ cost Y i.1 ≤ (Y c).card)

omit [Group G] in
lemma size (c : W) (nc : c ≠ 0) : (available Y c).card ≤
    Fintype.card W * Fintype.card W * (Y c).card := by
  simp only [available,nc,false_or,card_filter,Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [mul_assoc,← smul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum (fun j _ => ?_)
  change ∑ _ : ↥(Y j), ∑ _ : W, (if (Y j).card ≤ (Y c).card then (1:ℕ) else 0)
    ≤ (univ : Finset W).card * (Y c).card
  by_cases h : (Y j).card ≤ (Y c).card
  · simpa [h,mul_comm] using Nat.mul_le_mul_right (Fintype.card W) h
  · simp [h]

theorem coordinate (separate : ∀ c, c ≠ 0 → c ∉ b.reach (Y c)) :
    ∃ (r : G → Slot Y → ℕ) (v : G → Slot Y → W),
       (∀ x y, dotN _ _ (r x) (v y) = b.val x y) ∧
       ∀ y i, i ∈ available Y (v y i) := by
  let E := Σ c, ↥(Y c)
  let rank := fun i : E => toLex (cost Y i,Fintype.equivFin E i)
  letI : LinearOrder E := LinearOrder.lift' rank (by
    intro i j h
    exact (Fintype.equivFin E).injective (congrArg (fun a => (ofLex a).2) h))
  let f := fun i : E => i.2.val
  choose u h using fun x => show ∃ u : E → W, ∀ y,
      ∑ i : E, b.val (b.rep f i (u i)) y = b.val x y from by
    obtain ⟨z,u,q,eq⟩ := b.expand f univ (by simp) x
    refine ⟨u,fun y => ?_⟩
    have vz : b.val z y = 0 := by
      by_contra nz
      apply separate _ nz
      exact AddSubgroup.subset_closure ⟨z,y,fun t ht =>
        q ⟨_,⟨t,ht⟩⟩ (mem_univ _),rfl⟩
    rw [eq,vz,add_zero]
  let r := fun x (i : Slot Y) => if u x i.1 = i.2 then 1 else 0
  let v := fun y (i : Slot Y) => b.val (b.rep f i.1 i.2) y
  refine ⟨r,v,?_,?_⟩
  · intro x y
    rw [eval,Fintype.sum_prod_type]
    simpa only [r,v,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,if_true] using
      (show (∑ i : E, ∑ z : W, (if u x i = z then (1:ℕ) else 0) •
        b.val (b.rep f i z) y) = b.val x y from by simp [ite_smul,h])
  · rintro y ⟨i,z⟩
    let c := v y (i,z)
    refine mem_filter.mpr ⟨mem_univ _,or_iff_not_imp_left.mpr fun nc => ?_⟩
    by_contra! gt
    apply separate c nc
    refine AddSubgroup.subset_closure ⟨b.rep f i z,y,?_,rfl⟩
    intro t ht
    exact b.rep_before f i z (j:=⟨c,⟨t,ht⟩⟩) (Prod.Lex.left _ _ gt)

end CharacterProfile.Pairing
