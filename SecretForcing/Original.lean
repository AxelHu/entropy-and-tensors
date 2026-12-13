import SecretForcing.Thirty

/-! # The actual abelian scheme: costs, privacy and the eight-observer projection -/
namespace SecretForcing.Thirty
open RankGap RankGap.Point Label Form
noncomputable section

def original : Rank Label := Coset.rank N (by norm_num : (1:ℝ) < 2)

structure Access (r : Rank Label) : Prop where
  hide : ∀ {S}, Free S → r.c Dlr S = 1
  read : ∀ {S}, ¬Free S → r.c Dlr S = 0

def cost : Form → ℝ
  | lower _ => 1
  | upper _ => 2

structure Caps (r : Rank Label) (δ : ℝ) : Prop where
  plain : ∀ f, r.h (Y f) ≤ cost f + δ
  twist : ∀ f, r.h (T f) ≤ cost f + δ

private lemma index_range (l : Label) : (N l).index = Nat.card (output l).range := by
  rw [N,AddSubgroup.index_toSubgroup,AddSubgroup.index_eq_card]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange _).toEquiv

private lemma alphabet (l : Label) : (N l).index ≤ 4 := by
  rw [index_range]
  exact (Nat.card_le_card_of_injective (fun x : (output l).range => x.val)
    Subtype.val_injective).trans (by simp [R,Nat.card_eq_fintype_card,ZMod.card])

private lemma binary (l : Label) (h : ∀ x : Sample, 2 * value l x = 0) :
    (N l).index ≤ 2 := by
  let Small := {a : R // 2 * a = 0}
  have hs : Nat.card Small = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have he (x : (output l).range) : 2 * x.val = 0 := by
    obtain ⟨y,hy⟩ := x.property
    rw [← hy]
    change 2 * (value l y.1 + bias l * y.2) = 0
    have hb : 2 * bias l = 0 := by cases l <;> simp [bias,show (2:R) * 2 = 0 by decide]
    rw [mul_add,h,← mul_assoc,hb,zero_mul,add_zero]
  rw [index_range,← hs]
  exact Nat.card_le_card_of_injective (fun x : (output l).range => (⟨x.val,he x⟩ : Small))
    (fun _ _ hxy => Subtype.ext (congrArg (fun a : Small => a.val) hxy))

lemma dealer_index : (N dealer).index = 2 := by
  have h := binary dealer (fun x => by simp [value])
  have h1 : (N dealer).index ≠ 1 := by
    intro hi
    apply (hidden_iff ∅).mp (Neutral.free (by simp [Neutral]))
    rw [Subgroup.index_eq_one.mp hi]
    exact le_top
  have hp := Coset.ipos (N dealer)
  omega

theorem original_access : Access original := by
  have h (S) := Coset.conditional N S Nat.prime_two dealer inferInstance dealer_index
  simp only [Nat.cast_ofNat] at h
  constructor
  · intro S hs
    exact (h S).trans (if_neg ((hidden_iff S).mp hs))
  · intro S hs
    rw [hidden_iff,not_not] at hs
    exact (h S).trans (if_pos hs)

private lemma le_cost (l : Label) (n : ℕ) (hl : (N l).index ≤ 2^n) :
    original.h {l} ≤ n := by
  change Real.logb 2 (Coset.ker N {l}).index ≤ _
  rw [Coset.single]
  have h0 : (1 : ℝ) < 2 := by norm_num
  have h := Real.logb_le_logb_of_le h0
    (show 0 < ((N l).index : ℝ) by exact_mod_cast Coset.ipos _)
    (show ((N l).index : ℝ) ≤ 2^n by exact_mod_cast hl)
  simpa only [Real.logb_pow,Real.logb_self_eq_one h0,mul_one] using h

theorem original_caps : Caps original 0 := by
  constructor
  · rintro (i|i)
    · simpa [Y,cost] using le_cost (plain (upper i)) 2 (alphabet _)
    · simpa [Y,cost] using le_cost (plain (lower i)) 1 (binary (plain (lower i)) (low_zero i))
  · rintro (i|i)
    · simpa [T,cost] using le_cost (twist (upper i)) 2 (alphabet _)
    · simpa [T,cost] using le_cost (twist (lower i)) 1 (binary (twist (lower i)) (low_zero i))

def packet (i : Point) : Set Label :=
  if i = H then Y (upper H) ∪ Y (lower (parent C)) else Y (upper i)

def collect (U : Finset Point) : Set Label := ⋃ i ∈ U, packet i
def projected (r : Rank Label) : Profile := fun U => r.h (collect U)

lemma packet_kernel (i : Point) (z : Input) :
    (∀ l ∈ packet i, Multiplicative.ofAdd z ∈ N l) ↔ obs i z.1 = 0 := by
  have test (f : Form) : Multiplicative.ofAdd z ∈ N (plain f) ↔ eval f z.1 = 0 := by
    change eval f z.1 + 0 * z.2 = 0 ↔ _
    simp
  cases i <;> simp [packet,Y,test,eval,parent,scalar,obs,and_comm]

lemma collect_kernel (U : Finset Point) :
    Coset.ker N (collect U) =
      AddSubgroup.toSubgroup ((observe U).ker.comap (AddMonoidHom.fst Sample R)) := by
  ext z
  rw [Coset.mem]
  change (∀ l ∈ collect U, z ∈ N l) ↔ observe U (Multiplicative.toAdd z).1 = 0
  simp only [collect,Set.mem_iUnion,forall_exists_index]
  have t := packet_kernel (z := Multiplicative.toAdd z)
  simpa [observe,funext_iff] using
    (show (∀ l, (∃ i ∈ U, l ∈ packet i) → z ∈ N l) ↔
      ∀ i ∈ U, obs i (Multiplicative.toAdd z).1 = 0 from by
       constructor
       · intro h i hi
         exact (t i).mp fun l hl => h l ⟨i,hi,hl⟩
       · rintro h l ⟨i,hi,hl⟩
         exact (t i).mpr (h i hi) l hl)

theorem original_projection : projected original = h4 := by
  rw [← abelian_witness]
  funext U
  change Real.logb 2 (Coset.ker N (collect U)).index = _
  rw [collect_kernel, AddSubgroup.index_toSubgroup,AddSubgroup.index_comap_of_surjective _
    (show Function.Surjective (AddMonoidHom.fst Sample R) from fun x => ⟨(x,0),rfl⟩),
    abRank,joint_kernel]

end
end SecretForcing.Thirty
