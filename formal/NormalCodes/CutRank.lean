import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Characteristic-free ranks of cut matrices of group codes

A cut matrix is the indicator of the joint image of two projections.
Its support is a union of disjoint complete bipartite blocks, including
for noncommutative finite groups. Counting the blocks computes the rank
over any coefficient field, with no cancellation or division in that field.
-/

namespace NormalCodes.CutRank

universe u v w z
variable {A : Type u} {B : Type v} {Q : Type w} (K : Type z) [Field K]

noncomputable def block [DecidableEq Q] (a : A → Q) (b : B → Q) : Matrix A B K :=
  fun x y => if a x = b y then 1 else 0

theorem block_rank [Fintype B] [Fintype Q]
    [DecidableEq Q] (a : A → Q) (b : B → Q)
    (ha : Function.Surjective a) (hb : Function.Surjective b) :
    (block K a b).rank = Fintype.card Q := by
  classical
  let L : Matrix A Q K := fun x q => if a x = q then 1 else 0
  let R : Matrix Q B K := fun q y => if q = b y then 1 else 0
  have hmul : block K a b = L * R := by
    ext x y
    simp [block, L, R, Matrix.mul_apply, apply_ite]
  apply le_antisymm
  · rw [hmul]
    exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  · obtain ⟨s, hs⟩ := ha.hasRightInverse
    obtain ⟨t, ht⟩ := hb.hasRightInverse
    have hsub : (block K a b).submatrix s t = (1 : Matrix Q Q K) := by
      ext i j
      simp [block, Matrix.submatrix_apply, Matrix.one_apply, hs i, ht j]
    have hle := Matrix.eRank_submatrix_le (block K a b) s t
    have hfin : (block K a b).eRank ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : (ENat.card B : ℕ∞) ≠ ⊤)
        ((block K a b).eRank_le_card_width)
    rw [hsub] at hle
    simpa using ENat.toNat_le_toNat hle hfin

variable {G : Type*} [Group G] [Group A] [Group B]

noncomputable def incidence (x : G →* A) (y : G →* B) : Matrix A B K :=
  fun a b => open Classical in if ∃ g, x g = a ∧ y g = b then 1 else 0

/-- The multiplicative form of the flattening formula. Here the alphabets
have been trimmed to the images of the two projections. -/
theorem incidence_rank_mul_card [Finite G] [Fintype A] [Fintype B]
    (x : G →* A) (y : G →* B) (hx : Function.Surjective x)
    (hy : Function.Surjective y)
    (hjoint : Function.Injective (fun g => (x g, y g))) :
    (incidence K x y).rank * Nat.card G = Fintype.card A * Fintype.card B := by
  classical
  let N : Subgroup B := x.ker.map y
  letI : N.Normal := (show x.ker.Normal from inferInstance).map y hy
  letI := Fintype.ofFinite (B ⧸ N)
  let b : B →* B ⧸ N := QuotientGroup.mk' N
  obtain ⟨s, hs⟩ := hx.hasRightInverse
  let a : A → B ⧸ N := fun u => b (y (s u))
  have hblock (u : A) (v : B) : (∃ g, x g = u ∧ y g = v) ↔ a u = b v := by
    change _ ↔ (↑(y (s u)) : B ⧸ N) = ↑v
    rw [QuotientGroup.eq]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨(s u)⁻¹ * g, by simp [MonoidHom.mem_ker, hs u, hg], by simp⟩
    · rintro ⟨k, hk, hkv⟩
      have hk' : x k = 1 := hk
      refine ⟨s u * k, by simp [hs u, hk'], ?_⟩
      rw [map_mul, hkv, ← mul_assoc, mul_inv_cancel, one_mul]
  have hb : Function.Surjective b := QuotientGroup.mk'_surjective N
  have ha : Function.Surjective a := by
    intro q
    obtain ⟨v, rfl⟩ := hb q
    obtain ⟨g, rfl⟩ := hy v
    exact ⟨x g, (hblock (x g) (y g)).mp ⟨g, rfl, rfl⟩⟩
  have hmatrix : incidence K x y = block K a b := by
    ext u v
    simp only [incidence, block, hblock]
  have hker : Function.Injective (y.restrict x.ker) := by
    intro g h hgh
    apply Subtype.ext
    exact hjoint (Prod.ext (g.property.trans h.property.symm) hgh)
  let into : x.ker →* N := (y.restrict x.ker).codRestrict N
    (fun g => ⟨g, g.property, rfl⟩)
  let e : x.ker ≃* N := MulEquiv.ofBijective into
    ⟨fun _ _ h => hker (congrArg Subtype.val h),
      fun ⟨v, hv⟩ => by
        obtain ⟨g, hg, rfl⟩ := hv
        exact ⟨⟨g, hg⟩, rfl⟩⟩
  have hN : Nat.card N = Nat.card x.ker := Nat.card_congr e.toEquiv.symm
  have hG : Nat.card G = Fintype.card A * Nat.card x.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup x.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective x hx).toEquiv,
      Nat.card_eq_fintype_card]
  have hB : Fintype.card B = Fintype.card (B ⧸ N) * Nat.card N := by
    rw [← Nat.card_eq_fintype_card (α := B),
      Subgroup.card_eq_card_quotient_mul_card_subgroup N,
      Nat.card_eq_fintype_card (α := B ⧸ N)]
  rw [hmatrix, block_rank K a b ha hb, hG, hB, hN]
  ac_rfl

/-- The group-code flattening formula on the two projected alphabets;
no assumption of commutativity or on the characteristic of the field. -/
theorem incidence_rank [Finite G] [Fintype A] [Fintype B]
    (x : G →* A) (y : G →* B) (hx : Function.Surjective x)
    (hy : Function.Surjective y)
    (hjoint : Function.Injective (fun g => (x g, y g))) :
    (incidence K x y).rank = (Fintype.card A * Fintype.card B) / Nat.card G :=
  Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt Nat.card_pos)
    (incidence_rank_mul_card K x y hx hy hjoint)

/-- Zero-padding rows and columns outside the actual alphabets does not
change the rank of an incidence matrix. -/
theorem incidence_rank_range [Fintype A] [Fintype B]
    (x : G →* A) (y : G →* B)
    [Fintype x.range] [Fintype y.range] :
    (incidence K x y).rank =
      (incidence K x.rangeRestrict y.rangeRestrict).rank := by
  classical
  let M := incidence K x y
  let T := incidence K x.rangeRestrict y.rangeRestrict
  have hsub : M.submatrix Subtype.val Subtype.val = T := by
    ext u v
    have h : (∃ g, x g = u.val ∧ y g = v.val) ↔
        (∃ g, x.rangeRestrict g = u ∧ y.rangeRestrict g = v) := by
      simp only [Subtype.ext_iff, MonoidHom.coe_rangeRestrict]
    simp [M, T, incidence, Matrix.submatrix_apply, h]
  apply le_antisymm
  · let L : Matrix A x.range K := fun a u => if a = u.val then 1 else 0
    let R : Matrix y.range B K := fun v b => if v.val = b then 1 else 0
    have hmul : M = L * T * R := by
      ext a b
      by_cases ha : a ∈ x.range
      · by_cases hb : b ∈ y.range
        · let a' : x.range := ⟨a, ha⟩
          let b' : y.range := ⟨b, hb⟩
          have hL (i : x.range) : L a i = if a' = i then 1 else 0 := by
            simp [L, Subtype.ext_iff, a']
          have hR (j : y.range) : R j b = if j = b' then 1 else 0 := by
            simp [R, Subtype.ext_iff, b']
          rw [← hsub]
          simp [Matrix.mul_apply, hL, hR, apply_ite, a', b']
        · have hR (j : y.range) : R j b = 0 := by
            have hj : j.val ≠ b := fun e => hb (e ▸ j.property)
            simp [R, hj]
          have hn : ¬ ∃ g, x g = a ∧ y g = b := by
            rintro ⟨g, _, rfl⟩
            exact hb ⟨g, rfl⟩
          simp [M, incidence, hn, Matrix.mul_apply, hR]
      · have hL (i : x.range) : L a i = 0 := by
          have hi : a ≠ i.val := fun e => ha (e.symm ▸ i.property)
          simp [L, hi]
        have hn : ¬ ∃ g, x g = a ∧ y g = b := by
          rintro ⟨g, rfl, _⟩
          exact ha ⟨g, rfl⟩
        simp [M, incidence, hn, Matrix.mul_apply, hL]
    change M.rank ≤ T.rank
    rw [hmul]
    exact (Matrix.rank_mul_le_left (L * T) R).trans (Matrix.rank_mul_le_right L T)
  · change T.rank ≤ M.rank
    have hle := Matrix.eRank_submatrix_le M (fun u : x.range => u.val) (fun v : y.range => v.val)
    have hfin : M.eRank ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : (ENat.card B : ℕ∞) ≠ ⊤) M.eRank_le_card_width
    rw [hsub] at hle
    simpa using ENat.toNat_le_toNat hle hfin

/-- Flattening rank in the ambient alphabets, rather than just its nonzero
rows and columns. The formula is invariant under field characteristic. -/
theorem incidence_rank_images [Finite G] [Fintype A] [Fintype B]
    (x : G →* A) (y : G →* B)
    (hjoint : Function.Injective (fun g => (x g, y g))) :
    (incidence K x y).rank = (Nat.card x.range * Nat.card y.range) / Nat.card G := by
  classical
  letI := Fintype.ofFinite x.range
  letI := Fintype.ofFinite y.range
  rw [incidence_rank_range K x y,
    incidence_rank K x.rangeRestrict y.rangeRestrict
      x.rangeRestrict_surjective y.rangeRestrict_surjective]
  · simp [Nat.card_eq_fintype_card]
  · intro g h hgh
    exact hjoint (Prod.ext (congrArg (fun t => t.1.val) hgh)
      (congrArg (fun t => t.2.val) hgh))

section CoordinateCut

variable {ι : Type*} (A' : ι → Type*) [∀ i, Group (A' i)]

/-- Project a subgroup code onto the coordinates in a cut. -/
def project (C : Subgroup (∀ i, A' i)) (S : Set ι) :
    C →* (∀ i : S, A' i) where
  toFun c i := c.val i.val
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The flattening-rank formula in the Gaussian cut theorems, directly on a
finite indexed product of arbitrary finite groups. Empty cuts are allowed. -/
theorem group_code [Finite ι] [∀ i, Finite (A' i)]
    (C : Subgroup (∀ i, A' i)) (S : Set ι)
    [Fintype (∀ i : S, A' i)] [Fintype (∀ i : (Sᶜ : Set ι), A' i)] :
    (incidence K (project A' C S) (project A' C (Sᶜ))).rank =
      (Nat.card (project A' C S).range * Nat.card (project A' C (Sᶜ)).range) /
        Nat.card C := by
  classical
  apply incidence_rank_images
  intro g h hpair
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ S
  · exact congrFun (congrArg Prod.fst hpair) ⟨i, hi⟩
  · exact congrFun (congrArg Prod.snd hpair) ⟨i, hi⟩

end CoordinateCut

end NormalCodes.CutRank
