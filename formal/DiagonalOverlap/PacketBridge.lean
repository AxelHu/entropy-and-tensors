import DiagonalOverlap.Slots
import DiagonalOverlap.Observation

/-! The selection conclusion on absolute time with a masked, disjoint packet. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {I A ι : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {m n : ι → ℕ} [∀ i, NeZero (n i)]
  (t : I → ℕ) (a : ι → ℕ)

def observed (v : Trial m n I A → Item m n → ℝ) :=
  screened v (fun x => tests m n x.1)

omit [Nonempty ι] [∀ i, NeZero (n i)] in
theorem observed_certificate (gap : ordered m n a)
    (v : Trial m n I A → Item m n → ℝ) (x : Trial m n I A) (hx : x ∈ observed v) :
    let u := tests m n x.1
    let k := retain u (v x)
    k ⊆ u ∧ separated t a k ∧ 1 ≤ ∑ j ∈ k, v x j ∧ ∑ j ∈ k, v x j ≤ 2 := by
  obtain ⟨sub,ok⟩ := certify v (fun x => tests m n x.1) hx
  refine ⟨sub, ?_, ok⟩
  intro i hi j hj hn
  exact separated_tests t a gap x.1 i (sub hi) j (sub hj) hn

/-- From the two independent-replacement bounds, an actual shared history
has positive probability of giving a disjoint packet of total weight
between one and two. The decision uses no untested observations. -/
theorem observed_probability (μ : I → Law A)
    (Z : ∀ i, Candidate (m i) (n i) → (I → A) → ℝ)
    (v : Trial m n I A → Item m n → ℝ)
    {d c C r : ℝ} (hd : 0 ≤ d) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r)
    (hz : ∀ i j w, 0 ≤ Z i j w) (hu : ∀ i j w, Z i j w ≤ d)
    (past : ∀ i j w z, (∀ k, t k < a i + age j + n i → w k = z k) → Z i j w = Z i j z)
    (lower : ∀ i w, c * n i / 2 ≤ pathTotal μ (slot t (a i)) (Z i) w)
    (upper : ∀ i w, pathTotal μ (slot t (a i)) (Z i) w ≤ C * n i)
    (enough : 1 ≤ r * (Fintype.card ι * (c/4) / 2))
    (cap : ∀ x j, j ∈ tests m n x.1 → v x j ≤ 1)
    (compare : ∀ x i j, takeAge j (x.1 i) ≠ 0 → r * Z i j x.2 ≤ v x ⟨i,j⟩) :
    (c/4)^2/(4*(d*C/2 + 2*C^2)) ≤ (trials m n μ).mass (observed v) := by
  let u (x : Trial m n I A) := tests m n x.1
  let R (x : Trial m n I A) := report (u x) (v x)
  have hcap (x : Trial m n I A) (j) (hj : j ∈ u x) : R x j ≤ 1 :=
    (report_on (v x) hj).trans_le (cap x j hj)
  have hcomp (x : Trial m n I A) (i j) (h : takeAge j (x.1 i) ≠ 0) :
      r * Z i j x.2 ≤ R x ⟨i,j⟩ := by
    have he : (⟨i,j⟩ : Item m n) ∈ u x := mem_filter.mpr ⟨mem_univ _, h⟩
    exact (compare x i j h).trans_eq (report_on (v x) he).symm
  exact absolute_packet t a μ Z R hd hc hC hr hz hu past lower upper enough hcap hcomp

end DiagonalOverlap
