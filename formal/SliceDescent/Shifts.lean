import SliceDescent.Split

/-! Use cyclic intervals to kill each trace summand at optimal cost. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d n N : ℕ}
    {J : Type*} [Fintype J]
open CyclicCovers

def side (d N : ℕ) := d * level d (N-1) - (N-1)

lemma side_bounds (hd : 2 ≤ d) (hN : 0 < N) :
    0 < side d N ∧ level d (N-1) ≤ N ∧ level d (N-1) ≤ side d N ∧
      side d N + (N-1) = d * level d (N-1) := by
  obtain ⟨_,_,_⟩ := level_bounds hd (N-1)
  unfold side; omega

lemma witness_shifts [NeZero N] (hd : 2 ≤ d)
    (hn : n = side d N) (hn' : 0 < n) :
    ∃ r : (Fin d → ℕ) → Fin d → ZMod N,
      ∀ (a : Fin d → ℕ) (ha : ∑ i, a i = n-1) (t : ZMod N),
       ∃ i, ((⟨a i,small_of_sum hn' ha i⟩ : Fin n),r a i+t) ∈ segments N (height (level d (N-1))) i := by
  let L := level d (N-1)
  obtain ⟨_,_,_,hs⟩ := side_bounds hd (NeZero.pos N)
  have hw (a : Fin d → ℕ) (ha : ∑ i, a i = n-1) : N ≤ ∑ i, (L-a i) := by
    have h : ∑ _ : Fin d, L ≤ ∑ i, (L-a i + a i) :=
      sum_le_sum fun _ _ => by omega
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,ha,L] at h
    have hN := NeZero.pos N
    unfold L; omega
  choose r hr using fun a : Fin d → ℕ => intervals N (fun i => L-a i) univ
  refine ⟨r,?_⟩
  intro a ha t
  obtain ⟨i,_,hi⟩ := hr a t.val (ZMod.val_lt t) ((ZMod.val_lt t).trans_le (hw a ha))
  rw [ZMod.natCast_zmod_val] at hi
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem split_witness [NeZero N] (hd : 2 ≤ d) (hn : n = side d N)
    (b : Basis J K (Fin n → L)) (σ : ZMod N → (L ≃ₐ[K] L))
    (hσ : ∀ a t x, σ (a+t) x = σ t (σ a x))
    (ℓ : L →ₗ[K] K) (hℓ : ∀ x, algebraMap K L (ℓ x) = ∑ t, σ t x) :
    ∃ f : (Fin d → ℕ) → Fin d → (L ≃ₐ[K] L),
      2 * sr L (extend L (coeffs b ℓ f)) ≤
        d * level d (N-1) * (level d (N-1)+1) := by
  obtain ⟨hp,hu,hn',_⟩ := side_bounds hd (NeZero.pos N)
  rw [← hn] at hp hn'
  obtain ⟨r,hr⟩ := witness_shifts hd hn hp
  refine ⟨fun a i => σ (r a i),?_⟩
  rw [funext (trace_extension b σ hσ ℓ hℓ r)]
  have h := Nat.mul_le_mul_left 2 (split_cost b σ hp hr)
  rw [cost_segments (w:=height (d:=d) (n:=n) (level d (N-1))) (fun i v => (Nat.sub_le _ _).trans hu),height_sum d hn'] at h
  exact h

end
end SliceDescent
