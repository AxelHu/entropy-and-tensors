import FactorialThreshold.Pick
import FactorialThreshold.Lifts

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

lemma width_mono (hst : s ⊆ t) : width s ≤ width t :=
  cod_antitone (le_iInf fun _ => le_iInf fun hH => common_le (hst hH))

lemma width_at_least (hr : uniform s r) (hs : s.Nonempty) : r ≤ width s := by
  obtain ⟨H,hH⟩ := hs
  exact (hr H hH).ge.trans (cod_antitone (common_le hH))

variable [Finite K]

lemma one_step (hr : uniform s r) (hp : 0 < r) (hh : 0 < h) (hc : 1 < s.card) :
    ∃ (S : Submodule K V) (u : Finset (Submodule K S)) (a : ℕ),
      uniform u r ∧ u.Nonempty ∧ u.card < s.card ∧
      s.card * width u ≤ Nat.card K ^ a * u.card * width s ∧
      a*(h*r.choose (h+1)) + (r+2*h)*pressure u r (h+1) ≤
        (r+2*h)*pressure s r (h+1) := by
  obtain ⟨S,H,t,hS,hH,hHS,ht,ha,hl,h3,hw⟩ := pick hr hp hc
  let T := insert H t
  let u := reduced S t
  let C := r.choose (h+1)
  let p := pressure s r (h+1)
  let p' := pressure u r (h+1)
  let d := meetRank S H t
  let q := Nat.card K
  have hq : 2 ≤ q := two_field _
  have hT : T ⊆ s := Finset.insert_subset hH ht
  have ht' : uniform t r := fun _ hi => hr _ (ht hi)
  have hu : u.card ≤ t.card := card_image_le
  have hu' : u.Nonempty := (Finset.card_pos.mp (show 0 < t.card by omega)).image _
  have hw' : width u + r = width T + d := (meet_width hHS (hr H hH) t).symm
  have hw'' := width_mono hT
  have hd : d < r := meet_lt hS hHS (hr H hH) t
  have hmon := pressure_mono hT hr h
  obtain ⟨h0,h1,h2⟩ := loss hS ht' ha (hr H hH) hHS hh
  have hpp : p' ≤ p := h0.trans hmon
  obtain ⟨a,hcount,hprice⟩ : ∃ a : ℕ, s.card * width u ≤ q^a * t.card * width s ∧
      a*(h*C) + (2*h)*p' ≤ (2*h)*p := by
    by_cases he : d = 0
    · refine ⟨0,?_,by simpa using Nat.mul_le_mul_left (2*h) hpp⟩
      rw [he,add_zero] at hw'
      rw [pow_zero,one_mul]
      nlinarith only [congrArg (· * s.card) hw',Nat.mul_le_mul_right s.card hw'',hw]
    refine ⟨2,?_,?_⟩
    · have hq' : 3 ≤ q^2 := by nlinarith
      exact Nat.mul_le_mul (h3.trans (Nat.mul_le_mul_right t.card hq')) (by omega)
    · have hmay : p'+C ≤ p := (h1 (Nat.pos_of_ne_zero he)).trans hmon
      nlinarith only [Nat.mul_le_mul_left (2*h) hmay]
  obtain ⟨b,hsize,hexp⟩ : ∃ b : ℕ, t.card ≤ q^b * u.card ∧ b*(h*C) + r*p' ≤ r*p := by
    by_cases he : Set.InjOn (cut S) ↑t
    · refine ⟨0,?_,by simpa using Nat.mul_le_mul_left r hpp⟩
      simp [u,reduced,card_image_of_injOn he]
    refine ⟨r,lifts hS ht' ha,?_⟩
    have hf : p'+h*C ≤ p := (h2 he).trans hmon
    nlinarith only [Nat.mul_le_mul_left r hf]
  refine ⟨S,u,a+b,uniform_cut ht' (fun A a => projects hS (ha A a)),hu',hu.trans_lt hl,?_,?_⟩
  · refine hcount.trans ?_
    rw [pow_add,mul_assoc _ _ u.card]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsize)
  · change (a+b)*(h*C)+(r+2*h)*p' ≤ (r+2*h)*p
    nlinarith only [hprice,hexp]


end FactorialThreshold
end
