import LerayColours.Terms
import LerayColours.Square

/-! Projections to face families and compatibility with the differential. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

def mask (P : Family V) (f : Co V k) : Co V k := fun s => if s ∈ P then f s else 0

section
omit [DecidableEq V]
variable {s : Finset V}

lemma mask_yes (hs : s ∈ P) : mask P f s = f s := if_pos hs
lemma mask_no (hs : s ∉ P) : mask P f s = 0 := if_neg hs

lemma cut_in (P : Family V) (f : Co V k) : Carry P (mask P f) :=
  fun _ h => by_contra (fun he => h (mask_no he))

lemma Carry.cut (h : Carry P f) (Q : Family V) : Carry P (mask Q f) :=
  fun s hs => h s (by rwa [mask_yes (cut_in Q f s hs)] at hs)

lemma Degree.cut (h : Degree n f) (Q : Family V) : Degree n (mask Q f) :=
  fun s hs => h s (by rwa [mask_yes (cut_in Q f s hs)] at hs)

lemma Carry.sub (hf : Carry P f) (hg : Carry P g) : Carry P (f - g) := by
  intro s hs
  by_contra hn
  exact hs (by simp [hf.out hn,hg.out hn])

lemma Carry.add (hf : Carry P f) (hg : Carry P g) : Carry P (f + g) := by
  intro s hs
  by_contra hn
  exact hs (by simp [hf.out hn,hg.out hn])

lemma Degree.sub (hf : Degree n f) (hg : Degree n g) : Degree n (f - g) := by
  intro s hs
  by_contra hn
  exact hs (by simp [hf.miss hn,hg.miss hn])

end

lemma Degree.step (a : Arrow V k) (hf : Degree n f) : Degree (n+1) (a.δ f) := by
  intro s hs
  by_contra hn
  refine hs (a.vac fun x hx => hf.miss ?_)
  rw [card_erase_of_mem hx]
  have := card_pos.mpr ⟨x,hx⟩
  omega

lemma Carry.comm (hf : Carry P f) (hP : Middle P) {s} (hs : s ∈ P) :
    a.δ (mask P (a.δ f)) s = 0 := by
  rw [← a.square f s]
  apply a.agree
  intro x hx
  by_cases he : s.erase x ∈ P
  · exact mask_yes he
  rw [mask_no he]
  exact (a.vac fun _ _ => hf.out (fun h =>
    he (hP (erase_subset _ _) (erase_subset _ _) h hs))).symm

lemma Initial.comm (h : Initial P Q) (hf : Carry Q f) {s} (hs : s ∈ P) :
    a.δ (mask P f) s = a.δ f s := by
  apply a.agree
  intro x _
  by_cases he : s.erase x ∈ P
  · exact mask_yes he
  rw [mask_no he,hf.out (fun e => he (h.2 (erase_subset _ _) e hs))]

end LerayColours
