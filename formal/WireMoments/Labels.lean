import WireMoments.Patch

/-! The 3n+5 labels of the chain. -/
namespace WireMoments.Labels
abbrev Slot (n : ℕ) := Fin (3*n+5)
def a (n : ℕ) : Slot n := ⟨0,by omega⟩
def b (n : ℕ) : Slot n := ⟨1,by omega⟩
def c (n : ℕ) : Slot n := ⟨2,by omega⟩
def A (n i : ℕ) : Slot n := ⟨min (3*i+3) (3*n+4),by omega⟩
def B (n i : ℕ) : Slot n := ⟨min (3*i+4) (3*n+4),by omega⟩
def C (n i : ℕ) : Slot n := ⟨min (3*i+5) (3*n+4),by omega⟩

variable (n : ℕ)
theorem symbols (e : Slot n) : e=a n ∨ e=b n ∨ e=c n ∨
    (∃ i, i≤n ∧ e=A n i) ∨ (∃ i, i≤n ∧ e=B n i) ∨ (∃ i, i<n ∧ e=C n i) := by
  by_cases z : e.val < 3
  · simp only [a,b,c,Fin.ext_iff]
    omega
  right; right; right
  let i := (e.val-3)/3
  by_cases x : e.val%3=0
  · left
    refine ⟨i,by unfold i; omega,?_⟩
    simp only [A,Fin.ext_iff,i]
    omega
  right
  by_cases y : e.val%3=1
  · left
    refine ⟨i,by unfold i; omega,?_⟩
    simp only [B,Fin.ext_iff,i]
    omega
  right
  refine ⟨i,by unfold i; omega,?_⟩
  simp only [C,Fin.ext_iff,i]
  omega

def turn : Equiv.Perm (Slot n) := [a n,b n,c n].formPerm

theorem straight (i : Slot n) (ha : i≠a n) (hb : i≠b n) (hc : i≠c n) :
    turn n i = i := List.formPerm_apply_of_notMem (by simp [ha,hb,hc])

theorem straightA (i : ℕ) (_ : i≤n) : turn n (A n i)=A n i := by
  apply straight <;> simp only [ne_eq,Fin.ext_iff,a,b,c,A] <;> omega

theorem straightB (i : ℕ) (_ : i≤n) : turn n (B n i)=B n i := by
  apply straight <;> simp only [ne_eq,Fin.ext_iff,a,b,c,B] <;> omega

theorem straightC (i : ℕ) (_ : i<n) : turn n (C n i)=C n i := by
  apply straight <;> simp only [ne_eq,Fin.ext_iff,a,b,c,C] <;> omega

theorem abc : a n≠b n ∧ b n≠c n ∧ a n≠c n := by
  simp [a,b,c]

theorem distinct : [a n,b n,c n].Nodup := by
  simp [a,b,c]

end WireMoments.Labels
