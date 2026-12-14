import WireMoments.Labels
import WireMoments.Supply

/-! Opposite alternating chains. The parity condition keeps
successive triangle supports on different arms. -/
namespace WireMoments.Labels
variable (n : ℕ)

def loop (r : ℕ) (i : Fin n) :=
  if (n-i.val)%2 = r then [A n i.val,B n i.val,A n (i.val+1)]
  else [B n i.val,C n i.val]

def start := if n%2=0 then A n 0 else C n 0

theorem loop_ok (r : ℕ) (i) : loop n r i≠[] := by unfold loop; split <;> simp

theorem loop_nd (r : ℕ) (i) : (loop n r i).Nodup := by
  unfold loop
  split <;> simp [Fin.ext_iff,A,B,C] <;> omega

theorem loop_unique (r : ℕ) (i j) (x) (h : x∈loop n r i) (g : x∈loop n r j) :
    i=j := by
  apply Fin.ext
  unfold loop at h g
  split at h <;> split at g <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff,A,B,C] at h g <;>
    omega

theorem south_sep (i x) (h : x∈loop n 1 i) : x∉[c n,a n,start n,b n] := by
  unfold loop at h
  unfold start
  split at h <;> split <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff,A,B,C,a,b,c] at * <;>
    omega

theorem west_sep (i x) (h : x∈loop n 0 i) : x∉[a n,c n,A n n,b n] := by
  unfold loop at h
  split at h <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff,A,B,C,a,b,c] at * <;>
    omega

theorem south_wing :
    ∃ (S : Equiv.Perm (Slot n)) (base : Fin (n+1) → Slot n), Hits S base ∧
      (S (c n)=a n ∧ S (a n)=start n ∧ S (start n)=b n) ∧
      ∀ i, Agrees S (loop n 1 i) := by
  have h : [c n,a n,start n,b n].Nodup := by
    unfold start
    split <;> simp [a,b,c,A,C,Fin.ext_iff]
    omega
  obtain ⟨S,u,hit,path,ok⟩ := supply _ _ (loop_nd n 1) (loop_ok n 1) h
    (List.cons_ne_nil _ _) (loop_unique n 1) (south_sep n)
  exact ⟨S,u,hit,⟨path 0 (by simp),path 1 (by simp),path 2 (by simp)⟩,ok⟩

theorem west_wing :
    ∃ (W : Equiv.Perm (Slot n)) (base : Fin (n+1) → Slot n), Hits W base ∧
      (W (a n)=c n ∧ W (c n)=A n n ∧ W (A n n)=b n) ∧
      ∀ i, Agrees W (loop n 0 i) := by
  have h : [a n,c n,A n n,b n].Nodup := by simp [a,b,c,A,Fin.ext_iff]
  obtain ⟨W,u,hit,path,ok⟩ := supply _ _ (loop_nd n 0) (loop_ok n 0) h
    (List.cons_ne_nil _ _) (loop_unique n 0) (west_sep n)
  exact ⟨W,u,hit,⟨path 0 (by simp),path 1 (by simp),path 2 (by simp)⟩,ok⟩

end WireMoments.Labels
