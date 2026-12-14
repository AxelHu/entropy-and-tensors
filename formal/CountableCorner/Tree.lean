import CountableCorner.Patchwork

/-! An infinite set of maximal ideals meets a countable disjoint
family of clopen patches. -/
namespace CountableCorner
noncomputable section
variable {R : Type*} [CommRing R]
variable (P : Ideal R → Prop)

def patchSet (x : R) : Set (Ideal R) :=
  {m | m.IsMaximal ∧ P m ∧ x ∉ m}

abbrev Many := {x : R // x*x=x ∧ (patchSet P x).Infinite}

lemma opposite (d : RegularPowers R) {m n : Ideal R}
    (hm : m.IsMaximal) (hn : n.IsMaximal) (u : n ≠ m) :
    ∃ e : R, Off m e ∧ e ∈ n := by
  have k : ¬n ≤ m := fun h => u (hn.eq_of_le hm.ne_top h)
  obtain ⟨x,hx,l⟩ := Set.not_subset.mp (show ¬(n : Set R) ⊆ m from k)
  obtain ⟨e,he,s,hs⟩ := patch d hm.isPrime l
  exact ⟨e,he,by rw [hs];exact n.mul_mem_right _ hx⟩

lemma branch (d : RegularPowers R) (b : Many P) :
    ∃ u : Many P, ∃ e : R, b.val ∣ u.val ∧ b.val ∣ e ∧ e*e=e ∧ e*u.val=0 ∧
      (patchSet P e).Nonempty := by
  obtain ⟨m,hm,t,v⟩ := b.property.2.nonempty
  have k : ¬patchSet P b.val ⊆ {m} :=
    fun s => b.property.2 ((Set.finite_singleton m).subset s)
  obtain ⟨n,⟨hn,j,w⟩,ne⟩ := Set.not_subset.mp k
  obtain ⟨z,hz,nz⟩ := opposite d hm hn ne
  have a : b.val*z*(b.val*z) = b.val*z := by rw [mul_mul_mul_comm,b.property.1,hz.2]
  have c : b.val*(1-z)*(b.val*(1-z)) = b.val*(1-z) := by
    rw [mul_mul_mul_comm,b.property.1,show (1-z)*(1-z) = (1-z) by
      rw [mul_sub,mul_one,sub_mul,one_mul,hz.2,sub_self,sub_zero]]
  have ac : b.val*z*(b.val*(1-z)) = 0 := by
    rw [mul_mul_mul_comm,mul_sub z,mul_one,hz.2,sub_self,mul_zero]
  have s : patchSet P b.val ⊆ patchSet P (b.val*z) ∪ patchSet P (b.val*(1-z)) := by
    rintro l ⟨hl,u,v⟩
    by_cases o : z ∈ l
    · exact .inr ⟨hl,u,hl.isPrime.mul_notMem v (minus hl.isPrime o)⟩
    exact .inl ⟨hl,u,hl.isPrime.mul_notMem v o⟩
  rcases Set.infinite_union.mp (b.property.2.mono s) with l|l
  · exact ⟨⟨_,a,l⟩,_,dvd_mul_right _ _,dvd_mul_right _ _,c,by rw [mul_comm,ac],
      n,hn,j,hn.isPrime.mul_notMem w (minus hn.isPrime nz)⟩
  exact ⟨⟨_,c,l⟩,_,dvd_mul_right _ _,dvd_mul_right _ _,a,ac,
    m,hm,t,hm.isPrime.mul_notMem v hz.1⟩

lemma disjoint (d : RegularPowers R) (h : (patchSet P 1).Infinite) :
    ∃ e : ℕ → R, Parcel e ∧ ∀ i, (patchSet P (e i)).Nonempty := by
  choose next s u v g z w using branch P d
  let seq : ℕ → Many P := Nat.rec ⟨1,one_mul _,h⟩ (fun _ a => next a)
  have dv (i j : ℕ) (l : i ≤ j) : (seq i).val ∣ (seq j).val := by
    induction l with
    | refl => exact dvd_refl _
    | @step j _ ih => exact dvd_trans ih (u (seq j))
  have sep (i j : ℕ) (l : i < j) : s (seq i)*s (seq j) = 0 := by
    obtain ⟨r,hr⟩ := dvd_trans (dv (i+1) j l) (v (seq j))
    rw [hr,←mul_assoc,show s (seq i)*(seq (i+1)).val = 0 from z (seq i),zero_mul]
  exact ⟨fun i => s (seq i),⟨fun _ => g _,fun i j n => by
    rcases lt_or_gt_of_ne n with l|l
    · exact sep _ _ l
    rw [mul_comm];exact sep _ _ l⟩,fun _ => w _⟩

end
end CountableCorner
