import GuardedDuality.Selector

/-! # Perfectness of the whole padding layer -/
namespace GuardedDuality.Channel.Chart
open scoped Classical
open Role
noncomputable section
variable {α I Ω K : Type} {C : ℕ} {c : Chart α I C} [Field K] {f : Shares α K Ω}
  {S : Set c.Role}

lemma read_old (h : Reads f (c.old ⁻¹' S)) : Reads (c.share f) S := by
  rintro ⟨d,x,u,v⟩ ⟨e,y,p,q⟩ a
  exact h (d,x) (e,y) (fun i hi => (a (c.old i) hi).1)

lemma read_dealer (a : dealer ∈ S) : Reads (c.share f) S := fun _ _ h => h _ a

lemma read_last {i : I} (a : c.sel i ∈ S) (b : last i ∈ S) : Reads (c.share f) S := by
  rintro ⟨d,x,u,v⟩ ⟨e,y,p,q⟩ h
  have k : d + u i = e + p i := (h _ a).1
  have l : u i = p i := h _ b
  rw [l] at k
  exact add_right_cancel k

lemma read_edge {e : c.Edge} (a : c.sel (c.source e) ∈ S) (b : edge e ∈ S)
    (t : node e.1 ∈ S) : Reads (c.share f) S := by
  rintro ⟨d,x,u,v⟩ ⟨d',y,p,q⟩ h
  have k : d + u (c.source e) = d' + p (c.source e) := (h _ a).1
  have l : u (c.source e) + v e = p (c.source e) + q e := h _ b
  have j : (fun i => v ⟨e.1,i⟩) = (fun i => q ⟨e.1,i⟩) := (h _ t).2
  have w : v e = q e := congrFun j e.2
  rw [w] at l
  rw [add_right_cancel l] at k
  exact add_right_cancel k

lemma hidden (raw : Hides f (c.old ⁻¹' S)) (d0 : dealer ∉ S)
    (l : ∀ i, last i ∈ S → c.sel i ∉ S)
    (b : ∀ e, edge e ∈ S → node e.1 ∈ S → c.sel (c.source e) ∉ S) :
    Hides (c.share f) S := by
  intro d k
  obtain ⟨π,hπ⟩ := raw d k
  let w : I → K := fun i => if c.sel i ∈ S then d-k else 0
  let z : c.Edge → K := fun e => if edge e ∈ S then -w (c.source e) else 0
  have fix (v : Vertex α I) (hv : node v ∈ S) (j : Fin (C-c.cost v)) : z ⟨v,j⟩ = 0 := by
    unfold z
    split
    · rename_i h
      simp [w,b _ h hv]
    · rfl
  refine ⟨Equiv.prodCongr π (Equiv.prodCongr (Equiv.addRight w) (Equiv.addRight z)),?_⟩
  rintro ⟨x,u,v⟩
  change Agree _ S (d,x,u,v) (k,π x,u+w,v+z)
  intro i hi
  cases i with
  | dealer => exact (d0 hi).elim
  | last i =>
    change u i = (u+w) i
    simp [w,l _ hi]
  | edge e =>
    change u (c.source e) + v e = (u+w) (c.source e) + (v+z) e
    simp only [Pi.add_apply,z,if_pos hi]
    ring
  | node i =>
    refine ⟨?_,?_⟩
    · cases i with
      | inl a => exact hπ x a hi
      | inr j =>
        change d + u j = k + (u+w) j
        change c.sel j ∈ S at hi
        simp only [Pi.add_apply,w,if_pos hi]
        ring
    · change (fun j => v ⟨i,j⟩) = fun j => (v+z) ⟨i,j⟩
      funext j
      simp [fix i hi j]

theorem perfect (c : Chart α I C) (a : Perfect f) : Perfect (c.share f) := by
  intro S
  by_cases h : Reads (c.share f) S
  · exact .inl h
  exact .inr (hidden ((a _).resolve_left (fun r => h (read_old r)))
    (fun b => h (read_dealer b)) (fun _ b z => h (read_last z b))
    (fun _ b t z => h (read_edge z b t)))

lemma aux_old (c : Chart α I C) (S : Set α) :
    c.old ⁻¹' (c.old '' S ∪ c.aux) = S := by ext; simp [old,aux]

lemma private_old {T : Set α} (a : Hides f T) :
    Hides (c.share f) (c.old '' T ∪ c.aux) := by
  apply hidden
  · rwa [aux_old]
  · simp [aux,old]
  · simp [sel,aux,old]
  · simp [sel,aux,old]

omit [Field K] in
theorem hidden_empty (f : Shares α K Ω) : Hides f ∅ :=
  fun _ _ => ⟨Equiv.refl _,by simp [Agree]⟩

end
end GuardedDuality.Channel.Chart
