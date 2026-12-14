import ReplicaBounds.Minimal

/-!
Anchor propagation: a transmitting support carrying any direct
anchor has direct anchors everywhere. The witness uses only the
union of the two starting cuts. No isotropy assumption is needed.
-/
namespace ReplicaBounds
open Pauli
variable {I L : Type*} [Finite I] [AddCommGroup L]
variable (π : I → L →+ Axis)

theorem shrink_anchor {R : Set I} {j : I} {u : L} (h : anchor π R j u) :
    ∃ R' ⊆ R, ∃ v, anchor π R' j v ∧ shortest π R' j := by
  obtain ⟨T,sub,v,hv,hs⟩ := reduce π (show active π R j u from ⟨h.1,h.2.1⟩)
  have ext (x) (hx : onSet π T x) : onSet π R x :=
    fun k hk => hx k (fun p => hk (sub p))
  have e := (h.2.2 v (ext v hv.1)).resolve_left hv.2
  exact ⟨T,sub,v,⟨hv.1,hv.2,fun z hz => by rw [e]; exact h.2.2 z (ext z hz)⟩,hs⟩

def anchored (D : Set I) (i : I) := ∃ R ⊆ D, ∃ u, anchor π R i u

theorem spread {D₀ R₀ S₀ : Set I} {i j₀ : I} {u₀ : L}
    (root : i ∈ S₀) (touch : j₀ ∈ S₀)
    (rsub : R₀ ⊆ D₀) (ssub : S₀ ⊆ D₀)
    (a₀ : anchor π R₀ j₀ u₀) (t₀ : carries π S₀) :
    anchored π D₀ i := by
  classical
  let cost (R S : Set I) := R.ncard * (Nat.card I+1) + (S \ R).ncard
  have better {T R S S' : Set I} (tr : T ⊂ R) : cost T S' < cost R S := by
    have h := Nat.mul_le_mul_right (Nat.card I+1) (Set.ncard_lt_ncard tr)
    rw [Nat.succ_mul] at h
    have q := Set.ncard_le_card (S' \ T)
    unfold cost; omega
  let P (n : ℕ) := ∃ R ⊆ D₀, ∃ S ⊆ D₀, ∃ j u,
     i∈S ∧ j∈S ∧ anchor π R j u ∧ shortest π R j ∧ carries π S ∧ cost R S = n
  obtain ⟨R',s',v',a',sh'⟩ := shrink_anchor π a₀
  have yes : ∃ n, P n :=
    ⟨_,R',s'.trans rsub,S₀,ssub,j₀,v',root,touch,a',sh',t₀,rfl⟩
  obtain ⟨R,sr,S,ss,j,u,hi,hj,a,sh,t,hcost⟩ := Nat.find_spec yes
  by_cases ir : i∈R
  · obtain ⟨T,st,v,av⟩ := axes π a sh i ir
    exact ⟨T,st.trans sr,v,av⟩
  have hd : R ∪ S ⊆ D₀ := Set.union_subset sr ss
  by_cases minimal : ∀ z, active π (R ∪ S) i z →
      ∀ k∈S, k∉R → π k z ≠ 0
  · obtain ⟨f,h0,hf,b⟩ := t.1
    obtain ⟨w,hw⟩ := transfer π hi ir hj a f h0 hf b
      (fun z hz p => minimal z ⟨hz,p⟩)
    exact ⟨_,Set.diff_subset.trans hd,w,hw⟩
  push Not at minimal
  obtain ⟨z,hz,k,ks,kr,kz⟩ := minimal
  have cut : active π ((R ∪ S) \ {k}) i z := by
    refine ⟨fun l hl => ?_,hz.2⟩
    by_cases p : l=k
    · subst l; exact kz
    · exact hz.1 l (fun q => hl ⟨q,p⟩)
  obtain ⟨S',st,v,av,sv⟩ := reduce π cut
  have fine : S' ⊆ R ∪ S := st.trans Set.diff_subset
  have ti : i ∈ S' := by by_contra ne; exact av.2 (av.1 _ ne)
  by_cases narrow : anchor π S' i v
  · exact ⟨_,fine.trans hd,v,narrow⟩
  have q : ¬ (∀ x, onSet π S' x → π i x=0 ∨ π i x=π i v) :=
    fun eq => narrow ⟨av.1,av.2,eq⟩
  push Not at q
  obtain ⟨w,sw,pw,ne⟩ := q
  have tw := full_line π sv v w av ⟨sw,pw⟩ ne
  have missed : k ∉ S' := fun h => (st h).2 rfl
  have meet : ∃ l∈S', l∈R := by
    by_contra! no
    have subset : S' ⊆ S := fun l hl => (fine hl).resolve_left (no l hl)
    exact av.2 (t.2 v (fun l hl => av.1 l (fun m => hl (subset m))) k ks
      (av.1 k missed) i hi)
  obtain ⟨l,hls,hlr⟩ := meet
  obtain ⟨T,tr,b,ab⟩ := axes π a sh l hlr
  obtain ⟨U,ut,c,ac,sc⟩ := shrink_anchor π ab
  have ur := ut.trans tr
  have minCost := Nat.find_min' yes (m := cost U S')
    ⟨U,ur.trans sr,S',fine.trans hd,l,c,ti,hls,ac,sc,tw,rfl⟩
  have less : cost U S' < cost R S := by
    by_cases eq : U=R
    · subst U
      have sub : S' \ R ⊆ S \ R := fun m e => ⟨(fine e.1).resolve_left e.2,e.2⟩
      have proper := (Set.ssubset_iff_of_subset sub).mpr
        ⟨k,⟨ks,kr⟩,fun h => missed h.1⟩
      exact Nat.add_lt_add_left (Set.ncard_lt_ncard proper) _
    · exact better (Set.ssubset_iff_subset_ne.mpr ⟨ur,eq⟩)
  omega

end ReplicaBounds
