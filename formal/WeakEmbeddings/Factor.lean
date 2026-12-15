import WeakEmbeddings.Node
import AffineEmbeddings.Conjugate

/-! Relative similarities eliminate irrelevant choices of word representatives. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : A → Sim F} {p q : Sim F} {r s : ℝ}

def part (p q : Sim F) : Sim F :=
  ⟨q.r / p.r, div_pos q.pos p.pos, q.U.trans p.U.symm, p.back q.b⟩

@[simp] lemma part_r (p q : Sim F) : (part p q).r = q.r / p.r := rfl

lemma part_act (p q : Sim F) (x : F) : (part p q).act x = p.back (q.act x) := by
  rw [Sim.act]
  change p.back q.b + (q.r/p.r) • p.U.symm (q.U x) = _
  rw [Sim.back,Sim.back,Sim.act,add_sub_right_comm,map_add,map_smul,smul_add,
    div_eq_inv_mul,mul_smul]

@[simp] lemma chain_part (p q : Sim F) : p.chain (part p q) = q := by
  apply sim_ext
  · rw [chain_r,part_r,mul_div_cancel₀ _ p.ne]
  intro x
  rw [Sim.act_chain,part_act,Sim.act_back]

@[simp] lemma part_self (p : Sim F) : part p p = Sim.unit F :=
  chain_inj (p:=p) (by simp)

lemma part_back (p q : Sim F) (x : F) : (part p q).back (p.back x) = q.back x := by
  rw [← Sim.back_chain,chain_part]

lemma part_mul (p q w : Sim F) : (part p q).chain (part q w) = part p w :=
  chain_inj (p:=p) (by rw [← chain_assoc,chain_part,chain_part,chain_part])

lemma push_mul (p q : Sim E) (u v : Sim F) (f : Emb E F) :
    push (p.chain q) (u.chain v) f = push q v (push p u f) := by
  apply emb_ext
  intro x
  simp [ev_push]

lemma Node.between (h₁ : Node ψ s p) (h₂ : Node ψ (r/p.r) (part p q)) (hr : r ≤ s) :
    Node ψ r q := by
  simpa using h₁.join h₂ hr

lemma decrease_back {Y : Set F} {x : F} (hY : Attr ψ Y)
    (h : Node ψ r (part p q)) (hx : q.back x ∈ Y) : p.back x ∈ Y := by
  simpa only [part_act,Sim.act_back] using h.maps hY hx

end WeakEmbeddings
