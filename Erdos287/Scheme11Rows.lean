import Erdos287.Scheme11GroupedSieve
import Erdos287.Scheme10SieveReduction

/-! Encode finite interval rows as pairs of opposite endpoint charges. -/
namespace Erdos287.Scheme11Rows
open Finset
open Scheme10Far (Expansion RosserCut)
open Erdos287GapTheory.AffineSieve Scheme11Grouped
open scoped Classical
noncomputable section

def Good (prim : Bool) (E : Expansion) : Prop :=
  ∀ t ∈ E.rows, E.residue t < E.modulus t ∧
    (prim = true → (E.residue t).Coprime (E.modulus t))

theorem valid {E : Expansion} (h : Good true E) : E.valid 0 := by
  intro t ht
  obtain ⟨a,c⟩ := h t ht
  exact ⟨Nat.zero_le _,by omega,a,c rfl⟩

def term (q r x : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ (Icc 1 x).filter (fun k => k % q = r), f k

theorem interval_row {q r a b : ℕ} (hr : r < q) (hab : a ≤ b) (f : ℕ → ℝ) :
    (∑ n ∈ (Ioc a b).filter (fun n => n ≡ r [MOD q]), f n) =
    term q r b f - term q r a f := by
  have e (x : ℕ) : Icc 1 x = Ioc 0 x := by ext n; simp; omega
  unfold term
  simp only [e,sum_filter,Nat.ModEq,Nat.mod_eq_of_lt hr]
  exact eq_sub_of_add_eq' (sum_Ioc_consecutive _ (Nat.zero_le _) hab)

structure Atom (red : Bool) where
  m : ℕ
  a : ℕ
  x : ℕ
  c : ℝ
  lt : a < m
  unit : red = true → a.Coprime m

variable {red : Bool}

def dummy (red : Bool) : Atom red := ⟨1,0,0,0,by decide,by intros; decide⟩

def packed {α : Type*} [Fintype α] (R : α → Atom red) : Expansion :=
  let f (i : ℕ) := if h : i < Fintype.card α then R ((Fintype.equivFin α).symm ⟨i,h⟩)
                    else dummy red
  ⟨range (Fintype.card α),fun i => (f i).c,fun i => (f i).m,fun i => (f i).a,
    fun i => (f i).x⟩

theorem packed_good {α : Type*} [Fintype α] (R : α → Atom red) : Good red (packed R) := by
  intro t ht
  have h : t < Fintype.card α := mem_range.mp ht
  simp only [packed,dif_pos h]
  exact ⟨Atom.lt _,Atom.unit _⟩

theorem packed_eval {α : Type*} [Fintype α] (R : α → Atom red) (f : ℕ → ℝ) :
    (packed R).eval f = ∑ i, (R i).c * term (R i).m (R i).a (R i).x f := by
  let F (t : ℕ) :=
    if h : t < Fintype.card α then R ((Fintype.equivFin α).symm ⟨t,h⟩) else dummy red
  change (∑ i ∈ range (Fintype.card α), (F i).c * term (F i).m (F i).a (F i).x f) = _
  rw [← Finset.sum_coe_sort]
  let j : ↥(range (Fintype.card α)) ≃ Fin (Fintype.card α) :=
    ⟨fun x => ⟨x,mem_range.mp x.2⟩,fun y => ⟨y,mem_range.mpr y.2⟩,fun _ => rfl,fun _ => rfl⟩
  let e := j.trans (Fintype.equivFin α).symm
  apply Fintype.sum_equiv e
  intro i
  simp only [F,dif_pos (mem_range.mp i.property)]
  rfl

def Cell (red : Bool) (B : ℕ) (f : (ℕ → ℝ) → ℝ) : Prop :=
  (∀ h, f h = 0) ∨ ∃ q ≤ B, ∃ r < q, (red = true → r.Coprime q) ∧
    ∃ a b : ℕ, a ≤ b ∧ ∀ h, f h = term q r b h - term q r a h

theorem combine {α : Type*} (S : Finset α) {B : ℕ} (hp : 0 < B)
    (c : α → ℝ) (f : α → (ℕ → ℝ) → ℝ) (hf : ∀ i ∈ S, Cell red B (f i)) :
    ∃ E : Expansion, Good red E ∧ (∀ t ∈ E.rows, E.modulus t ≤ B) ∧
      (∀ h, (∑ i ∈ S, c i * f i h) = E.eval h) := by
  have h (i : ↥S) : ∃ R : Bool → Atom red, (∀ b, (R b).m ≤ B) ∧
      ∀ h, c i * f i h = ∑ b, (R b).c * term (R b).m (R b).a (R b).x h := by
    rcases hf _ i.property with z|⟨q,l,r,hr,u,a,b,_,e⟩
    · refine ⟨fun _ => dummy red,fun _ => hp,fun h => ?_⟩
      simp [z,dummy]
    · refine ⟨fun j => ⟨q,r,if j then b else a,if j then c i else -(c i),hr,u⟩,
        fun _ => l,fun h => ?_⟩
      rw [e,Fintype.sum_bool]; simp; ring
  choose R hR eq using h
  let A (p : ↥S × Bool) := R p.1 p.2
  refine ⟨packed A,packed_good A,?_,fun h => ?_⟩
  · intro t ht
    have lt : t < Fintype.card (↥S × Bool) := mem_range.mp ht
    simp only [packed,dif_pos lt,A]
    exact hR _ _
  · rw [packed_eval,Fintype.sum_prod_type,← Finset.sum_coe_sort]
    exact sum_congr rfl fun i _ => eq i h

end
end Erdos287.Scheme11Rows
