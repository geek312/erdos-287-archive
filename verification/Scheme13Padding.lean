import verification.Scheme13EndpointAssumption

/-! Padding a fixed list with unused slopes. The chosen root set is
unchanged and unused auxiliary labels have zero coefficient. -/
namespace Erdos287.Scheme13Padding
open Finset Filter Scheme12AuxModel Scheme11Grouped Scheme13ContractedBridge
open Scheme13System Scheme13FactorApplication Scheme13EndpointAssumption
open Scheme13LabelResidue Scheme13RootReindex Scheme13DyadicRoot
open Erdos287GapTheory.AffineSieve
open scoped Classical
noncomputable section
set_option maxHeartbeats 1350000
variable {ι κ : Type} {k r K G m P : ℕ} {θ α : ℝ}

def tuck : (Sites ι ⊕ κ) ≃ Sites (ι ⊕ κ) where
  toFun
    | .inl none => none
    | .inl (some none) => some none
    | .inl (some (some i)) => some (some (.inl i))
    | .inr j => some (some (.inr j))
  invFun
    | none => .inl none
    | some none => .inl (some none)
    | some (some (.inl i)) => .inl (some (some i))
    | some (some (.inr j)) => .inr j
  left_inv := by rintro ((_|(_|_))|_) <;> rfl
  right_inv := by rintro (_|(_|(_|_))) <;> rfl

def join (k r : ℕ) : (Sites (Fin k) ⊕ Fin r) ≃ Sites (Fin (k+r)) :=
  tuck.trans (Equiv.optionCongr (Equiv.optionCongr finSumFinEquiv))

theorem restrict (B : κ → ℕ) (e : ι → κ) (he : Function.Injective e)
    {i j : ι} (h : Estimate B (e i) (e j) P θ α) :
    Estimate (B ∘ e) i j P θ α := by
  filter_upwards [h] with X hx Q hq hl V g f hv hdy hf
  refine hx Q hq hl V g f ?_ hdy hf
  intro w hw
  obtain ⟨⟨a,b,c,d,l⟩,u,v⟩ := hv w hw
  refine ⟨⟨a,b,c,d,?_⟩,u,v⟩
  intro p hp
  obtain ⟨z,l₁,l₂,l₃⟩ := l p hp
  exact ⟨e z,he.ne l₁,he.ne l₂,l₃⟩

def add (A : Sites (Fin k) → ℕ) (r : ℕ) :=
  Sum.elim A (fun j : Fin r => j.val+1) ∘ (join k r).symm

def embed (k r : ℕ) (a : Sites (Fin k)) := join k r (.inl a)

theorem emb_inj : Function.Injective (embed k r) :=
  (join k r).injective.comp Sum.inl_injective

theorem retract (A : Sites (Fin k) → ℕ) :
    add A r ∘ embed k r = A := by
  ext a
  simp [add,embed]

theorem inj {A : Sites (Fin k) → ℕ} (pos : ∀ z, r < A z)
    (h : Function.Injective A) : Function.Injective (add A r) := by
  have aux : Function.Injective (Sum.elim A (fun j : Fin r => j.val+1)) := by
    rintro (x|x) (y|y) eq <;> simp only [Sum.elim_inl, Sum.elim_inr] at eq
    · rw [h eq]
    · have := pos x
      omega
    · have := pos y
      omega
    · rw [Fin.ext (Nat.add_right_cancel eq)]
  exact aux.comp (join k r).symm.injective

theorem pad_estimate {A : Sites (Fin k) → ℕ} {L : ℕ} (le : r < L)
    (pos : ∀ z, r < A z) (hi : Function.Injective A) (b : ∀ z, A z ≤ L)
    (hp : L ≤ P) (hl : 2 ≤ L) (small : ∀ p : ℕ, Nat.Prime p → p ≤ L → p ∣ P)
    (dim : K=k+r+2) (h : Distribution K θ α) :
    Estimate A none (some none) P θ α := by
  have range (i : Sites (Fin (k+r))) : 0 < add A r i ∧ add A r i ≤ L := by
    unfold add
    rw [Function.comp_apply]
    cases (join k r).symm i with
    | inl z => exact ⟨lt_of_le_of_lt (Nat.zero_le _) (pos z),b z⟩
    | inr z => simp only [Sum.elim_inr]; omega
  have small' (x : ℕ) (xp : 0 < x) (xb : x ≤ L) (p : ℕ) (pr : Nat.Prime p)
      (dv : p ∣ x) : p ∣ P := small p pr ((Nat.le_of_dvd xp dv).trans xb)
  have s : System (add A r) P := by
    exact ⟨by omega,fun z => (range z).1,inj pos hi,
      fun x => small' _ (range x).1 (range x).2,
      fun x y lt => small' _ (Nat.sub_pos_of_lt lt) ((Nat.sub_le _ _).trans (range x).2)⟩
  have m := hp.trans (Nat.le_mul_of_pos_left P (s.slope none))
  have est := h _ dim (add A r) P s (hl.trans m) (fun z => (range z).2.trans m)
  have t := restrict (add A r) (embed k r) emb_inj (i:=none) (j:=some none) est
  rwa [retract] at t

theorem layout {A : Fin G × Fin m → ℕ} (size : 2 ≤ G*m) (b : G*m ≤ K)
    (pos : ∀ z, K < A z) (inj : Function.Injective A)
    (ha : α ≤ 1) (h : Distribution K θ α) (J : ℕ) :
    OnLayout A θ α J := by
  intro k hk g i j ne D
  let e := (markedOrder (indexing hk) g ne).trans (indexing hk)
  let B := A ∘ e
  let P := preMod (modulusSeed A) (D+1)
  let L := ∑ i, A i
  have lp := seed_large A D
  have au : ∀ z, A z ≤ L := fun z =>
    single_le_sum (f:=A) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have kl := (pos (g,i)).trans_le (au _)
  have small (p : ℕ) (pr : Nat.Prime p) (q : p ≤ L) : p ∣ P :=
    prime_dvd_preMod pr (Nat.factorial_pos _).ne' (Or.inl (Nat.dvd_factorial pr.pos q))
  have v : Estimate B none (some none) P θ α :=
    pad_estimate (r:=K-G*m) (L:=L) (by omega)
      (fun z => lt_of_le_of_lt (Nat.sub_le _ _) (pos (e z))) (inj.comp e.injective)
      (fun z => au (e z)) lp (by omega) small (by omega) h
  have sys : System B P := system_comp
    (system (fun z => lt_of_le_of_lt (Nat.zero_le _) (pos z)) inj (D+1)) e
  exact to_estimate sys ha v _


end
end Erdos287.Scheme13Padding
