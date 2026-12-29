import verification.Scheme13SplitCells

/-! A signed sum of two-factor convolutions for each prescribed split.
The equality holds at all integers. The factors use the original
one-boundedness and support predicates. -/
namespace Erdos287.Scheme13Decompose
open Finset Scheme9 Scheme10Far Chen.LinearSieve Scheme13Packets
open Scheme12WellFactorableCollapse Scheme12ContractedRosser
open Scheme13Separation Scheme13SignSplit Scheme13RosserScore Scheme13CapPack Scheme13Trace
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {R : RosserCut} {B C w : ℝ} {K j t r s : ℕ} {ps : List ℕ}

open Scheme13SplitCells

def extend (f : Axis R B → ℝ) : ArithmeticFunction ℝ where
  toFun t := if h : ∃ x : Axis R B, x.val.prod = t then f (Classical.choose h) else 0
  map_zero' := by
    apply dif_neg
    rintro ⟨x,hx⟩
    have p : 0 < x.val.prod := by exact_mod_cast x.property.1.positive R.prime
    exact p.ne' hx

theorem extend_apply (f : Axis R B → ℝ) (r : ℕ) :
    extend f r = if h : ∃ x : Axis R B, x.val.prod = r then f (Classical.choose h) else 0 := rfl

theorem extend_value (f : Axis R B → ℝ) (x : Axis R B) :
    extend f x.val.prod = f x := by
  have h : ∃ y : Axis R B, y.val.prod = x.val.prod := ⟨x,rfl⟩
  rw [extend_apply,dif_pos h,axis_injective (Classical.choose_spec h)]

theorem supported (f : Axis R B → ℝ) : Supported B (extend f) := by
  intro r h
  rw [extend_apply] at h
  split at h
  · rename_i u
    obtain ⟨x,rfl⟩ := u
    exact x.property.2
  · contradiction

theorem bounded {f : Axis R B → ℝ} (h : ∀ x, |f x| ≤ 1) : OneBounded (extend f) := by
  intro r
  rw [Real.norm_eq_abs,extend_apply]
  split
  · exact h _
  · simp

def SumSplit (B C a : ℝ) (f : ℕ → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (v : I → ℝ) (l r : I → ArithmeticFunction ℝ),
    (∑ i, |v i|) ≤ a ∧
    (∀ i, Supported B (l i) ∧ OneBounded (l i)) ∧
    (∀ i, Supported C (r i) ∧ OneBounded (r i)) ∧
    ∀ t, f t = ∑ i, v i * ((l i * r i) t)

theorem realize {a : ℝ} (hr : 1 ≤ B) (hs : 1 ≤ C) (hw : 1 ≤ w) (hb : R.D*w ≤ B*C)
    (large : R.D ≤ w^j)
    (h : Sep a (fun (x : Axis R B) (y : Axis R C) =>
      cell R K j B (x.val.prod,y.val.prod))) :
    SumSplit B C a (aggregate R K) := by
  obtain ⟨I,ii,v,l,r,u,wl,wr,e⟩ := h
  refine ⟨I,ii,v,fun i => extend (l i),fun i => extend (r i),u,
    fun i => ⟨supported _,bounded (wl i)⟩,fun i => ⟨supported _,bounded (wr i)⟩,?_⟩
  intro t
  rw [recover_cells R K j B t]
  simp only [ArithmeticFunction.mul_apply,Finset.mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun p _ => ?_
  by_cases x : ∃ x : Axis R B, x.val.prod = p.1
  · by_cases y : ∃ y : Axis R C, y.val.prod = p.2
    · obtain ⟨x,hx⟩ := x
      obtain ⟨y,hy⟩ := y
      have e' : p = (x.val.prod,y.val.prod) := Prod.ext hx.symm hy.symm
      rw [e']
      simpa only [extend_value] using e x y
    · have z : ¬active R j B p := fun h => y (active_axes hr hs hw hb large h).2
      simp [cell,z,extend_apply,y]
  · have z : ¬active R j B p := fun h => x (active_axes hr hs hw hb large h).1
    simp [cell,z,extend_apply,x]

def digits (L : ℝ) := Nat.log 2 (⌊L⌋₊ + 1) + 1

def budget (j : ℕ) (L : ℝ) := (2*(digits L : ℝ))^(3*j+4)

theorem budget_pos (j : ℕ) (L : ℝ) : 0 < budget j L := by
  unfold budget digits
  positivity

theorem decomposes {L : ℝ} (R : RosserCut) (K j : ℕ)
    (hr : 1 ≤ B) (hs : 1 ≤ C) (hw : 1 ≤ w) (hb : R.D*w ≤ B*C)
    (large : R.D ≤ w^j) (bound : B ≤ L) :
    SumSplit B C (budget j L) (aggregate R K) := by
  have hd : ⌊B⌋₊+1 < 2^digits L :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.floor_mono bound) 1)
      (Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) _)
  apply realize hr hs hw hb large
  exact (separated R K j (digits L) hd).mono (cost_bound (Nat.succ_pos _) _)

theorem normalize {a : ℝ} {f : ℕ → ℝ} (ha : 0 < a) (h : SumSplit B C a f) :
    SumSplit B C 1 (fun t => f t / a) := by
  obtain ⟨I,ii,v,l,r,u,h₁,h₂,e⟩ := h
  refine ⟨I,ii,fun i => v i/a,l,r,?_,h₁,h₂,?_⟩
  · simp only [abs_div,abs_of_pos ha,← Finset.sum_div]
    exact (div_le_one ha).mpr u
  · intro t
    simp only [e t,div_mul_eq_mul_div,Finset.sum_div]

def EverySplit (L : ℝ) (f : ℕ → ℝ) :=
  ∀ B C : ℝ, 1 ≤ B → 1 ≤ C → B*C = L → SumSplit B C 1 f

theorem every_split {L : ℝ} (R : RosserCut) (K j : ℕ)
    (hw : 1 ≤ w) (hb : R.D*w ≤ L) (large : R.D ≤ w^j) :
    EverySplit L (fun t => aggregate R K t / budget j L) := by
  intro B C hr hs eq
  exact normalize (budget_pos _ _) (decomposes R K j hr hs hw (hb.trans_eq eq.symm)
    large ((le_mul_of_one_le_right (zero_le_one.trans hr) hs).trans_eq eq))


end
end Erdos287.Scheme13Decompose
