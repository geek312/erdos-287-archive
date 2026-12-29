import verification.Scheme13SignSplit

/-! Reindex the signed contracted Rosser polynomial by its assigned pair.
Both coordinates are supported in their prescribed ranges. -/
namespace Erdos287.Scheme13SplitCells
open Finset Scheme9 Scheme10Far Chen.LinearSieve Scheme13Packets
open Scheme12WellFactorableCollapse Scheme12ContractedRosser
open Scheme13Separation Scheme13SignSplit Scheme13RosserScore Scheme13CapPack Scheme13Trace
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {R : RosserCut} {B C w : ℝ} {K j t r s : ℕ} {ps : List ℕ}


noncomputable def out (j : ℕ) (B : ℝ) (ps : List ℕ) :=
  ((assign j B ps).1.prod,(assign j B ps).2.prod)

def active (R : RosserCut) (j : ℕ) (B : ℝ) (v : ℕ × ℕ) :=
  ∃ ps ∈ rosserTerms R.P R.z true R.D, out j B ps = v

def cell (R : RosserCut) (K j : ℕ) (B : ℝ) (v : ℕ × ℕ) :=
  if active R j B v then aggregate R K (v.1*v.2) else 0

theorem out_prod (j : ℕ) (B : ℝ) (ps : List ℕ) :
    (out j B ps).1 * (out j B ps).2 = ps.prod := (pieces _ _ _).prod

theorem out_mem (e : ps ∈ rosserTerms R.P R.z true R.D) (j : ℕ) (B : ℝ) :
    out j B ps ∈ ps.prod.divisorsAntidiagonal := by
  refine Nat.mem_divisorsAntidiagonal.mpr ⟨out_prod _ _ _,?_⟩
  have h : 0 < ps.prod := by exact_mod_cast (valid_member e).positive R.prime
  exact h.ne'

theorem active_prod {v : ℕ × ℕ} (a : active R j B v) (e : ps ∈ rosserTerms R.P R.z true R.D)
    (h : v.1*v.2 = ps.prod) : v = out j B ps := by
  obtain ⟨qs,he,rfl⟩ := a
  rw [out_prod] at h
  rw [rosserTerms_prod_injective _ R.prime _ _ _ he e h]

theorem recover_cells (R : RosserCut) (K j : ℕ) (B : ℝ) (t : ℕ) :
    aggregate R K t = ∑ v ∈ t.divisorsAntidiagonal, cell R K j B v := by
  by_cases h : raw R t = 0
  · have zero : aggregate R K t = 0 := by
      rw [recover,coeff_retain,show rosserCoefficient R.P R.z true R.D t = 0 from h,zero_mul]
    rw [zero]
    symm
    refine sum_eq_zero fun v hv => ?_
    rw [cell,(Nat.mem_divisorsAntidiagonal.mp hv).1,zero,ite_self]
  obtain ⟨xs,he,rfl⟩ := occurrence h
  rw [sum_eq_single_of_mem (out j B xs) (out_mem he j B)]
  · rw [cell,if_pos (show active R j B (out j B xs) from ⟨xs,he,rfl⟩),out_prod]
  · intro v hv ne
    exact if_neg (fun a => ne (active_prod a he (Nat.mem_divisorsAntidiagonal.mp hv).1))

def Axis (R : RosserCut) (B : ℝ) := {xs : List ℕ // Chain R.P R.z xs ∧ (xs.prod:ℝ) ≤ B}

noncomputable def idx (x : Axis R B) : Fin (⌊B⌋₊+1) := ⟨x.val.prod,Nat.lt_succ_of_le (Nat.le_floor x.property.2)⟩

theorem axis_injective {x y : Axis R B} (h : x.val.prod = y.val.prod) : x = y :=
  Subtype.ext (x.property.1.inject y.property.1 R.prime h)

noncomputable instance axisFinite (R : RosserCut) (B : ℝ) : Fintype (Axis R B) :=
  Fintype.ofInjective idx (fun _ _ e => axis_injective (congrArg Fin.val e))

theorem axis_card (R : RosserCut) (B : ℝ) : Fintype.card (Axis R B) ≤ ⌊B⌋₊+1 := by
  simpa using Fintype.card_le_of_injective (idx (R:=R) (B:=B))
    (fun _ _ e => axis_injective (congrArg Fin.val e))

def phase (K : ℕ) (x : Axis R B) := (-1:ℝ)^x.val.length * multiplier K x.val.prod

theorem abs_phase (K : ℕ) (x : Axis R B) : |phase K x| ≤ 1 := by
  have h := multiplier_bounds K x.val.prod
  simpa [phase,abs_mul,abs_pow,abs_of_pos h.1] using h.2

theorem active_graph (x : Axis R B) (y : Axis R C) (j : ℕ) :
    active R j B (x.val.prod,y.val.prod) ↔ Graph R.P R.z j true B R.D x.val y.val := by
  constructor
  · rintro ⟨ps,he,eq⟩
    have a := (top_iff R).mp he
    have v := pieces j B ps
    have l := (a.1.sub v.left).inject x.property.1 R.prime (Prod.mk.inj eq).1
    have r := (a.1.sub v.right).inject y.property.1 R.prime (Prod.mk.inj eq).2
    exact ⟨ps,a.1,a.2,Prod.ext l r⟩
  · rintro ⟨ps,c,t,e⟩
    exact ⟨ps,(top_iff R).mpr ⟨c,t⟩,by rw [out,e]⟩

theorem aggregate_exact (e : ps ∈ rosserTerms R.P R.z true R.D) (K : ℕ) :
    aggregate R K ps.prod = (-1:ℝ)^ps.length * multiplier K ps.prod := by
  have h : ∃ xs ∈ rosserTerms R.P R.z true R.D, xs.prod = ps.prod := ⟨ps,e,rfl⟩
  have v := Classical.choose_spec h
  rw [recover,coeff_retain,rosserCoefficient,dif_pos h,
    rosserTerms_prod_injective _ R.prime _ _ _ v.1 e v.2]

theorem matrix (x : Axis R B) (y : Axis R C) (K j : ℕ) :
    cell R K j B (x.val.prod,y.val.prod) =
      (if Graph R.P R.z j true B R.D x.val y.val then 1 else 0) * (phase K x * phase K y) := by
  rw [cell,active_graph]
  split_ifs with ok
  · obtain ⟨ps,c,t,e⟩ := ok
    have h := pieces j B ps
    rw [e] at h
    have px : 0 < x.val.prod := by exact_mod_cast x.property.1.positive R.prime
    have py : 0 < y.val.prod := by exact_mod_cast y.property.1.positive R.prime
    change aggregate R K (x.val.prod * y.val.prod) = _
    rw [one_mul,h.prod,aggregate_exact ((top_iff R).mpr ⟨c,t⟩),← h.size,← h.prod,
      multiplier_mul K px.ne' py.ne',pow_add]
    unfold phase
    ring
  · simp

theorem separated (R : RosserCut) (K j n : ℕ)
    (h : ⌊B⌋₊ + 1 < 2^n) :
    Sep (cost n j) (fun (x : Axis R B) (y : Axis R C) =>
      cell R K j B (x.val.prod,y.val.prod)) := by
  have cut := graph_cost ((axis_card R B).trans_lt h) R.prime
    (x:=fun x : Axis R B => x.val) (y:=fun y : Axis R C => y.val)
    (A:=fun _ => R.D) (B:=fun _ => 1) (R:=fun _ => B)
    (fun x => x.property.1) (fun y => y.property.1)
    (fun _ => zero_lt_one.trans R.level) (fun _ => one_pos) (fun x => x.property.2) true j
  simp only [mul_one] at cut
  have ph := Sep.pure (fun x : Axis R B => phase K x) (fun y : Axis R C => phase K y)
    (abs_phase K) (abs_phase K)
  have z := Sep.mul cut ph
  rw [mul_one] at z
  exact z.congr fun x y => (matrix x y K j).symm

theorem active_axes (hr : 1 ≤ B) (hs : 1 ≤ C) (hw : 1 ≤ w) (hb : R.D*w ≤ B*C)
    (large : R.D ≤ w^j) {v : ℕ × ℕ} (h : active R j B v) :
    (∃ x : Axis R B, x.val.prod = v.1) ∧ (∃ y : Axis R C, y.val.prod = v.2) := by
  obtain ⟨ps,he,rfl⟩ := h
  have a := fits_power R.prime he R.level hr hs hw hb large Prod.mk.eta.symm
  have v := pieces j B ps
  have c := valid_member he
  exact ⟨⟨⟨_,c.sub v.left,a.1⟩,rfl⟩,⟨⟨_,c.sub v.right,a.2⟩,rfl⟩⟩


end
end Erdos287.Scheme13SplitCells
