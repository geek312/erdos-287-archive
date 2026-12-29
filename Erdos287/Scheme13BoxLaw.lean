import Erdos287.Scheme13Layer
import Erdos287.Scheme10KernelBox
import Erdos287.Scheme11BoxComparison

/-! Three integrals against the discrete, squarefree sieve measure.
The tilt is on the second moment only. -/
namespace Erdos287.Scheme13BoxLaw
open Finset MeasureTheory Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel Ordinary PrimeConditioned Maynard.Cube Transfer
open Scheme12FarCDF Scheme10.KernelBox
noncomputable section

variable {P : ℕ} {N h W : ℝ}

def arg (N h : ℝ) (r : ℕ) := log r / (h * log N)

def cut (N h W : ℝ) (f : ℝ → ℝ) (r : ℕ) :=
  if arg N h r ≤ W-1 then f (arg N h r) else 0

def value (N h W : ℝ) := cut N h W g

def tilted (N h W : ℝ) (r : ℕ) := exp (arg N h r/W)

def total (P : ℕ) (N : ℝ) (v : ℕ → ℝ) :=
  ∑ r ∈ sieveAtoms P N, v r / (r.totient:ℝ)

theorem arg_nonneg (hn : 1 < N) (hh : 0 < h) (r : ℕ) : 0 ≤ arg N h r := by
  by_cases h0 : r = 0
  · simp [h0,arg]
  exact div_nonneg (log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast Nat.pos_of_ne_zero h0))
    (mul_pos hh (log_pos hn)).le

theorem arg_le {r : ℕ} (hn : 1 < N) (hh : 0 < h) (hr : 0 < r) (u : ℝ) :
    arg N h r ≤ u ↔ r ≤ ⌊N^(h*u)⌋₊ := by
  have n := zero_lt_one.trans hn
  have p : (0:ℝ) < r := by exact_mod_cast hr
  rw [arg,div_le_iff₀ (mul_pos hh (log_pos hn)), Nat.le_floor_iff (by positivity),
    ← Real.log_le_log_iff p (by positivity), log_rpow n]
  ring_nf

theorem atoms_le {u : ℝ} (hn : 1 < N) (hh : 0 < h) (hu : h*u ≤ 1) :
    (sieveAtoms P N).filter (fun i => arg N h i ≤ u) = sieveAtoms P (N^(h*u)) := by
  have l := Nat.floor_mono (show N^(h*u) ≤ N from by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn.le hu)
  ext r
  simp only [sieveAtoms,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨⟨a,_⟩,b⟩,z⟩
    exact ⟨⟨a,(arg_le hn hh a u).mp z⟩,b⟩
  · rintro ⟨⟨a,z⟩,b⟩
    exact ⟨⟨⟨a,z.trans l⟩,b⟩,(arg_le hn hh a u).mpr z⟩

theorem compare_cut (hnn : 0 ≤ N) (hp : 0 < P) (hl : log P ≤ dy 7100)
    (hx : dy 39999 ≤ log N) (hs : 1/dy 890 ≤ h) (hw : 1 < W)
    (hc : h*(W-1) ≤ 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 (W-1)))
    (hm : Measurable f) (hd : AntitoneOn f (Set.Icc 0 (W-1))) (h0 : f 0 = 1)
    (he : ∀ y ∈ Set.Icc 0 (W-1), 0 ≤ f y) :
    |total P N (cut N h W f) / (residueDensity P * log N * h) -
      ∫ y in Set.Icc 0 (W-1), f y| ≤ 1/dy 5000 := by
  have hn := (Real.log_pos_iff hnn).mp ((dy_pos _).trans_le hx)
  have hh := (one_div_pos.mpr (dy_pos _)).trans_le hs
  let s := (sieveAtoms P N).filter (fun i => arg N h i ≤ W-1)
  let w := fun i : ℕ => (i.totient:ℝ)⁻¹ / (residueDensity P * log N * h)
  have eq : total P N (cut N h W f) / (residueDensity P * log N * h) =
      ∑ i ∈ s, w i * f (arg N h i) := by
    unfold s total w
    rw [sum_filter, sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold cut
    split <;> simp only [div_eq_mul_inv] <;> ring
  rw [eq]
  apply Scheme13Layer.compare (sub_nonneg.mpr hw.le) hf hm hd h0 he
  · intro i hi
    exact ⟨arg_nonneg hn hh i,(mem_filter.mp hi).2⟩
  intro u hu
  have uh := (mul_le_mul_of_nonneg_left hu.2 hh.le).trans hc
  have se : s.filter (fun i => arg N h i ≤ u) = sieveAtoms P (N^(h*u)) := by
    rw [← atoms_le hn hh uh]
    ext i
    simp only [s,mem_filter]
    exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,b.trans hu.2⟩,b⟩⟩
  rw [← sum_filter,se]
  unfold w
  rw [← sum_div,← div_div]
  change |cdf P N (h*u)/h - u| ≤ _
  have b := step_bracket hnn hp hl hx hs ({0} : Finset ℕ) (fun _ => 1) (fun _ => u)
    (fun _ _ => zero_le_one) (fun _ _ => hu.1) (by simp)
  simpa only [sum_singleton,one_mul] using b

theorem value_bounds (hn : 1 < N) (hh : 0 < h) (r : ℕ) :
    0 ≤ value N h W r ∧ value N h W r ≤ 1 := by
  have h0 := arg_nonneg hn hh r
  unfold value cut g
  split
  · exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem value_anti (hn : 1 < N) (hh : 0 < h) {p r : ℕ} (hp : 0 < p) (hr : p ≤ r) :
    value N h W r ≤ value N h W p := by
  have e : arg N h p ≤ arg N h r := div_le_div_of_nonneg_right
    (log_le_log (by positivity) (Nat.cast_le.mpr hr)) (mul_pos hh (log_pos hn)).le
  by_cases h0 : arg N h r ≤ W-1
  · simp only [value,cut,if_pos h0,if_pos (e.trans h0),g]
    exact one_div_le_one_div_of_le (by linarith [arg_nonneg hn hh p]) (by linarith)
  · exact (show value N h W r = 0 by simp [value,cut,h0]).le.trans (value_bounds hn hh p).1

end
end Erdos287.Scheme13BoxLaw
