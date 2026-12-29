import Erdos287GapTheory.SelbergHarmonic

namespace Erdos287GapTheory.AffineSieve
open Finset

private noncomputable def cost (p : ℕ) : ℝ := correction p*(2+Real.log p)
private noncomputable def potential (x : ℝ) := (Real.log x + 3)/(x-1)

private theorem cost_nonneg {p : ℕ} (hp : 2≤p) : 0 ≤ cost p := by
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1≤p)
  unfold cost correction
  exact mul_nonneg (by positivity) (by linarith [Real.log_nonneg h])

private theorem cost_step {p : ℕ} (hp : 2≤p) :
    cost p ≤ potential p - potential (p+1) := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp
  have h' : 0 < (p:ℝ) := by linarith
  have hd := Real.log_le_sub_one_of_pos (div_pos (show 0<(p:ℝ)+1 by linarith) h')
  rw [Real.log_div (by positivity) h'.ne'] at hd
  have hl : Real.log ((p:ℝ)+1)-Real.log p ≤ 1/p := hd.trans_eq (by field_simp; ring)
  have hb := mul_le_mul_of_nonneg_left hl (show 0 ≤ (p:ℝ)-1 by linarith)
  have he : ((p:ℝ)-1)*(1/p) ≤ 1 := by field_simp; linarith
  have hid : potential p-potential (p+1)-cost p =
      (1-((p:ℝ)-1)*(Real.log (p+1)-Real.log p))/((p:ℝ)*(p-1)) := by
    unfold cost correction potential
    rw [add_sub_cancel_right]
    field_simp [h'.ne',show (p:ℝ)-1≠0 by linarith]
    ring
  apply sub_nonneg.mp
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr (hb.trans he)) (by positivity)

private theorem cost_sum (S : Finset ℕ) (hS : ∀ p∈S, p.Prime) : ∑ p ∈ S, cost p ≤ 4 := by
  have aux (m : ℕ) : ∑ p ∈ Ico 2 (m+2), cost p ≤ potential 2 - potential (m+2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m+1+2=m+2+1 by omega,sum_Ico_succ_top (by omega)]
      have h := cost_step (p:=m+2) (by omega)
      push_cast at *
      rw [show (m:ℝ)+1+2 = (m:ℝ)+2+1 by ring]
      linarith
  let m := S.sup id
  have sub : S ⊆ Ico 2 (m+2) := fun p hp => mem_Ico.mpr ⟨(hS p hp).two_le,
    lt_of_le_of_lt (le_sup (f := id) hp) (by dsimp [m]; omega)⟩
  have hv : 0 ≤ potential ((m:ℝ)+2) := by
    unfold potential
    exact div_nonneg (by linarith [Real.log_nonneg (show 1 ≤ (m:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) m])]) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have hstart : potential 2 ≤ 4 := by
    unfold potential
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => cost_nonneg (mem_Ico.mp hp).1)).trans
    ((aux m).trans (by linarith))

private theorem base_mass (P : ℕ) (t : ℝ) : cutMass (partialWeight P ∅) (Real.exp t) =
    harmonicPrefix P (⌊Real.exp t⌋₊+1) := by
  classical
  have he (z : ℕ) : range (z+1) = insert 0 (Icc 1 z) := by
    ext n; simp only [mem_range,mem_insert,mem_Icc]; omega
  simp [cutMass,partialWeight,harmonicPrefix,sum_filter,he]

private theorem empty_error {P : ℕ} (hp : 0<P) (t : ℝ) :
    |cutMass (partialWeight P ∅) (Real.exp t)-residueDensity P*max t 0| ≤ 2+Real.log P := by
  rw [base_mass]
  by_cases ht : 0≤t
  · have hh := periodic_harmonic hp (Real.one_le_exp_iff.mpr ht)
    simpa [max_eq_left ht] using hh
  · have hf := Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr (lt_of_not_ge ht))
    simp [hf,harmonicPrefix,sum_filter,max_eq_right (le_of_not_ge ht)]
    linarith [Real.log_nonneg (by exact_mod_cast hp : (1:ℝ)≤P)]

private theorem corrected_error {P : ℕ} (hp : 0<P) (S : Finset ℕ)
    (hS : ∀ p∈S, p.Prime ∧ P.Coprime p) (t : ℝ) :
    |cutMass (partialWeight P S) (Real.exp t)-residueDensity P*max t 0| ≤
      (2+Real.log P)*Real.exp (∑ p∈S, cost p) := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => simpa using empty_error hp t
  | @insert p S hout ih =>
    obtain ⟨hpr,hcop⟩ := hS p (mem_insert_self _ _)
    have rest := fun x hx => hS x (mem_insert_of_mem hx)
    let ρ := residueDensity P
    let v := fun x : ℝ => ρ*max x 0
    let F := fun x => cutMass (partialWeight P S) (Real.exp x)
    let E := (2+Real.log P)*Real.exp (∑ l∈S, cost l)
    let u := t-Real.log p
    let w := u-Real.log p
    have herr (x : ℝ) : |F x-v x|≤E := ih rest x
    have hp' : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
    have hρ : 0≤ρ := by dsimp [ρ,residueDensity]; positivity
    have hρ' : ρ≤1 := (div_le_one (by exact_mod_cast hp : (0:ℝ)<P)).mpr (by exact_mod_cast Nat.totient_le P)
    have hl := Real.log_nonneg hp'.le
    have hc : 0 ≤ correction p := by unfold correction; positivity
    have hv : |v u-v w| ≤ Real.log p := by
      have hmax : |max u 0 - max w 0| ≤ Real.log p := by
        dsimp [w]; rw [abs_le]; constructor <;> simp only [max_def] <;> split_ifs <;> linarith
      dsimp [v]; rw [← mul_sub,abs_mul,abs_of_nonneg hρ]
      exact (mul_le_mul_of_nonneg_left hmax hρ).trans (by nlinarith)
    have hdiff : |F u-F w| ≤ 2*E+Real.log p := by
      have hEq : F u-F w = ((F u-v u)+(v u-v w))-(F w-v w) := by ring
      rw [hEq]
      exact (abs_sub _ _).trans (by linarith [abs_add_le (F u-v u) (v u-v w),herr u,herr w])
    have hsum : 0 ≤ ∑ l∈S, cost l := sum_nonneg fun l hl => cost_nonneg (rest l hl).1.two_le
    have hE : 1 ≤ E := by
      have hf := Real.one_le_exp_iff.mpr hsum
      have hlog := Real.log_nonneg (by exact_mod_cast hp : (1:ℝ)≤P)
      dsimp [E]; nlinarith
    have hcombine : E + correction p*(2*E+Real.log p) ≤ E*Real.exp (cost p) := by
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (cost p)) (by linarith : 0 ≤ E)
      have extra := mul_nonneg hc (mul_nonneg hl (sub_nonneg.mpr hE))
      unfold cost at he ⊢; nlinarith
    rw [mass_insert_prime hpr hcop (fun l hl => (rest l hl).1) hout]
    have hu : Real.exp t / p = Real.exp u := by simp [u,Real.exp_sub,Real.exp_log (by positivity : 0<(p:ℝ))]
    have hw : Real.exp t / ((p:ℝ)*p) = Real.exp w := by
      rw [div_mul_eq_div_div,hu]; simp [w,Real.exp_sub,Real.exp_log (by positivity : 0<(p:ℝ))]
    rw [hu,hw,sum_insert hout,Real.exp_add]
    change |F t+correction p*(F u-F w)-v t| ≤ _
    rw [show F t+correction p*(F u-F w)-v t = (F t-v t)+correction p*(F u-F w) by ring]
    have hx : |correction p*(F u-F w)| ≤ correction p*(2*E+Real.log p) := by
      rw [abs_mul,abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hdiff hc
    apply (abs_add_le _ _).trans
    apply (add_le_add (herr t) hx).trans
    apply hcombine.trans_eq
    dsimp [E]; ring

theorem selberg_mertens {P : ℕ} (hp : 0<P) {y : ℝ} (hy : 1≤y) :
    |(∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => Squarefree n ∧ P.Coprime n), (n.totient:ℝ)⁻¹) -
      residueDensity P*Real.log y| ≤ (2+Real.log P)*Real.exp 4 := by
  classical
  let S := goodPrimes P ⌊y⌋₊
  have hS : ∀ l∈S, l.Prime ∧ P.Coprime l := fun _ hl => (mem_filter.mp hl).2
  have h0 : 0 < y := by linarith
  have hh := corrected_error hp S hS (Real.log y)
  rw [Real.exp_log h0,max_eq_left (Real.log_nonneg hy)] at hh
  have he : cutMass (partialWeight P S) y =
      ∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => Squarefree n ∧ P.Coprime n), (n.totient:ℝ)⁻¹ := by
    rw [cutMass,Finset.sum_filter]
    exact sum_congr rfl fun n hn => final_weight (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (cost_sum S fun p h => (hS p h).1))
    (by linarith [Real.log_nonneg (by exact_mod_cast hp : (1:ℝ)≤P)]))

end Erdos287GapTheory.AffineSieve
