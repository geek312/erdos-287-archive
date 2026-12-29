import verification.Scheme13RationalShift
import verification.Scheme13LogLimit

/-! Conditional centering of the large-modulus sum. No absolute values
are inserted in the part left for dispersion. Only its correction is
charged to Bombieri–Vinogradov at the small background modulus. -/
namespace Erdos287.Scheme13CenteredRows
open Finset Real Filter Erdos287GapTheory.AffineSieve LocalModel
open Scheme10Far Scheme11Grouped Scheme13Strip Scheme13SignedRows Scheme13Packets
open Scheme13Endpoint
open Scheme13LogRows (Controlled paid)
open Scheme13RationalShift (centered conditional_center)
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A d e : ι → ℕ}
  {P T K t x : ℕ} {i j : ι} {R : RosserCut} {l : (ι → ℕ) → ℝ}

def selected (A d e : ι → ℕ) (i : ι) (P x t : ℕ) :=
  allowed d e P t ∧ ¬paid A d e i P x t

def direct (A : ι → ℕ) (i j : ι) (P x : ℕ) (d e : ι → ℕ) (t : ℕ) :=
  if selected A d e i P x t then centered A d e i j P x t else 0

def endpoint (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K x : ℕ) :=
  pairRows l i j P T R K (direct A i j P x)

def correction (A d e : ι → ℕ) (i : ι) (P x : ℕ) (R : RosserCut) (K : ℕ) :=
  ∑ t ∈ Icc 1 ⌊R.D⌋₊, if selected A d e i P x t then aggregate R K t / t.totient else 0

def batch (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K x : ℕ) : Batch (DivisorPair ι) where
  rows := (marked T P i j ×ˢ marked T P i j).filter fun v => compatible (lcms v.1 v.2)
  base := A i * P
  part := jointMod
  residue v := res A v.1 v.2 i j P 1
  x := x
  weight v := l v.1 * l v.2 * correction A v.1 v.2 i P x R K

set_option maxHeartbeats 1000000 in
theorem decomposition (s : System A P) (ne : i ≠ j)
    (l : (ι → ℕ) → ℝ) (T : ℕ) (R : RosserCut) (K x : ℕ) :
    Scheme13LogRows.cell true A l i j P T R K x - endpoint A l i j P T R K x =
      signed (batch A l i j P T R K x) := by
  unfold Scheme13LogRows.cell endpoint pairRows rows signed
  dsimp only [batch]
  rw [Finset.sum_filter,sum_product]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  by_cases cp : compatible (lcms d e)
  · rw [if_pos cp]
    unfold correction
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun t ht => ?_
    have h : Scheme13LogRows.slice true A i j P x d e t =
        if selected A d e i P x t then error x (A i*modulus d e P t) (res A d e i j P t)
        else 0 := by
          by_cases h : selected A d e i P x t
          · obtain ⟨a,b⟩ := h
            simp [Scheme13LogRows.slice,selected,a,b]
          · rw [if_neg h]; unfold selected at h; simp [Scheme13LogRows.slice,h]
    rw [h,direct]
    by_cases z : selected A d e i P x t
    · simp only [if_pos z]
      rw [conditional_center s ne hd he (mem_Icc.mp ht).1 z.1]
      simp only [modulus,mul_one,Nat.mul_assoc]
      ring
    · simp only [if_neg z,mul_zero,zero_mul,sub_self]
  · rw [if_neg cp]
    refine sum_eq_zero fun t _ => ?_
    simp [direct,selected,Scheme13LogRows.slice,allowed,cp]

omit [DecidableEq ι] in
theorem correction_bound (A d e : ι → ℕ) (i : ι) (P K : ℕ) (hx : 2 < x)
    (hl : ⌊R.D⌋₊ ≤ x) :
    |correction A d e i P x R K| ≤ 4*(log x)^2 := by
  have H := Scheme13LogBV.log_one hx
  have hn : (0:ℝ) ≤ harmonic x := (Real.log_nonneg (show 1≤((x+1:ℕ):ℝ)
      by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) x])).trans (log_add_one_le_harmonic x)
  have hu : (harmonic x : ℝ) ≤ 2*log x := (harmonic_le_one_add_log x).trans (by linarith)
  unfold correction
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ t ∈ Icc 1 ⌊R.D⌋₊, (1:ℝ)/t.totient := by
      refine sum_le_sum fun t _ => ?_
      split
      · rw [abs_div]; simp only [Nat.abs_cast]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [recover]
        exact Scheme12ContractedRosser.coeff_bound _ (fun p =>
          ⟨(Scheme12WellFactorableCollapse.retain_bounds K p).1.le,
            (Scheme12WellFactorableCollapse.retain_bounds K p).2⟩) _
      · rw [abs_zero]; positivity
    _ ≤ ∑ t ∈ Icc 1 x, (1:ℝ)/t.totient :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hl) (fun _ _ _ => by positivity)
    _ ≤ _ := (OAI.LargePrimeGaps.sum_totient_reciprocal_le x).trans
      ((pow_le_pow_left₀ hn hu 2).trans_eq (by ring))

def scale (B : ℝ) (x : ℕ) := B^2 * (4*(log x)^2)

set_option maxHeartbeats 1300000 in
theorem bounded {B : ℝ} {a : ℕ} (s : System A P) (ne : i ≠ j) (hx : 2 < x)
    (hb : 0 ≤ B) (hl : ∀ d ∈ marked T P i j, |l d| ≤ B) (R : RosserCut) (K : ℕ)
    (hr : ⌊R.D⌋₊ ≤ x)
    (hcut : A i*P*T^2 ≤ Scheme13LogBV.cut (Scheme13LogBV.exponent (3*Fintype.card ι) a) x) :
    Controlled (3*Fintype.card ι) a (scale B x) (batch A l i j P T R K x) := by
  let _ : Nonempty ι := ⟨i⟩
  have hz : 0 ≤ scale B x := by unfold scale; positivity
  refine ⟨hx,Nat.mul_pos (s.slope _) s.pos,hz,?_,?_⟩
  · rintro ⟨d,e⟩ h
    simp only [batch,mem_filter,mem_product] at h
    obtain ⟨⟨hd,he⟩,hc⟩ := h
    have ok : allowed d e P 1 := ⟨hc,Nat.coprime_one_left _,Nat.coprime_one_left _⟩
    have r := match_row s ne hd he one_pos ok
    have u := modulus_specs (v:=(d,e)) (mem_filter.mp hd).1 (mem_filter.mp he).1 hc
    refine ⟨u.1,.inl (.inl ((Nat.mul_le_mul_left _ u.2.1).trans hcut)),?_⟩
    simpa only [batch,modulus,mul_one,Nat.mul_assoc] using And.intro r.1 r.2.1
  · intro q
    let F := batch A l i j P T R K x
    let S := F.rows.filter (fun v => F.part v = q)
    have act (v) (hv : v ∈ S) :
        v.1 ∈ marked T P i j ∧ v.2 ∈ marked T P i j ∧ compatible (lcms v.1 v.2) := by
      obtain ⟨u,c⟩ := mem_filter.mp (mem_filter.mp hv).1
      exact ⟨(mem_product.mp u).1,(mem_product.mp u).2,c⟩
    have mult : (S.card:ℝ) ≤ ((3*Fintype.card ι:ℕ):ℝ)^q.primeFactors.card := by
      have h := modulus_multiplicity (T:=T) (P:=P) S q (fun v hv =>
        ⟨(mem_filter.mp (act v hv).1).1,(mem_filter.mp (act v hv).2.1).1,(act v hv).2.2⟩)
        (fun v hv => (mem_filter.mp hv).2)
      exact_mod_cast h
    refine le_trans (sum_le_card_nsmul _ _ (scale B x) ?_) ?_
    · intro v hv
      have u := act v hv
      simp only [batch,abs_mul,scale]
      exact mul_le_mul ((mul_le_mul (hl _ u.1) (hl _ u.2.1) (abs_nonneg _) hb).trans_eq
        (pow_two B).symm) (correction_bound A v.1 v.2 i P K hx hr) (abs_nonneg _) (sq_nonneg _)
    · rw [nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left mult hz

end
end Erdos287.Scheme13CenteredRows
