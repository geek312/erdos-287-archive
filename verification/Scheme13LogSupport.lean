import verification.Scheme13LogRows
import verification.Scheme13StripSupport

/-! Support of the adaptive signed remainder. The endpoint is the
prime-counting endpoint, not the unscaled starting point N. -/
namespace Erdos287.Scheme13LogSupport
open Finset Real Filter Erdos287GapTheory.AffineSieve LocalModel
open Scheme10Far Scheme11Grouped Scheme12Fibers Scheme13Packets
open Scheme13Limits Scheme13Mertens Scheme13SignedLimit
open Scheme13LogRows (paid slice)
open Scheme13LogBV (exponent)
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A d e : ι → ℕ}
  {P K m t N T x : ℕ} {i j : ι} {b δ θ : ℝ} {R : RosserCut}

lemma raw_ne (h : (piece R K m).val t ≠ 0) : raw R t ≠ 0 := by
  intro z
  apply h
  rw [piece_value,Scheme12ContractedRosser.coeff_retain]
  change (if key R t = m then raw R t * _ else 0) = _
  simp [z]

omit [DecidableEq ι] in
lemma unpaid (h : slice true A i j P x d e t ≠ 0) :
    allowed d e P t ∧ ¬paid A d e i P x t := by
  by_contra no
  apply h
  simp [Scheme13LogRows.slice,no]

theorem smooth (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j)
    (h : (piece (upperCut P N b) K m).val t ≠ 0) (ok : allowed d e P t)
    (hl : T ≤ edge b N) :
    let q := jointMod (d,e)*t
    Squarefree q ∧ q.Coprime P ∧ q.primeFactors ⊆ goodPrimes P (edge b N) := by
  have dd := (mem_filter.mp hd).1
  have ee := (mem_filter.mp he).1
  have data := modulus_specs (v:=(d,e)) dd ee ok.1
  have tm := Scheme13Thinning.monomial_factors
    (P:=P) (X:=edge b N) (R:=upperCut P N b) rfl (raw_ne h)
  refine ⟨(Nat.squarefree_mul ok.2.2.symm).mpr ⟨data.1,tm.1⟩,
    data.2.2.1.mul_left ok.2.1,?_⟩
  intro p hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  rcases pr.dvd_mul.mp dv with u|v
  · obtain ⟨a,_,ha⟩ := (pr.prime.dvd_finsetProd_iff _).mp u
    have good := (lcm_factors dd ee a).2
      (Nat.mem_primeFactors.mpr ⟨pr,ha,(lcm_factors dd ee a).1.ne_zero⟩)
    obtain ⟨small,rest⟩ := mem_filter.mp good
    exact mem_filter.mpr ⟨Icc_subset_Icc_right hl small,rest⟩
  · exact tm.2 (Nat.mem_primeFactors.mpr ⟨pr,v,tm.1.ne_zero⟩)

lemma budget (C : ℝ) (hb : 0 < b) (hg : 2*δ+b < 1) :
    ∀ᶠ N : ℕ in atTop,
    C * (↑(cut δ N):ℝ)^2 * (upperCut P N b).D ≤ N := by
  let g := 1 - (2*δ+b)
  have gp : 0 < g := sub_pos.mpr hg
  have top : Tendsto (fun N : ℕ => (N:ℝ)^g) atTop atTop :=
    (tendsto_rpow_atTop gp).comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop C,eventually_gt_atTop 0,
    (level_top hb).eventually_ge_atTop 2] with N big n hl
  have np : 0 < (N:ℝ) := by exact_mod_cast n
  have le : (↑(cut δ N):ℝ) ≤ (N:ℝ)^δ := Nat.floor_le (Real.rpow_nonneg np.le _)
  have e : (↑(cut δ N):ℝ)^2 ≤ (N:ℝ)^(2*δ) := by
    rw [mul_comm (2:ℝ),show (N:ℝ)^(δ*2)=((N:ℝ)^δ)^2 by
      simpa using Real.rpow_mul_natCast np.le δ 2]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) le 2
  rw [upperCut_level hl,level]
  calc
    _ ≤ (N:ℝ)^g * (N:ℝ)^(2*δ) * (N:ℝ)^b := by gcongr
    _ = _ := by rw [← Real.rpow_add np,← Real.rpow_add np,show g+2*δ+b=1 by unfold g; ring,rpow_one]

theorem term_budget (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j)
    (h : (piece (upperCut P N b) K m).val t ≠ 0) (ok : allowed d e P t)
    (bound : (A i:ℝ)*P*(T:ℝ)^2*(upperCut P N b).D ≤ N) :
    A i * P * (jointMod (d,e)*t) ≤ N := by
  have u := (modulus_specs (v:=(d,e)) (mem_filter.mp hd).1 (mem_filter.mp he).1 ok.1).2.1
  have v := (Scheme13Packets.support (raw_ne h)).2.le
  have w : (A i:ℝ)*P*((jointMod (d,e):ℝ)*t) ≤ N := by
    rw [← mul_assoc]
    refine le_trans ?_ bound
    have j' : (jointMod (d,e):ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast u
    gcongr
  exact_mod_cast w

/-- Every summand surviving the analytic estimates lies in the
following narrow region. All constants are fixed before N increases. -/
theorem surviving (A : ι → ℕ) (i j : ι) (P K : ℕ)
    (hb : 0 < b) (_hd : 0 < δ) (hc : δ ≤ b/3) (hg : 2*δ+b < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℕ, N ≤ x → ∀ m t : ℕ,
    ∀ d ∈ marked (cut δ N) P i j, ∀ e ∈ marked (cut δ N) P i j,
      (piece (upperCut P N b) K m).val t ≠ 0 →
      Scheme13LogRows.slice true A i j P x d e t ≠ 0 →
      let q := jointMod (d,e)*t
      let J := Fintype.card ι
      let D := A i * P
      Squarefree q ∧ q.Coprime P ∧ q.primeFactors ⊆ goodPrimes P (edge b N) ∧
      D*q ≤ N ∧
      Scheme13LogBV.cut (exponent (3*J) (J+1)) x < D*q ∧
      (3:ℝ)^q.primeFactors.card < (log x)^(10*J+1) ∧
      (x:ℝ)^(1/2:ℝ) < (D*q:ℕ) * ((3*J:ℕ):ℝ)^q.primeFactors.card * (log x)^(J+7) := by
  filter_upwards [budget (P:=P) ((A i:ℝ)*P) hb hg,eventually_gt_atTop 2] with
    N hB hn x hx m t d hd' e he hp hs
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have small : cut δ N ≤ edge b N := by
    rw [edge_eq]
    exact Nat.floor_mono (rpow_le_rpow_of_exponent_le hn' hc)
  have ok := unpaid hs
  have z := smooth hd' he hp ok.1 small
  have v := term_budget hd' he hp ok.1 hB
  let _ : Nonempty ι := ⟨i⟩
  have jpos : 0 < Fintype.card ι := Fintype.card_pos
  have u := Scheme13Adaptive.residual (lt_of_lt_of_le hn hx) (by positivity) (v.trans hx) ok.2
  rw [show 3*(3*Fintype.card ι)+(Fintype.card ι+1)=10*Fintype.card ι+1 by omega] at u
  exact ⟨z.1,z.2.1,z.2.2,v,u⟩

omit [DecidableEq ι] in
theorem above (θ : ℝ) (ht : θ < 1/2) (A : ι → ℕ) (i j : ι) :
    ∀ᶠ x : ℕ in atTop, ∀ P t : ℕ, ∀ d e : ι → ℕ,
      Scheme13LogRows.slice true A i j P x d e t ≠ 0 →
      (x:ℝ)^θ < (↑(A i * modulus d e P t):ℝ) := by
  filter_upwards [Scheme13LogBV.outside_above ht (3*Fintype.card ι)
    (Fintype.card ι+1)] with x h P t d e hs
  have v := h (A i*P) (jointMod (d,e)*t) (fun a => (unpaid hs).2 (.inl a))
  simpa only [modulus,Nat.mul_assoc] using v

theorem initial_vanish (A : ι → ℕ) (i j : ι) (P K : ℕ)
    (hb : 0 < b) (hd : 0 < δ) (gap : 2*δ+b/2 < 49/100) :
    ∀ᶠ N in atTop, ∀ x : ℕ, N ≤ x → ∀ t : ℕ, ∀ d ∈ marked (cut δ N) P i j,
    ∀ e ∈ marked (cut δ N) P i j,
      (piece (upperCut P N b) K 1).val t * Scheme13LogRows.slice true A i j P x d e t = 0 := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp (above (49/100) (by norm_num) A i j)
  filter_upwards [Scheme13SupportAudit.initial_vanish A i j P K hb hd gap,
    eventually_ge_atTop z] with N hv hN x h t d h₁ e h₂
  by_cases hs : Scheme13LogRows.slice true A i j P x d e t = 0
  · rw [hs,mul_zero]
  have hh := hz x (hN.trans h) P t d e hs
  have high : ¬Scheme13Strip.low x (A i * modulus d e P t) :=
    not_le.mpr ((Nat.floor_lt (by positivity)).mpr hh)
  have eq : Scheme13LogRows.slice true A i j P x d e t =
      Scheme13Strip.portion true A i j P x d e t := by
    simp [Scheme13LogRows.slice,Scheme13Strip.portion,(unpaid hs).1,(unpaid hs).2,high]
  rw [eq]
  exact hv x h t d h₁ e h₂

end
end Erdos287.Scheme13LogSupport
