import Erdos287.Scheme11PrimeHoles
import Erdos287.Scheme9PropagationPaths

/-! Removing the listed prime multiples leaves a common set of omissions
for every exceptional representation with the specified maximum. -/
namespace Erdos287.Scheme11Pruned
open Finset Filter Real Scheme9Paths
open scoped Topology

private def excluded (M T : ℕ) :=
  (entropyList M (3*T) ×ˢ Icc 1 (3*T)).image (fun z => z.2*z.1)

private theorem excluded_size {M T : ℕ} (ht : (3*T)^2 < M)
    (hc : (entropyList M (3*T)).card^4 ≤ M)
    (hl : log (M:ℝ) ^ 4 ≤ M) (hp : 0 < log (M:ℝ)) :
    ((excluded M T).card:ℝ)*log M ≤ M := by
  let c := (entropyList M (3*T)).card
  have hb : (excluded M T).card ≤ c * (3*T) := by
    unfold excluded
    exact card_image_le.trans (by rw [card_product,Nat.card_Icc]; simp [c])
  have hu : ((3*T:ℕ):ℝ)^2 ≤ M := by exact_mod_cast ht.le
  have hv : (c:ℝ)^4 ≤ M := by exact_mod_cast hc
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  calc
    _ ≤ ((c:ℝ)*((3*T:ℕ):ℝ)*log M)^4 := by
      have hbr : ((excluded M T).card:ℝ) ≤ (c:ℝ)*((3*T:ℕ):ℝ) := by exact_mod_cast hb
      gcongr
    _ = (c:ℝ)^4 * (((3*T:ℕ):ℝ)^2)^2 * log M ^ 4 := by ring
    _ ≤ (M:ℝ) * (M:ℝ)^2 * M := by gcongr
    _ = (M:ℝ)^4 := by ring

private theorem forced_list {A : Finset ℕ} {M T n p : ℕ} (ha : IsExceptionalSet A)
    (hm : A.max' ha.nonempty = M) (ht : (3*T)^2 < M) (tp : 0 < T)
    (hn : n ∈ A) (hp : p.Prime) (hd : p ∣ n) (hl : 9*M < 20*T*p) :
    n ∈ excluded M T := by
  have b (a : ℕ) (h : a ∈ A) : 0 < a ∧ a ≤ M :=
    ⟨lt_of_lt_of_le (by decide : 0 < 2) (ha.two_le a h), (A.le_max' a h).trans_eq hm⟩
  have t : 0 < 3*T := by positivity
  have hmp : M < p*(3*T) := by nlinarith only [hl,Nat.zero_le M]
  have lp : M/(3*T) < p := (Nat.div_lt_iff_lt_mul t).mpr hmp
  have he := entropy_of_hit b ha.sum_inv_eq_one t ht hp lp hn hd
  have jlo : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd (b n hn).1 hd) hp.pos
  have jhi : n/p < 3*T := by
    rw [Nat.div_lt_iff_lt_mul hp.pos,mul_comm]
    exact (b n hn).2.trans_lt hmp
  exact mem_image.mpr ⟨(p,n/p),mem_product.mpr ⟨he,mem_Icc.mpr ⟨jlo,jhi.le⟩⟩,
    Nat.div_mul_cancel hd⟩

/-- The bound is uniform over the cutoffs satisfying the four displayed
tests. The same set H works for all representations of maximum M. -/
theorem pruned_omissions : ∃ N₀ : ℕ, ∀ᶠ M : ℕ in atTop, ∀ T : ℕ,
    (3*T)^2 < M → log (M:ℝ) ≤ T → N₀*T ≤ M → (entropyList M (3*T)).card^4 ≤ M →
    ∃ H : Finset ℕ, (∀ n ∈ H, 9*M < 20*n ∧ n ≤ M) ∧
      (53:ℝ)/100*M*(log (log M)/log M) ≤ (H.card:ℝ) ∧
      ∀ (A : Finset ℕ) (ha : IsExceptionalSet A), A.max' ha.nonempty = M → Disjoint H A := by
  obtain ⟨N₀,hu⟩ := Scheme11PrimeHoles.many_holes
  refine ⟨N₀,?_⟩
  have mt : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lt := tendsto_log_atTop.comp mt
  have ll := tendsto_log_atTop.comp lt
  have q : Tendsto (fun n : ℕ => log (n:ℝ)^4 / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp mt
  filter_upwards [eventually_gt_atTop 0,lt.eventually_gt_atTop 0,ll.eventually_ge_atTop 1000,
    q.eventually_lt_const zero_lt_one] with M hm hl hy hs
  change 0 < log (M:ℝ) at hl
  change 1000 ≤ log (log (M:ℝ)) at hy
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hs' : log (M:ℝ)^4 ≤ M := by
    simpa only [one_mul] using ((div_lt_iff₀ hm').mp hs).le
  intro T ht hℓ hN hc
  have tp : 0 < T := by exact_mod_cast hl.trans_le hℓ
  have hts : 3*T^2 ≤ M := by nlinarith only [ht,Nat.zero_le (T^2)]
  obtain ⟨D,hD,htotal⟩ := hu M T tp hN hts
  refine ⟨D \ excluded M T,?_,?_,?_⟩
  · intro n hn
    obtain ⟨ha,hb,_⟩ := hD n (mem_sdiff.mp hn).1
    exact ⟨ha,hb⟩
  · have hd := excluded_size ht hc hs' hl
    have hcard : D.card ≤ (D \ excluded M T).card + (excluded M T).card := by
      have eq := card_sdiff_add_card_inter D (excluded M T)
      have small := card_le_card (inter_subset_right (s₁ := D) (s₂ := excluded M T))
      omega
    have hcr : (D.card:ℝ) ≤ ((D \ excluded M T).card:ℝ) + (excluded M T).card :=
      by exact_mod_cast hcard
    have H := mul_le_mul_of_nonneg_right hcr hl.le
    have hlog : log (log M) ≤ log (T+1:ℝ) := log_le_log hl (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hlog hm'.le
    have h2 := mul_le_mul_of_nonneg_left hy hm'.le
    rw [← mul_div_assoc,div_le_iff₀ hl]
    linarith only [htotal,H,hd,h1,h2,hm']
  · intro A ha hmax
    refine disjoint_left.mpr ?_
    intro n hn hna
    obtain ⟨hnd,hout⟩ := mem_sdiff.mp hn
    obtain ⟨_,_,p,hp,hd,hp'⟩ := hD n hnd
    exact hout (forced_list ha hmax ht tp hna hp hd hp')

end Erdos287.Scheme11Pruned

