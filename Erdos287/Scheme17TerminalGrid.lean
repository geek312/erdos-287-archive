import Erdos287.Scheme17TerminalCore

/-! Row choices and a scaled correction grid. -/
namespace Erdos287.Scheme17Terminal
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
noncomputable section
set_option maxHeartbeats 1500000

open Scheme14Completion
open scoped Classical
open private sum_recip_Ioc_lt_log from Erdos287.Scheme11Loss
variable {M d N C : ℕ}

theorem short_mass {M₀ : ℕ} (b : Base M) (cp : 0 < C) (size : M ≤ C*(terminal M₀ d M).card) :
    1/(C:ℝ) ≤ (mass (terminal M₀ d M):ℝ) ∧ mass (terminal M₀ d M) < 1 := by
  have m := b.1
  have p : 0 < M := by omega
  have w : terminal M₀ d M ⊆ Ioc (M/2) M := by
    intro n hn
    obtain ⟨r,l,_⟩ := mem_filter.mp hn
    have h := mem_range.mp r
    have := l.1
    exact mem_Ioc.mpr (by omega)
  have hi : (mass (terminal M₀ d M):ℝ) < 1 := by
    rw [cast_mass]
    refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg w (by intros;positivity))
      ((sum_recip_Ioc_lt_log (by omega) (by omega)).trans ?_)
    have g : 2*M ≤ 5*(M/2) := by omega
    have gg : 2*(M:ℝ) ≤ 5*↑(M/2) := by exact_mod_cast g
    have pp : 0 < ((M/2:ℕ):ℝ) := by exact_mod_cast (show 0<M/2 by omega)
    apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
    rw [div_lt_iff₀ pp]
    nlinarith only [gg,mul_lt_mul_of_pos_right exp_one_gt_d9 pp]
  refine ⟨?_,by exact_mod_cast hi⟩
  rw [cast_mass]
  calc
    _ ≤ ∑ _n ∈ terminal M₀ d M, (1:ℝ)/M := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀
        (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast size
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      have d := mem_Ioc.mp (w hn)
      have pp : 0 < n := by omega
      exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr d.2)

theorem short_exact :
    ∀ᶠ M : ℕ in atTop, ∀ d N, Scale M d N →
      ∀ ξ : ℚ, ξ.den ∣ Nat.lcmUpto (cut N) → κ N ≤ (ξ:ℝ) → (ξ:ℝ) ≤ 8*κ N →
      ∃ S ⊆ terminal M d N, mass S = ξ := by
  obtain ⟨C,cp,h⟩ := terminal_count
  filter_upwards [on_scales base,on_scales (rates cp),h,term_sep] with M bm rpm ok sp
  intro d N sc ξ dv xl xh
  have b := bm d N sc
  have rt := rpm d N sc
  obtain ⟨pl,ph⟩ := short_mass b cp (ok d N sc)
  obtain ⟨lo,hi,ρ,rp,ru,rare,mean,tail⟩ := rt.2 _ _ pl ph xl xh
  have wp : 0 < (N:ℝ) := Nat.cast_pos.mpr sc.pos
  have card : ((terminal M d N).card:ℝ) ≤ N := by
    have s : terminal M d N ⊆ range N := filter_subset _ _
    exact Nat.cast_le.mpr ((card_le_card s).trans_eq (card_range _))
  have hl (n : ℕ) (hn : n ∈ terminal M d N) : (N:ℝ)/2 ≤ n := by
    have t : 7002*(N:ℝ) < 10000*n := by exact_mod_cast (mem_filter.mp hn).2.1.1
    linarith
  let _ : NeZero (Nat.lcmUpto (cut N)) := ⟨Nat.lcmUpto_ne_zero _⟩
  obtain ⟨_,T,hT,eq⟩ := exact_completion_of_fourier_separation wp rt.1 rp ru rare card hl
    (fun n hn => (mem_filter.mp hn).2.2.1) (by simpa only [mass,one_div] using ph)
    lo hi ((grid (Nat.lcmUpto_pos _)).mp dv) mean (show (0:ℝ)<1 by norm_num)
    (fun h x y z => by rw [one_mul];exact sp d N sc h x y z) tail
  exact ⟨T,hT,by simpa only [mass,one_div] using eq⟩

theorem scaled_exact :
    ∀ᶠ M : ℕ in atTop, ∀ d N, Scale M d N →
      ∀ q : ℚ, q.den ∣ Nat.lcmUpto (cut N) → κ N ≤ (d:ℝ)*q → (d:ℝ)*q ≤ 8*κ N →
      ∃ S ⊆ sites d (terminal M d N), mass S = q := by
  filter_upwards [short_exact] with M small
  intro d N sc q den lo hi
  have dp : 0<d := (Nat.zero_le _).trans_lt sc.low
  have v : ((d:ℚ)*q).den ∣ Nat.lcmUpto (cut N) := by
    obtain ⟨n,e⟩ := (grid (Nat.lcmUpto_pos _)).mp den
    apply (grid (Nat.lcmUpto_pos _)).mpr
    exact ⟨(d:ℤ)*n, by rw [mul_left_comm,e,Int.cast_mul,Int.cast_natCast]⟩
  obtain ⟨T,t,eq⟩ := small d N sc _ v (by simpa using lo) (by simpa using hi)
  refine ⟨sites d T,sites_mono _ t,?_⟩
  have inj : Function.Injective (fun j : ℕ => d*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left dp h
  have e : mass (sites d T) = (d:ℚ)⁻¹ * mass T := by
    rw [mass,mass,sites,sum_image inj.injOn,Finset.mul_sum]
    exact sum_congr rfl (by intro j _; rw [Nat.cast_mul,mul_inv])
  rw [e,eq,inv_mul_cancel_left₀ (by positivity)]

end
end Erdos287.Scheme17Terminal
