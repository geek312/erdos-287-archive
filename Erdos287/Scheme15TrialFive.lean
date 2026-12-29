import Erdos287.Scheme13ClosedGRHFar
import Erdos287.Scheme15TrialMoment
import Erdos287.Scheme15TrialPopularity

/-! A quantitative five-row trial. Retain the actual Selberg square
and the principal mass scale throughout the window estimates. -/
namespace Erdos287.Scheme15Trial
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme5 Scheme9Isolation Scheme11Grouped Scheme11GroupLimits Scheme12Relative
open Scheme12ExplicitFar Scheme12FarAssembly Scheme12FarCDF
open Scheme13Frame Scheme13Growth Scheme13BoxLaw Scheme13Normalizers Scheme13BasicRows
open Scheme13Bill Scheme13Truncation Scheme13FarPresieve Scheme13System
open Scheme13SiteBounds Scheme13SparseLayouts Scheme13Dimensions
open scoped Classical
open Scheme13FarWindow
noncomputable section
set_option maxHeartbeats 2500000

variable {C h W : ℝ} {n k d J N x₀ : ℕ} {F : Layout d n}

theorem five_window (g : GRHPrimeDiscrepancyBound C x₀) (hm : log (C+1) ≤ log N/1000)
    (ho : x₀ ≤ N) (hf : Scheme13SparseLayouts.Good F)
    (hk : Fintype.card (GridIndex n) = k+2) (hw : J ≠ 0)
    (s : System (slopes F) (modRad J (Fintype.card (GridIndex n))))
    (f : Frame (Fintype.card (GridIndex n)) (modRad J (Fintype.card (GridIndex n))) N h W) :
    Good 1 (slopes F) N := by
  let K := Fintype.card (GridIndex n)
  let P := modRad J K
  let A := first P N h W
  let B := second P N h W
  let M := spanLen N (lengthEnd N)
  let X := log N
  let G := sieveMass P (radius N)
  let L := (P.totient:ℝ)/P * X
  let p := A^2/(B*L)
  let H := unitMass K P N h W
  let D₀ := d₀ (GridIndex n) P N h W
  let D₁ := fun (a : Fin 5) (i : Fin n) => d₁ P N h W (a,i)
  let D₂ := d₂ k P N h W
  let w := wgt (slopes F) P N h W
  have b : 0 < B := f.second_pos
  have a : 0 < A := f.first_pos
  have m : 0 < M := lt_of_lt_of_le (div_pos (zero_lt_one.trans f.hn) (by norm_num))
    (length_props N).2.2
  have he : H = M * B^(k+2)/P := by
    change M * B^(Fintype.card (GridIndex n))/P = _
    rw [hk]
  have e : 0 < X := log_pos f.hn
  have r : 0 < (P:ℝ) := Nat.cast_pos.mpr f.pos
  have t : 0 < (P.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr f.pos)
  have u : 0 < G := Scheme11SelbergAux.mass_pos P (cuts f.hn).2.2.1
  have conv (q : ℝ) := principal_conversion k M D₀ q D₂ a b r t u e
  have z : K-1 = k+1 := by unfold K; omega
  have zk : K = k+2 := hk
  obtain ⟨b₀,b₁⟩ := easy_forms hw f s
  change (1-ε)*B^K ≤ D₀ ∧ D₀ ≤ (1+ε)*B^K at b₀
  change ∀ i : GridIndex n, (1-ε)*(B^(K-1)*A^2) ≤ d₁ P N h W i at b₁
  rw [zk] at b₀
  rw [z] at b₁
  obtain ⟨x₁,x₂,mean⟩ := f.score
  have co : (Fintype.card (GridIndex n):ℝ) = 5*(n:ℝ) := by rw [card_grid]; push_cast; rfl
  rw [co] at mean
  have est : Estimates (slopes F) (sampleWindow N) w H X p (G/L) (9/20) (1/50) (868*log 2) (B^(k+2)) (B^(k+1)*A^2)
      (B^k*A^4/G) D₀ D₁ (fun _ _ _ => D₂) := by
    refine ⟨?_,e,x₁,x₂,by norm_num,by norm_num,le_rfl,le_rfl,ratio_floor f,mean,
      (conv 0).1,b₀,fun a i => b₁ (a,i),fun _ _ _ _ => hard_form hw hk f s,?_,?_,?_⟩
    · rw [he]; positivity
    · rw [he,(conv 0).2.1,← he]
      exact mass_sum f s g hm
    · intro a i
      simp_rw [hit_prime]
      rw [he,(conv (D₁ a i)).2.2.1,← he]
      exact single_sum f s g hm ho (a,i) (slope_log F hf _)
    · intro a i j ne
      simp_rw [hit_prime]
      rw [he,(conv 0).2.2.2,← he]
      exact pair_sum hk f s g hm ho (show (a,i) ≠ (a,j) by simp [ne]) (slope_log F hf _)
  have lower := (mass_margin est.scale est.ref_pos.1 est.mass_model.1
    est.mass_model.2 est.mass_error).2.1
  have coK : K = 5*n := card_grid n
  have cap : (K:ℝ) ≤ dy 5000 := f.shape.ku.trans (dy_mono (by decide))
  have er : err P N ≤ 1/2 := (err_bound f.pos f.pre f.onset).trans
    (one_div_le_one_div_of_le (by norm_num) ((by norm_num [dy] : 2 ≤ dy 1).trans
      (dy_mono (by decide : 1 ≤ 5890))))
  have high : (N:ℝ) * (∑ n ∈ sampleWindow N, w n ^ 2) ≤
      ratioCost K * (∑ n ∈ sampleWindow N, w n)^2 * Scheme14.loss N^(17*K) :=
    effective_ratio (δ:=1/50) (h:=h) (W:=W) s rfl f.pos
      (f.pre.trans (dy_mono (by decide))) cap f.hn
      ((one_div_le_one_div_of_le (dy_pos _) (dy_mono (by decide))).trans f.shape.small)
      (scalar f.shape f.moments).2.1 er (by norm_num) (by norm_num) lower
  have kp : 0 < K := f.shape.kp
  rw [coK] at cap high kp
  exact popular (by decide) (by decide) kp cap (zero_lt_one.trans f.hn) (by norm_num)
    (by norm_num [Margin]) (fun _ _ => common_nonneg _ _ _ _ _) (controlled_five est) high

theorem five_window_of_grh (g : GRHPrimeDiscrepancyBound C x₀) (hm : log (C+1) ≤ log N/1000)
    (ho : x₀ ≤ N) (hf : Scheme13SparseLayouts.Good F) (hn : n = 2^870) (hx : dy 39999 ≤ log N) :
    Good 1 (slopes F) N := by
  obtain ⟨J,hJ,sys,pre⟩ := small_system hn hf
  let K := Fintype.card (GridIndex n)
  have eq : K = 5*n := card_grid n
  have h : (K:ℝ) = 5*dy 870 := by
    rw [eq,hn,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    rfl
  have k := shape h
  have l : 2 ≤ K := by
    have nn : 0 < n := by rw [hn]; exact pow_pos (by decide) _
    omega
  rw [← eq] at pre sys
  refine five_window (k:=K-2) (h:=scale K) (W:=span K) g hm ho hf
    (Nat.sub_add_cancel l).symm hJ.ne' sys
    ⟨k,Nat.cast_nonneg _,hx,sys.pos,pre,?_⟩
  exact fun p hp hd => prime_dvd_preMod hp hJ.ne' (Or.inr hd)

theorem five {d n : ℕ} {F : Layout d n} (hf : Scheme13SparseLayouts.Good F)
    (hn : n = 2^870) (grh : Scheme9Isolation.GRHPrimeDiscrepancyBound 1 (10^10))
    {N : ℕ} (hN : tower 40000 ≤ N) : Good 1 (slopes F) N :=
  five_window_of_grh grh
    (Scheme13ClosedGRHFar.allowance le_rfl Scheme13ClosedGRHFar.constant_one hN)
    (Scheme13ClosedGRHFar.onset_ten.trans hN) hf hn (log_onset hN)

end
end Erdos287.Scheme15Trial
