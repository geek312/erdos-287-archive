import Erdos287.Scheme17ThirteenAnalytic
import Erdos287.Scheme17ThirteenMoment
import Erdos287.Scheme17ThirteenPopularity

/-! A quantitative thirteen-row trial. Retain the actual Selberg square
and the principal mass scale throughout the window estimates. -/
namespace Erdos287.Scheme17ThirteenTrial
open Scheme15Trial Scheme17ThirteenSupply
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme5 Scheme9Isolation Scheme11Grouped Scheme11GroupLimits Scheme12Relative
open Scheme12ExplicitFar Scheme17ThirteenFarCDF
open Scheme17ThirteenFrame Scheme17ThirteenGrowth Scheme17ThirteenBoxLaw Scheme17ThirteenNormalizers Scheme13BasicRows
open Scheme17ThirteenBill Scheme17ThirteenTruncation Scheme17ThirteenFarPresieve Scheme13System
open Scheme17ThirteenSiteBounds Scheme13SparseLayouts Scheme17ThirteenDimensions
open scoped Classical

open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
open Scheme17ThirteenAnalytic
noncomputable section
set_option maxHeartbeats 2500000

variable {C h W : ℝ} {R n k J N x₀ : ℕ} {U : Fin R × Fin n → ℕ}

theorem thirteen_window (g : GRHPrimeDiscrepancyBound C x₀) (hm : log (C+1) ≤ log N/10000000)
    (ho : x₀ ≤ N) (hf : ∀ z, log (U z) ≤ dy 58001)
    (hk : Fintype.card (GridIndex R n) = k+2) (hw : J ≠ 0)
    (s : System U (modRad J (Fintype.card (GridIndex R n))))
    (f : Frame (Fintype.card (GridIndex R n)) (modRad J (Fintype.card (GridIndex R n))) N h W) :
    ∀ d : ℕ, 0 < d → 2*d ≤ R → Margin R d (76786/1000) (4163972/1000000) → Good d U N := by
  let K := Fintype.card (GridIndex R n)
  let P := modRad J K
  let A := first P N h W
  let B := second P N h W
  let M := spanLen N (lengthEnd N)
  let X := log N
  let G := sieveMass P (radius N)
  let L := (P.totient:ℝ)/P * X
  let p := A^2/(B*L)
  let H := unitMass K P N h W
  let D₀ := d₀ (GridIndex R n) P N h W
  let D₁ := fun (a : Fin R) (i : Fin n) => d₁ P N h W (a,i)
  let D₂ := d₂ k P N h W
  let w := wgt U P N h W
  have b : 0 < B := f.second_pos
  have a : 0 < A := f.first_pos
  have m : 0 < M := lt_of_lt_of_le (div_pos (zero_lt_one.trans f.hn) (by norm_num))
    (length_props N).2.2
  have he : H = M * B^(k+2)/P := by
    change M * B^(Fintype.card (GridIndex R n))/P = _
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
  change ∀ i : GridIndex R n, (1-ε)*(B^(K-1)*A^2) ≤ d₁ P N h W i at b₁
  rw [zk] at b₀
  rw [z] at b₁
  obtain ⟨x₁,x₂,mean⟩ := f.score
  have co : (Fintype.card (GridIndex R n):ℝ) = (R:ℝ)*(n:ℝ) := by rw [card_grid,Nat.cast_mul]
  rw [co] at mean
  have est : BoxEstimates U (sampleWindow N) w H X p (G/L) (B^(k+2)) (B^(k+1)*A^2)
      (B^k*A^4/G) D₀ D₁ (fun _ _ _ => D₂) := by
    refine ⟨?_,e,x₁,x₂,ratio_floor f,mean,
      (conv 0).1,b₀,fun a i => b₁ (a,i),fun _ _ _ _ => hard_form hw hk f s,?_,?_,?_⟩
    · rw [he]; positivity
    · rw [he,(conv 0).2.1,← he]
      exact mass_sum f s g hm
    · intro a i
      simp_rw [hit_prime]
      rw [he,(conv (D₁ a i)).2.2.1,← he]
      exact single_sum f s g hm ho (a,i) (hf _)
    · intro a i j ne
      simp_rw [hit_prime]
      rw [he,(conv 0).2.2.2,← he]
      exact pair_sum hk f s g hm ho (show (a,i) ≠ (a,j) by simp [ne]) (hf _)
  have lower := (mass_margin est.scale est.ref_pos.1 est.mass_model.1
    est.mass_model.2 est.mass_error).2.1
  have coK : K = R*n := card_grid n
  have cap : (K:ℝ) ≤ dy 12000 := f.shape.ku.trans (dy_mono (by decide))
  have er : err P N ≤ 1/2 := (err_bound f.pos f.pre f.onset).trans
    (one_div_le_one_div_of_le (by norm_num) ((by norm_num [dy] : 2 ≤ dy 1).trans
      (dy_mono (by decide : 1 ≤ 23524))))
  have high : (N:ℝ) * (∑ n ∈ sampleWindow N, w n ^ 2) ≤
      Scheme17ThirteenSupply.ratioCost K * (∑ n ∈ sampleWindow N, w n)^2 * Scheme14.loss N^(17*K) :=
    effective_ratio (δ:=9799/1000000) (h:=h) (W:=W) s rfl f.pos
      (f.pre.trans (dy_mono (by decide))) cap f.hn
      ((one_div_le_one_div_of_le (dy_pos _) (dy_mono (by decide))).trans f.shape.small)
      (scalar f.shape f.moments).2.1 er (by norm_num) (by norm_num) lower
  have kp : 0 < K := f.shape.kp
  rw [coK] at cap high kp
  intro d hd hg ha
  exact popular_thirteen hd hg kp cap (zero_lt_one.trans f.hn) (by norm_num)
    ha (fun _ _ => common_nonneg _ _ _ _ _) (box_control est) high

theorem thirteen_box (g : GRHPrimeDiscrepancyBound C x₀) {B : ℕ}
    (hk : 2 ≤ R*n) (sh : Shape (R*n) h W) (hx : dy 299999 ≤ log N)
    (hm : log (C+1) ≤ log N/10000000) (ho : x₀ ≤ N)
    (hu : 4 ≤ B) (hub : B ≤ tower 58000)
    (hpos : ∀ z, 0 < U z) (hinj : Function.Injective U)
    (hbound : ∀ z, U z ≤ B) :
    ∀ d : ℕ, 0 < d → 2*d ≤ R → Margin R d (76786/1000) (4163972/1000000) → Good d U N := by
  let K := Fintype.card (GridIndex R n)
  have k : Shape K h W := by rw [show K = R*n from card_grid n]; exact sh
  have l : 2 ≤ K := by rw [show K = R*n from card_grid n]; exact hk
  have hf (z) : log (U z) ≤ dy 58001 :=
    (tower_log_le (hpos z) ((hbound z).trans hub)).trans (dy_mono (by decide))
  have pos : 0 < B := lt_of_lt_of_le (by decide) hu
  obtain ⟨J,hJ,sys,size⟩ := presieve_size hpos hinj (pow_pos pos 2)
    (fun z => (hbound z).trans (Nat.le_self_pow (by decide) _)) (precut K+1)
  have pre := premod_log sys.pos hu hub k.ku size
  have f : Frame K (modRad J K) N h W :=
    ⟨k,Nat.cast_nonneg _,hx,sys.pos,pre,fun p hp hd =>
      prime_dvd_preMod hp hJ.ne' (Or.inr hd)⟩
  exact thirteen_window
    (k:=K-2) g hm ho hf (Nat.sub_add_cancel l).symm hJ.ne' sys f

/-- Controlled moments for any bounded grid with a certified numerical shape. -/
theorem thirteen_shape (g : GRHPrimeDiscrepancyBound 1 (10^10))
    (hk : 2 ≤ R*n) (sh : Shape (R*n) h W) (hn : tower 300000 ≤ N)
    (hpos : ∀ z, 0 < U z) (hinj : Function.Injective U)
    (hbound : ∀ z, U z ≤ tower 58000) :
    ∀ d : ℕ, 0 < d → 2*d ≤ R → Margin R d (76786/1000) (4163972/1000000) → Good d U N := by
  have hx : dy 299999 ≤ log N := log_onset_general (h:=299999)
    (Eq.mp (congrArg (fun i => tower i ≤ N) (show 300000 = 299999+1 by decide)) hn)
  have hm : log ((1:ℝ)+1) ≤ log N/10000000 := by
    refine (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1+1)).trans ?_
    linarith only [million hx]
  have ho : 10^10 ≤ N := (Scheme13ClosedGRHFar.onset_general (by decide : 6 ≤ 300000)).trans hn
  have hu : 4 ≤ tower 58000 := (by decide : 4 ≤ tower 1).trans
    (Scheme13ClosedGRHFar.tower_mono (by decide))
  exact thirteen_box g hk sh hx hm ho hu le_rfl hpos hinj hbound

/-- Controlled moments for any bounded grid with the specified total dimension. -/
theorem thirteen_control (g : GRHPrimeDiscrepancyBound 1 (10^10))
    (hk : R*n = 13*2^11308) (hn : tower 300000 ≤ N)
    (hpos : ∀ z, 0 < U z) (hinj : Function.Injective U)
    (hbound : ∀ z, U z ≤ tower 58000) :
    ∀ d : ℕ, 0 < d → 2*d ≤ R → Margin R d (76786/1000) (4163972/1000000) → Good d U N := by
  have h : ((R*n:ℕ):ℝ) = 13*dy 11308 := by
    rw [hk,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    rfl
  have l : 2 ≤ R*n := by
    rw [hk]
    exact (by decide : 2 ≤ 13).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  exact thirteen_shape g l (shape h) hn hpos hinj hbound

theorem thirteen (g : GRHPrimeDiscrepancyBound 1 (10^10)) {m N : ℕ}
    (hm : m = 2^11308) (hn : tower 300000 ≤ N)
    {A : Fin 13 × Fin m → ℕ} (hpos : ∀ z, 0 < A z)
    (hinj : Function.Injective A) (hbound : ∀ z, A z ≤ tower 58000) :
    Good 3 A N :=
  thirteen_control g (congrArg (13*·) hm) hn hpos hinj hbound 3
    (by decide) (by decide) (by norm_num [Margin])

end
end Erdos287.Scheme17ThirteenTrial
