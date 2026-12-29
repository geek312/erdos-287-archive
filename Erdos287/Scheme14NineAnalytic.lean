import Erdos287.Scheme14NineABounds

/-! An explicit nine-row pair under the stated progression discrepancy. -/
namespace Erdos287.Scheme14NineAnalytic
open Finset Real Erdos287GapTheory.AffineSieve LocalModel
open Scheme5 Scheme9Isolation Scheme11Grouped Scheme11GroupLimits Scheme12Relative
open Scheme12ExplicitFar Scheme14NineAFarCDF
open Scheme14NineAFrame Scheme14NineAGrowth Scheme14NineABoxLaw Scheme14NineANormalizers Scheme13BasicRows
open Scheme14NineABill Scheme14NineATruncation Scheme14NineAFarPresieve Scheme13System
open Scheme14NineASiteBounds Scheme13SparseLayouts Scheme14NineADimensions
open scoped Classical

open Scheme12FarCDF (dy dy_pos dy_mono dy_add cdf err log_onset_general)
open Scheme13FarPresieve (precut dy_one dy_double tower_log_le presieve_size)
open Scheme13BoxLaw hiding compare_cut
open Scheme13Tilt hiding three_moments
open Scheme13Normalizers (first second moment)
open Scheme13Frame (tensor marked remaining_count)
open Scheme13RelativeBoxes (range_cut rel_bound)
open Scheme13Double (diagonal_limit)
noncomputable section


open private controlled_of_localized LocalizedMoments from Erdos287.Scheme12Relative

variable {H W X p g : ℝ} {R : ℕ}
variable {m : ℕ} {A : Fin R × Fin m → ℕ} {S : Finset ℕ} {w : ℕ → ℝ}

/-- The local means are measured against their positive reference
values. The error hypotheses use the exact reference ratios Xp
and Xp²/g, where g is G/L. Only the required sides of the single
and pair estimates enter the conclusion. -/
structure BoxEstimates (A : Fin R × Fin m → ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (H X p g : ℝ) (B₀ B₁ B₂ D₀ : ℝ)
    (D₁ : Fin R → Fin m → ℝ) (D₂ : Fin R → Fin m → Fin m → ℝ) : Prop where
  scale : 0 < H
  log_pos : 0 < X
  first_size : 1 ≤ X*p
  pair_size : 1 ≤ X*p^2
  normalizer : (1-τ)*(47/100)/2 ≤ g
  mean_lower : 42100/1000 ≤ (R:ℝ)*m*p
  ref_pos : 0 < B₀ ∧ 0 < B₁ ∧ 0 < B₂
  mass_model : (1-ε)*B₀ ≤ D₀ ∧ D₀ ≤ (1+ε)*B₀
  single_model : ∀ a i, (1-ε)*B₁ ≤ D₁ a i
  pair_model : ∀ a i j, i ≠ j → D₂ a i j ≤ (1+ε)*B₂
  mass_error : |(∑ n ∈ S,w n) - D₀/B₀*H| ≤ τ*H
  single_error : ∀ a i, D₁ a i/B₁*(X*p*H) ≤
    (1+τ)*X * (∑ n ∈ S, w n * (hit A n a i : ℝ)) + τ*H
  pair_error : ∀ a i j, i ≠ j →
    X * (∑ n ∈ S, w n * (hit A n a i : ℝ) * (hit A n a j : ℝ)) ≤
    D₂ a i j/B₂*(X*p^2*H)/g + τ*H

theorem box_control {B₀ B₁ B₂ D₀ : ℝ}
    {D₁ : Fin R → Fin m → ℝ} {D₂ : Fin R → Fin m → Fin m → ℝ}
    (h : BoxEstimates A S w H X p g B₀ B₁ B₂ D₀ D₁ D₂) :
    ControlledMoments 42 (427/100) S w (Scheme11GroupLimits.count A) := by
  have hp : 0 < p := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h.first_size) h.log_pos.le
  have hb : (0:ℝ) < 47/100 := by norm_num
  obtain ⟨b₀,b₁,b₂⟩ := h.ref_pos
  obtain ⟨_,lo,hi,wi⟩ := mass_margin h.scale b₀ h.mass_model.1 h.mass_model.2 h.mass_error
  refine controlled_of_localized (α:=alpha p) (by norm_num) (by norm_num) ⟨wi,?_,?_,?_⟩
  · unfold alpha e₀
    linarith only [h.mean_lower]
  · exact fun a i => single_proportion hp h.scale hi
      (single_margin h.scale h.log_pos h.first_size b₁ (h.single_model a i) (h.single_error a i))
  · intro a i j ne
    have up := pair_margin h.scale h.log_pos h.pair_size b₂ hb (by norm_num) h.normalizer
      (h.pair_model a i j ne) (h.pair_error a i j ne)
    have l := mul_le_mul_of_nonneg_left lo (sq_nonneg p)
    have k := mul_pos (sq_pos_of_pos hp) h.scale
    unfold alpha e₀ at *
    linarith only [l,k,up]

def BoxWeights (U : Fin R × Fin m → ℕ) (N : ℕ) : Prop :=
  ∃ (w : ℕ → ℝ) (H p g B₀ B₁ B₂ D₀ : ℝ)
    (D₁ : Fin R → Fin m → ℝ) (D₂ : Fin R → Fin m → Fin m → ℝ),
    (∀ n ∈ sampleWindow N, 0 ≤ w n) ∧
    BoxEstimates U (sampleWindow N) w H (Real.log N) p g B₀ B₁ B₂ D₀ D₁ D₂

variable {C h : ℝ} {n k J N x₀ : ℕ} {U : Fin R × Fin n → ℕ}

abbrev GridIndex (R n : ℕ) := Fin R × Fin n

theorem hit_prime (A : GridIndex R n → ℕ) (z : ℕ) (a : Fin R) (i : Fin n) :
    (hit A z a i : ℝ) = prime (form A (a,i) z) := by
  by_cases hp : (A (a,i)*z+1).Prime <;> simp [hit,prime,form,hp]

theorem card_grid (n : ℕ) : Fintype.card (GridIndex R n) = R*n := by
  simp [GridIndex]

theorem ratio_floor {P : ℕ} (f : Frame (Fintype.card (GridIndex R n)) P N h W) :
    (1-τ)*(47/100)/2 ≤ sieveMass P (radius N)/(residueDensity P * log N) := by
  have a := mass_lower f.nn f.pos f.pre f.onset (by norm_num : (447:ℝ)/1000 ≤ 47/100)
  rw [cdf,show (47:ℝ)/100/2 = 47/200 by norm_num] at a
  exact a

set_option maxHeartbeats 1200000 in
theorem window_of_inputs (g : GRHPrimeDiscrepancyBound C x₀) (hm : log (C+1) ≤ log N/10000)
    (ho : x₀ ≤ N) (hf : ∀ z, log (U z) ≤ dy 36001)
    (hk : Fintype.card (GridIndex R n) = k+2) (hw : J ≠ 0)
    (s : System U (modRad J (Fintype.card (GridIndex R n))))
    (f : Frame (Fintype.card (GridIndex R n)) (modRad J (Fintype.card (GridIndex R n))) N h W) :
    BoxWeights U N := by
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
  refine ⟨w,H,p,G/L,B^(k+2),B^(k+1)*A^2,
    B^k*A^4/G,D₀,D₁,(fun _ _ _ => D₂),fun _ _ => common_nonneg _ _ _ _ _,
    ?_,e,x₁,x₂,ratio_floor f,mean,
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


theorem control_box (g : GRHPrimeDiscrepancyBound C x₀) {B : ℕ}
    (hk : 2 ≤ R*n) (sh : Shape (R*n) h W) (hx : dy 239999 ≤ log N)
    (hm : log (C+1) ≤ log N/10000) (ho : x₀ ≤ N)
    (hu : 4 ≤ B) (hub : B ≤ tower 36000)
    (hpos : ∀ z, 0 < U z) (hinj : Function.Injective U)
    (hbound : ∀ z, U z ≤ B) :
    ∃ w : ℕ → ℝ, (∀ k ∈ sampleWindow N, 0 ≤ w k) ∧
      ControlledMoments 42 (427/100) (sampleWindow N) w (Scheme11GroupLimits.count U) := by
  let K := Fintype.card (GridIndex R n)
  have k : Shape K h W := by rw [show K = R*n from card_grid n]; exact sh
  have l : 2 ≤ K := by rw [show K = R*n from card_grid n]; exact hk
  have hf (z) : log (U z) ≤ dy 36001 :=
    (tower_log_le (hpos z) ((hbound z).trans hub)).trans (dy_mono (by decide))
  have pos : 0 < B := lt_of_lt_of_le (by decide) hu
  obtain ⟨J,hJ,sys,size⟩ := presieve_size hpos hinj (pow_pos pos 2)
    (fun z => (hbound z).trans (Nat.le_self_pow (by decide) _)) (precut K+1)
  have pre := premod_log sys.pos hu hub k.ku size
  have f : Frame K (modRad J K) N h W :=
    ⟨k,Nat.cast_nonneg _,hx,sys.pos,pre,fun p hp hd =>
      prime_dvd_preMod hp hJ.ne' (Or.inr hd)⟩
  obtain ⟨w,_,_,_,_,_,_,_,_,_,hw,est⟩ := window_of_inputs
    (k:=K-2) g hm ho hf (Nat.sub_add_cancel l).symm hJ.ne' sys f
  exact ⟨w,hw,box_control est⟩

/-- Controlled moments for any bounded grid with a certified numerical shape. -/
theorem control_shape (g : GRHPrimeDiscrepancyBound 1 (10^10))
    (hk : 2 ≤ R*n) (sh : Shape (R*n) h W) (hn : tower 240000 ≤ N)
    (hpos : ∀ z, 0 < U z) (hinj : Function.Injective U)
    (hbound : ∀ z, U z ≤ tower 36000) :
    ∃ w : ℕ → ℝ, (∀ k ∈ sampleWindow N, 0 ≤ w k) ∧
      ControlledMoments 42 (427/100) (sampleWindow N) w (Scheme11GroupLimits.count U) := by
  have hx : dy 239999 ≤ log N := log_onset_general (h:=239999)
    (Eq.mp (congrArg (fun i => tower i ≤ N) (show 240000 = 239999+1 by decide)) hn)
  have hm : log ((1:ℝ)+1) ≤ log N/10000 := by
    refine (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1+1)).trans ?_
    linarith only [million hx]
  have ho : 10^10 ≤ N := (Scheme13ClosedGRHFar.onset_general (by decide : 6 ≤ 240000)).trans hn
  have hu : 4 ≤ tower 36000 := (by decide : 4 ≤ tower 1).trans
    (Scheme13ClosedGRHFar.tower_mono (by decide))
  exact control_box g hk sh hx hm ho hu le_rfl hpos hinj hbound

/-- Controlled moments for any bounded grid with the specified total dimension. -/
theorem control (g : GRHPrimeDiscrepancyBound 1 (10^10))
    (hk : R*n = 9*2^4500) (hn : tower 240000 ≤ N)
    (hpos : ∀ z, 0 < U z) (hinj : Function.Injective U)
    (hbound : ∀ z, U z ≤ tower 36000) :
    ∃ w : ℕ → ℝ, (∀ k ∈ sampleWindow N, 0 ≤ w k) ∧
      ControlledMoments 42 (427/100) (sampleWindow N) w (Scheme11GroupLimits.count U) := by
  have h : ((R*n:ℕ):ℝ) = 9*dy 4500 := by
    rw [hk,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    rfl
  have l : 2 ≤ R*n := by
    rw [hk]
    exact (by decide : 2 ≤ 9).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  exact control_shape g l (shape h) hn hpos hinj hbound

/-- Two prime hits in different admissible rows of a nine-row grid. -/
theorem nine_pair (g : GRHPrimeDiscrepancyBound 1 (10^10)) {m N : ℕ}
    (hm : m = 2^4500) (hn : tower 240000 ≤ N)
    {A : Fin 9 × Fin m → ℕ} (hpos : ∀ z, 0 < A z)
    (hinj : Function.Injective A) (hbound : ∀ z, A z ≤ tower 36000) :
    ∃ n ∈ sampleWindow N, ∃ g h : Fin 9, g.val < h.val ∧ ValidDiff 9 2 g h ∧
      (∃ i, Nat.Prime (A (g,i)*n+1)) ∧ ∃ j, Nat.Prime (A (h,j)*n+1) := by
  obtain ⟨w,hw,hc⟩ := control g (congrArg (9*·) hm) hn hpos hinj hbound
  have test := moment_surplus_of_controlled (d:=2) (by decide) (by norm_num) (by norm_num) hc
  obtain ⟨n,hn,g,h,gh,valid,p₁,p₂⟩ :=
    pair_of_moment_surplus (by decide) (by decide) hw test
  obtain ⟨i,hi⟩ := Finset.card_pos.mp p₁
  obtain ⟨j,hj⟩ := Finset.card_pos.mp p₂
  exact ⟨n,hn,g,h,gh,valid,⟨i,(Finset.mem_filter.mp hi).2⟩,j,(Finset.mem_filter.mp hj).2⟩

end
end Erdos287.Scheme14NineAnalytic
