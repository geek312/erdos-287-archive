import verification.entropy.Scheme13CompleteCut
import Erdos287.Scheme13ExactEntropy

/-! Abstract the target and cutoff in the common omission argument of
Scheme13MovingLoss. They need not be defined by a fixed-depth formula.
All the old background conditions hold eventually by the original proof. -/
namespace Erdos287.Scheme13AllEnvelopes
open Finset Filter Real Scheme12Packing Scheme13EntropyTheta
open Scheme13MovingGrid Scheme13MovingBands Scheme13MovingPacking
open Scheme13UnitSets Scheme13MovingLoss
open Scheme13IteratedScale (scale)
open private excluded from Erdos287.Scheme12LongBands
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {M N : ℕ} {L : ℝ}

def loss (M : ℕ) (L : ℝ) := L / x M

structure Band (M N : ℕ) (L : ℝ) : Prop where
  prior : Scheme13MovingLoss.Data M
  target_low : y M/2 ≤ L
  target_high : L ≤ 2*y M
  length : L ≤ log (N+1:ℝ)
  tp : 0 < N
  small : (3*N)^2 < M
  lost : ((excluded M N).card:ℝ)*(log M)^2 ≤ M

section
variable (f : Band M N L)
include f

theorem Band.ratio :
    0 < loss M L ∧ loss M L ≤ 1 ∧ 2*loss M L ≤ 1/y M ∧ 50 ≤ 1/y M*(M*loss M L) := by
  obtain ⟨yp,hl,xp,_,mp⟩ := f.prior.basic_bounds
  have tp := (half_pos yp).trans_le f.target_low
  unfold loss
  refine ⟨div_pos tp xp,(div_le_one xp).mpr (by linarith [f.target_high]),?_,?_⟩
  · rw [← mul_div_assoc,div_le_div_iff₀ xp yp]
    nlinarith only [f.prior.hx,sq_nonneg (y M),mul_le_mul_of_nonneg_right f.target_high yp.le]
  · have h := mul_le_mul f.prior.hm f.target_low (half_pos yp).le mp.le
    field_simp
    linarith only [h]


theorem Band.common_slice {a b : ℝ} (ha : exp (-1) < a) (hab : a < b) (hb : b ≤ 1)
    (hd : 3 ≤ (1-retain M)*(b-a)*precision M) :
    ∃ H : Finset ℕ, Slice M a b (price M) (loss M L) H ∧ avoid M H := by
  obtain ⟨yp,hl,xp,_,mp⟩ := f.prior.basic_bounds
  have ht := (margin f.prior.hy).1
  have prec : 0 < precision M := by unfold precision; positivity
  obtain ⟨D,hi,card⟩ := many_holes (bounds.1.trans ha.le) hab hb ht f.prior.count prec hd f.small
  let E := excluded M N
  have safe_all : avoid M (D \ E) := by
    intro A h hm
    refine disjoint_left.mpr fun n hn hA => ?_
    obtain ⟨he,hout⟩ := mem_sdiff.mp hn
    obtain ⟨_,_,p,hp,d,lp⟩ := hi n he
    exact hout (excluded_hit h hm f.small f.tp hA hp d lp)
  refine ⟨D \ E,⟨?_,?_,fun A h hm => safe_all A (of_exceptional h) hm⟩,safe_all⟩
  · intro n hn
    obtain ⟨l,u,_⟩ := hi n (mem_sdiff.mp hn).1
    exact ⟨l,u⟩
  · have gap : 3 ≤ 800*(b-a)*y M := by
      have eq : (1-retain M)*(b-a)*precision M = 800*(b-a)*y M := by
        unfold precision retain
        field_simp
        ring
      exact hd.trans_eq eq
    have pay : 1 ≤ ((retain M-price M)*(b-a)*L)*x M := by
      have eq : retain M-price M = 1/y M := by unfold retain price; ring
      rw [eq]
      have v : 0 < b-a := sub_pos.mpr hab
      calc
        _ ≤ 1/y M*(b-a)*(y M/2)*(800*y M) := by
          field_simp
          nlinarith only [gap,yp,mul_le_mul_of_nonneg_right gap yp.le]
        _ ≤ _ := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left f.target_low (by positivity))
            hl (by positivity) (by have := (half_pos yp).trans_le f.target_low; positivity)
    have cost : (E.card:ℝ)*x M ≤ (retain M-price M)*(b-a)*M*L := by
      apply le_of_mul_le_mul_right _ xp
      rw [mul_assoc,← sq]
      refine f.lost.trans ?_
      linarith only [mul_le_mul_of_nonneg_left pay mp.le]
    have n : D.card ≤ (D \ E).card + E.card := by
      have u := card_sdiff_add_card_inter D E
      have e := card_le_card (inter_subset_right (s₁:=D) (s₂:=E))
      omega
    have n' : (D.card:ℝ) ≤ ((D \ E).card:ℝ) + E.card := by exact_mod_cast n
    have pos := sub_pos.mpr hab
    have bill := (mul_le_mul_of_nonneg_left f.length
      (show 0 ≤ retain M*(b-a)*M by positivity)).trans card
    change _ ≤ (D.card:ℝ) * x M at bill
    rw [loss,← mul_div_assoc,div_le_iff₀ xp]
    linarith only [bill,cost,mul_le_mul_of_nonneg_right n' xp.le]

theorem Band.common_omissions :
    ∃ H : Finset ℕ, Loss M (price M^2*loss M L) H ∧ avoid M H := by
  obtain ⟨_,_,_,hm,mp⟩ := f.prior.basic_bounds
  obtain ⟨n,b,hb,lo,top,hg,band,s₁,s₂⟩ := partition f.prior.hy hm
  have all : ∀ i ∈ range n, ∃ H : Finset ℕ, Slice M (b i) (b (i+1)) (price M) (loss M L) H ∧ avoid M H :=
    fun i hi => f.common_slice (lo.trans_le (hb.monotone (Nat.zero_le i))) (hb (Nat.lt_succ_self _))
      ((hb.monotone (show i+1 ≤ n from mem_range.mp hi)).trans_eq top) (band i)
  choose! H hH using all
  have le := f.prior.prices.2.1.le
  have g := Scheme12SharpEntropy.gain
  have z := Scheme13MovingPacking.pack mp f.ratio.1 f.prior.prices.1 hb lo top hg
    (le.trans s₁) ((mul_le_mul_of_nonneg_left le g.le).trans s₂) (H:=H) (fun i hi => (hH i hi).1)
  refine ⟨(range n).biUnion H,by simpa only [sq] using z,?_⟩
  intro A h hm
  refine disjoint_left.mpr fun m he ha => ?_
  obtain ⟨i,hi,hm'⟩ := mem_biUnion.mp he
  exact disjoint_left.mp ((hH i hi).2 A h hm) hm' ha

theorem Band.finite_all :
    ∀ A : Finset ℕ, ∀ h : Scheme13UnitSets.Representation A, A.max' h.nonempty = M →
      (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-quota M*loss M L) ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*(quota M*loss M L) := by
  obtain ⟨yp,_,_,_,mp⟩ := f.prior.basic_bounds
  obtain ⟨pp,_,pu,qp,gap⟩ := f.prior.prices
  obtain ⟨sp,su,sm,big⟩ := f.ratio
  have cp := sq_pos_of_pos pp
  have cu : price M ^ 2 < 1 := by nlinarith
  have lt : quota M < price M ^ 2 := sub_pos.mp (lt_of_lt_of_le (by positivity) gap)
  have h : price M^2 * quota M ≤ 1 :=
    mul_le_one₀ cu.le qp.le (lt.trans cu).le
  have small : 2 * price M ^ 2 * quota M * loss M L ≤ price M^2 - quota M := by
    linarith only [sm,gap,mul_le_mul_of_nonneg_right h sp.le]
  have amount := big.trans (mul_le_mul_of_nonneg_right gap (mul_pos mp sp).le)
  have prior : 1/4 ≤ 1 - 2*exp (-1) := by linarith only [bounds.2]
  have bulk : 1 ≤ (1-2*exp (-1))*(price M^2-quota M)*(M*loss M L) := by
    linarith only [mul_le_mul prior amount (by norm_num)
      Scheme12SharpEntropy.gain.le]
  obtain ⟨H,⟨hi,hl,hu,_⟩,hs⟩ := f.common_omissions
  intro A ha hm
  rw [← mul_assoc (1-2*exp (-1)) (quota M) (loss M L)]
  refine Scheme13UnitSets.all_weighted_loss qp lt cu sp su small
    ((by norm_num : (12:ℝ) ≤ 50).trans amount) bulk hi hl ?_ ha hm (hs A ha hm)
  linarith only [hu]

end

open Scheme13CompleteCut

theorem ready : ∀ᶠ M : ℕ in atTop, Band M (T M) (target M) := by
  filter_upwards [available,basic,common,small_list] with M prior h c s
  exact ⟨prior,h.2.2.2.1,h.2.2.2.2,h.2.2.1,c.1,c.2.1,
    Scheme13MovingPacking.excluded_size c.2.1 s c.2.2⟩

def mainTerm (M : ℕ) := y M + z M - log (scale (w M)) - 42

theorem loss_bound (f : Band M (T M) (target M)) :
    mainTerm M/x M ≤ quota M * loss M (target M) := by
  obtain ⟨yp,_,xp,_⟩ := f.prior.basic_bounds
  rw [loss,← mul_div_assoc,div_le_div_iff_of_pos_right xp,quota,sub_mul,one_mul]
  have top : 12/y M * target M ≤ 24 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ yp]
    linarith only [f.target_high]
  unfold mainTerm
  unfold target at *
  linarith only [top]

theorem all_orders :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : Representation A,
      A.max' h.nonempty = M →
      (A.min' h.nonempty:ℝ)/M ≤ exp (-1)*(1-mainTerm M/x M) ∧
      (A.card:ℝ)/M ≤ 1-exp (-1)-(1-2*exp (-1))*(mainTerm M/x M) := by
  filter_upwards [ready] with M f A ha hm
  obtain ⟨u,v⟩ := f.finite_all A ha hm
  have z := loss_bound f
  exact ⟨u.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left z _) (exp_pos _).le),
    v.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left z Scheme12SharpEntropy.gain.le) _)⟩

end
end Erdos287.Scheme13AllEnvelopes
