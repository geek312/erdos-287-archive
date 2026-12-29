import Erdos287.Scheme13UnitSets
import Erdos287.Scheme13MovingGrid
import Erdos287.Scheme13MovingPacking

/-! Relate the support of the entropy obstruction to both weighted
losses. All bounds below are finite once the common data hold. -/
namespace Erdos287.Scheme13MovingLoss
open Finset Filter Real Scheme12Packing Scheme13EntropyTheta Scheme13LongerCut
open Scheme13MovingGrid Scheme13MovingBands Scheme13MovingPacking
open Scheme13UnitSets
open private excluded from Erdos287.Scheme12LongBands
open scoped Classical
noncomputable section

variable {M : ℕ}

def price (M : ℕ) := 1-5/y M
def quota (M : ℕ) := 1-12/y M
def size (M : ℕ) := target M / x M

structure Data (M : ℕ) : Prop where
  hy : 72 ≤ y M
  hx : 1000*y M^2 ≤ x M
  hm : 100*x M ≤ M
  target_low : y M/2 ≤ target M
  target_high : target M ≤ 2*y M
  length : target M ≤ log (T M+1:ℝ)
  count : Accurate M
  tp : 0 < T M
  small : (3*T M)^2 < M
  lost : ((excluded M (T M)).card:ℝ)*(log M)^2 ≤ M

theorem available : ∀ᶠ M : ℕ in atTop, Data M := by
  filter_upwards [yt.eventually_ge_atTop 72,xt.eventually (powers 2 1000),
    mt.eventually (powers 1 100),basic,uniform_theta,common,small_list] with M hy hx hm h a c s
  rw [pow_one] at hm
  exact ⟨hy,hx,hm,h.2.2.2.1,h.2.2.2.2,h.2.2.1,a,c.1,c.2.1,
    Scheme13MovingPacking.excluded_size c.2.1 s c.2.2⟩

variable (f : Data M)
include f

theorem Data.basic_bounds :
    0 < y M ∧ 800*y M ≤ x M ∧ 0 < x M ∧ 12*y M ≤ (M:ℝ) ∧ 0 < (M:ℝ) := by
  have hy := f.hy
  have hl : 800*y M ≤ x M := by nlinarith only [hy,f.hx]
  exact ⟨by linarith,hl,by linarith,by linarith [f.hm],by linarith [f.hm]⟩

theorem Data.prices :
    0 < price M ∧ price M < retain M ∧ price M < 1 ∧ 0 < quota M ∧
    1/y M ≤ price M ^ 2 - quota M := by
  have p := f.basic_bounds.1
  have h : 0 < 1/y M := by positivity
  have u : 1/y M ≤ 1/72 := one_div_le_one_div_of_le (by norm_num) f.hy
  unfold price retain quota
  rw [show 5/y M = 5*(1/y M) by ring,show 4/y M = 4*(1/y M) by ring,
      show 12/y M = 12*(1/y M) by ring]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by nlinarith [sq_nonneg (1/y M)]⟩

theorem Data.scale :
    0 < size M ∧ size M ≤ 1 ∧ 2*size M ≤ 1/y M ∧ 50 ≤ 1/y M*(M*size M) := by
  obtain ⟨yp,hl,xp,_,mp⟩ := f.basic_bounds
  have tp := (half_pos yp).trans_le f.target_low
  unfold size
  refine ⟨div_pos tp xp,(div_le_one xp).mpr (by linarith [f.target_high]),?_,?_⟩
  · rw [← mul_div_assoc,div_le_div_iff₀ xp yp]
    nlinarith only [f.hx,sq_nonneg (y M),mul_le_mul_of_nonneg_right f.target_high yp.le]
  · have h := mul_le_mul f.hm f.target_low (half_pos yp).le mp.le
    field_simp
    linarith only [h]


theorem Data.common_slice {a b : ℝ} (ha : exp (-1) < a) (hab : a < b) (hb : b ≤ 1)
    (hd : 3 ≤ (1-retain M)*(b-a)*precision M) :
    ∃ H : Finset ℕ, Slice M a b (price M) (size M) H ∧ avoid M H := by
  obtain ⟨yp,hl,xp,_,mp⟩ := f.basic_bounds
  have ht := (margin f.hy).1
  have prec : 0 < precision M := by unfold precision; positivity
  obtain ⟨D,hi,card⟩ := many_holes (bounds.1.trans ha.le) hab hb ht f.count prec hd f.small
  let E := excluded M (T M)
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
    have pay : 1 ≤ ((retain M-price M)*(b-a)*target M)*x M := by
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
    have cost : (E.card:ℝ)*x M ≤ (retain M-price M)*(b-a)*M*target M := by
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
    rw [size,← mul_div_assoc,div_le_iff₀ xp]
    linarith only [bill,cost,mul_le_mul_of_nonneg_right n' xp.le]

theorem Data.slice {a b : ℝ} (ha : exp (-1) < a) (hab : a < b) (hb : b ≤ 1)
    (hd : 3 ≤ (1-retain M)*(b-a)*precision M) :
    ∃ H : Finset ℕ, Slice M a b (price M) (size M) H := by
  obtain ⟨H,r,_⟩ := f.common_slice ha hab hb hd
  exact ⟨H,r⟩

theorem Data.common_omissions :
    ∃ H : Finset ℕ, Loss M (price M^2*size M) H ∧ avoid M H := by
  obtain ⟨_,_,_,hm,mp⟩ := f.basic_bounds
  obtain ⟨n,b,hb,lo,top,hg,band,s₁,s₂⟩ := partition f.hy hm
  have all : ∀ i ∈ range n, ∃ H : Finset ℕ, Slice M (b i) (b (i+1)) (price M) (size M) H ∧ avoid M H :=
    fun i hi => f.common_slice (lo.trans_le (hb.monotone (Nat.zero_le i))) (hb (Nat.lt_succ_self _))
      ((hb.monotone (show i+1 ≤ n from mem_range.mp hi)).trans_eq top) (band i)
  choose! H hH using all
  have le := f.prices.2.1.le
  have g := Scheme12SharpEntropy.gain
  have z := Scheme13MovingPacking.pack mp f.scale.1 f.prices.1 hb lo top hg
    (le.trans s₁) ((mul_le_mul_of_nonneg_left le g.le).trans s₂) (H:=H) (fun i hi => (hH i hi).1)
  refine ⟨(range n).biUnion H,by simpa only [sq] using z,?_⟩
  intro A h hm
  refine disjoint_left.mpr fun m he ha => ?_
  obtain ⟨i,hi,hm'⟩ := mem_biUnion.mp he
  exact disjoint_left.mp ((hH i hi).2 A h hm) hm' ha

theorem Data.omissions : ∃ H : Finset ℕ, Loss M (price M^2*size M) H := by
  obtain ⟨H,r,_⟩ := f.common_omissions
  exact ⟨H,r⟩


end
end Erdos287.Scheme13MovingLoss
