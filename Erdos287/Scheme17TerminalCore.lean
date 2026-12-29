import Erdos287.Scheme17TerminalModes

/-! Row choices and a scaled correction grid. -/
namespace Erdos287.Scheme17Terminal
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
noncomputable section
set_option maxHeartbeats 1500000

open scoped Classical
open Scheme15Neighbor
open Scheme16Pin (Core)
open private sum_recip_Ioc_lt_log from Erdos287.Scheme11Loss
variable {M d N : ℕ}

theorem location (sc : Scale M d N) (big : 100 ≤ N)
    {n : ℕ} (lo : 3*N < 5*n) (hi : n<N) :
    M+4 ≤ 2*(d*n) ∧ d*n < M := by
  have dp : 0<d := (Nat.zero_le _).trans_lt sc.low
  have v : M < d*(N+1) := by
    rw [mul_comm,← Nat.div_lt_iff_lt_mul dp,sc.eq]
    omega
  have h : N+1+4 ≤ 2*n := by omega
  have k := Nat.mul_le_mul_left d h
  rw [Nat.mul_add d (N+1) 4,mul_left_comm d 2 n] at k
  constructor
  · omega
  refine (Nat.mul_lt_mul_of_pos_left hi dp).trans_le ?_
  rw [← sc.eq];exact Nat.mul_div_le _ _

theorem terminal_core (sc : Scale M d N) (big : 100 ≤ N) :
    ∀ z ∈ sites d (terminal M d N), Core M z := by
  intro z hz
  obtain ⟨n,h,rfl⟩ := mem_image.mp hz
  obtain ⟨r,l,dv,q⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := location sc big (by have := l.1;omega) (mem_range.mp r)
  exact ⟨a,b,(Nat.mul_dvd_mul (dvd_refl _) dv).trans sc.grid,sc.even.mul_right _,q⟩

theorem terminal_count :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ d N : ℕ, Scale M d N →
      N ≤ C*(terminal M d N).card := by
  obtain ⟨c,hc,h⟩ := Scheme15Smooth.lcm_supply
    (by norm_num : (0:ℝ)<7002/10000) (by norm_num : (7002:ℝ)/10000<7008/10000)
  obtain ⟨C,hC⟩ := exists_nat_gt (2/c)
  have cp : 0<C := Nat.cast_pos.mp (lt_trans (by positivity) hC)
  refine ⟨C,cp,?_⟩
  filter_upwards [on_scales (tendsto_natCast_atTop_atTop.eventually h),
    on_scales (eventually_ge_atTop 100),Scheme15Neighbor.uniform
      (show 0<c/4 by positivity)] with M supply size bound
  intro d N sc
  have big := size d N sc
  have dp : 0 < d := (Nat.zero_le _).trans_lt sc.low
  have dm : d ≤ M := (Nat.le_mul_of_pos_right d sc.pos).trans
    (by rw [←sc.eq];exact Nat.mul_div_le _ _)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast sc.pos
  have nl : (M:ℝ)^((1:ℝ)/5) ≤ N := by
    refine (Real.rpow_le_rpow (by positivity)
      (show (M:ℝ) ≤ (N:ℝ)^3 by exact_mod_cast sc.smooth) (by norm_num : (0:ℝ)≤1/5)).trans ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (3:ℕ)*((1:ℝ)/5) ≤ 1)).trans_eq
      (Real.rpow_one _)
  obtain ⟨S,sz,good⟩ := supply d N sc 2 1 Nat.prime_two (by decide) (by simp)
  have inside (j : ℕ) (hj : j ∈ S) :
      j ∈ range N ∧ Band N j ∧ j ∣ Nat.lcmUpto (cut N) := by
    obtain ⟨l,u,_,_,v⟩ := good j hj
    have bl : 7002*(N:ℝ) < 10000*j := by linarith
    have bu : 10000*(j:ℝ) < 7008*N := by linarith
    exact ⟨mem_range.mpr (by exact_mod_cast (show (j:ℝ)<N by linarith)),
      ⟨by exact_mod_cast bl,by exact_mod_cast bu⟩,v⟩
  let D := fun s : Bool => S.filter (fun j => huge M (form d j s))
  have bd (s : Bool) : ((D s).card:ℝ) ≤ c/4*N := by
    refine bound d N dp dm nl s (D s) (fun j hj => (inside j (mem_filter.mp hj).1).1) ?_
    intro j hj
    obtain ⟨js,jd⟩ := mem_filter.mp hj
    obtain ⟨r,l,_⟩ := inside j js
    obtain ⟨a,b⟩ := location sc big (by have := l.1;omega) (mem_range.mp r)
    refine ⟨?_,?_,jd⟩ <;> unfold form <;> split <;> omega
  have keep : S ⊆ terminal M d N ∪ (D false ∪ D true) := by
    intro j hj
    by_cases ex : j ∈ D false ∪ D true
    · exact mem_union_right _ ex
    obtain ⟨r,l,v⟩ := inside j hj
    exact mem_union_left _ (mem_filter.mpr ⟨r,l,v,
      fun f => ex (mem_union_left _ (mem_filter.mpr ⟨hj,f⟩)),
      fun f => ex (mem_union_right _ (mem_filter.mpr ⟨hj,f⟩))⟩)
  have count : (S.card:ℝ) ≤ (terminal M d N).card + (((D false).card:ℝ)+(D true).card) := by
    exact_mod_cast (card_le_card keep).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have lower : c*N ≤ 2*((terminal M d N).card:ℝ) := by
    linarith only [sz,count,bd false,bd true]
  have den : (N:ℝ) ≤ C*((terminal M d N).card:ℝ) := by
    have v := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hC).le (Nat.cast_nonneg (α:=ℝ) N)
    linarith only [v,mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α:=ℝ) C)]
  exact_mod_cast den

end
end Erdos287.Scheme17Terminal
