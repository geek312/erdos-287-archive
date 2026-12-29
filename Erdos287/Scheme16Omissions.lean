import Erdos287.Scheme16BadMass

namespace Erdos287.Scheme16
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Band Scheme16Census Scheme15Neighbor
noncomputable section
set_option maxHeartbeats 1600000

variable {M n : ℕ} {D : Finset ℕ}

def smooth (M : ℕ) :=
  (Icc (start M) M).filter (fun n => n ∣ Nat.lcmUpto ⌊(M:ℝ)/(2*F₀ M)⌋₊)

def Costs (M : ℕ) (D : Finset ℕ) : Prop :=
  D ⊆ smooth M ∧
  (∀ n ∈ D, Even n ∧ M<2*n ∧ n<M ∧ ¬ n ∣ Nat.lcmUpto (Nat.sqrt M)) ∧
  (D.card:ℝ) ≤ 6*M/log M

theorem Scale.huge (s : Scale M) (hn : n ∈ B M (start M)) : Scheme15Neighbor.huge M n := by
  let t := 2*F₀ M
  have q := zero_lt_one.trans_le s.win.tl
  have pos : 0<n := by have := (mem_Icc.mp (mem_filter.mp hn).1).1;have := s.nat.1;omega
  by_contra bad
  apply (mem_filter.mp hn).2
  apply (Nat.factorization_le_iff_dvd pos.ne' (Nat.lcmUpto_ne_zero _)).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto _ hp]
    by_contra! e
    have v := (Nat.floor_lt (show 0 ≤ (M:ℝ)/t from div_nonneg (by positivity) q.le)).mp
      (Nat.lt_pow_of_log_lt hp.one_lt e)
    have u := (div_le_div_of_nonneg_left (Nat.cast_nonneg M) q s.lt).trans_lt v
    exact bad ⟨p,n.factorization p - 1,hp,by
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.ordProj_dvd n p,by rw [Nat.sub_add_cancel (by omega)];exact u⟩
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

theorem Scale.bad_price (s : Scale M) (c : Census M) :
    ((B M (start M)).card:ℝ) ≤ ((M:ℝ)-start M)*rate M + 100*(unit M*M) := by
  have v := s.nat
  linarith only [(abs_le.mp (bad_card c (by omega : 1 ≤ start M) v.2)).2]

theorem Scale.allowed (s : Scale M) (c : Census M) (hd : Costs M D) :
    Allowed M (B M (start M) ∪ D) := by
  obtain ⟨dl,d,sz⟩ := hd
  have h : ∀ n ∈ B M (start M) ∪ D, n ∈ J M ∧ ¬ n ∣ Nat.lcmUpto (Nat.sqrt M) := by
    intro j hj
    have sub : Icc (start M) M ⊆ J M := Icc_subset_Icc s.point.1 le_rfl
    rcases mem_union.mp hj with q|q
    · have up : (Nat.sqrt M:ℝ) ≤ √(M:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' M)
      exact ⟨sub (mem_filter.mp q).1,fun v => (mem_filter.mp q).2
        (v.trans (mono_lcm (Nat.le_floor (up.trans s.win.sq))))⟩
    exact ⟨sub (mem_filter.mp (dl q)).1,(d j q).2.2.2⟩
  refine ⟨h,?_,?_⟩
  · have u : (D.card:ℝ) ≤ 6*(unit M*M) := by unfold unit;convert sz using 1;ring
    have r := s.r
    have p := s.up
    have f : ((B M (start M) ∪ D).card:ℝ) ≤ (B M (start M)).card+(D.card:ℝ) :=
      by exact_mod_cast card_union_le _ _
    have l := mul_le_mul_of_nonneg_right s.k (Nat.cast_nonneg M)
    unfold shift at l
    linarith only [s.bad_price c,u,f,l,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (start M)) r,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) r,mul_nonneg p.le (Nat.cast_nonneg M)]
  · intro j hj odd
    rcases mem_union.mp hj with u|u
    · exact s.huge u
    exact (Nat.not_even_iff_odd.mpr odd (d _ u).1).elim

theorem init_eq (M : ℕ) (D : Finset ℕ) :
    Icc (start M) M \ (B M (start M) ∪ D) = smooth M \ D := by
  ext n
  rw [Finset.mem_sdiff,Finset.mem_sdiff,Finset.mem_union,B,smooth,Finset.mem_filter,Finset.mem_filter]
  tauto

theorem Scale.price (s : Scale M) (c : Census M) (hd : Costs M D) :
    1+2/log M ≤ (mass (smooth M \ D):ℝ) ∧
    (mass (smooth M \ D):ℝ) ≤ 1+1820*unit M := by
  have sub : B M (start M) ⊆ Icc (start M) M := filter_subset _ _
  have eq : mass (smooth M \ D) = mass (Icc (start M) M) - mass (B M (start M)) - mass D := by
    have v : smooth M = Icc (start M) M \ B M (start M) := by simpa using (init_eq M ∅).symm
    rw [show mass (smooth M \ D) = mass (smooth M) - mass D from sum_sdiff_eq_sub hd.1,
      v,show mass (Icc (start M) M \ B M (start M)) = _ from sum_sdiff_eq_sub sub]
    rfl
  rw [eq]
  push_cast
  have mp := zero_lt_one.trans s.win.mp
  have u : (mass D:ℝ) ≤ 12*unit M := by
    rw [cast_mass]
    calc
      _ ≤ ∑ _ ∈ D, (2:ℝ)/M := by
        apply sum_le_sum
        intro n hn
        have k : (M:ℝ) < 2*n := by exact_mod_cast (hd.2.1 _ hn).2.1
        rw [div_le_div_iff₀ (by linarith) mp];linarith
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ mp]
        have r := hd.2.2
        rw [div_eq_mul_one_div] at r
        unfold unit
        linarith
  have l : 0 ≤ (mass D:ℝ) := by rw [cast_mass];exact sum_nonneg fun _ _ => by positivity
  have v := s.interval
  unfold shift at v
  rw [show 2/log M=2*unit M by unfold unit;ring]
  constructor <;> linarith only [v.1,v.2,(s.bad_mass c).1,(s.bad_mass c).2,l,u,s.up]

end
end Erdos287.Scheme16
