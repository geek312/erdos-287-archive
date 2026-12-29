import Erdos287.Scheme15SmoothSupply
import Erdos287.Scheme15Interval

/-! Canonical cofactor lists and the final smooth pool. Uniformity in the
prime and parity is what allows every row to be chosen for the same M. -/
namespace Erdos287.Scheme15Completion
open Real Finset Filter Scheme14Digit Scheme15Neighbor
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

private def cofList (M : ℕ) (F : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (Icc 1 (M/t)).filter (fun j => t.Coprime j ∧ j ∣ Nat.lcmUpto (cut M) ∧
    Safe M (J M \ F) (t*j))

private theorem abundant_rows :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ F, Allowed M F →
      ∀ (p b : ℕ), p.Prime → (p=2 → 0<b) → p^b ≤ Nat.sqrt M →
      M/(p^b) ≤ C*(cofList M F (p^b)).card := by
  obtain ⟨c,hc,h⟩ := Scheme15Smooth.uniform_smooth_supply
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1) (by norm_num : (0:ℝ)<1/2)
  obtain ⟨C,hC⟩ := exists_nat_gt (2/c)
  have cp : 0<C := Nat.cast_pos.mp (lt_trans (by positivity) hC)
  refine ⟨C,cp,?_⟩
  filter_upwards [base,tendsto_natCast_atTop_atTop.eventually h,
    Scheme15Neighbor.uniform (show 0<c/8 by positivity)] with M hm sup bound
  intro F hf p b hp compat ht
  let t := p^b
  have pt : 0<t := pow_pos hp.pos b
  have mt := ht.trans (Nat.sqrt_le_self M)
  have big : 1 ≤ (M:ℝ) := by exact_mod_cast pt.trans_le mt
  have pos : 0 < (t:ℝ) := by positivity
  have sq : (t:ℝ) ≤ √M := (Real.le_sqrt pos.le (by positivity)).mpr
    (by exact_mod_cast Nat.le_sqrt'.mp ht)
  have cut_le : cut M ≤ Nat.sqrt M := by
    have h1 : (cut M:ℝ) ≤ (M:ℝ)^((1:ℝ)/10) := Nat.floor_le (by positivity)
    have h2 : (cut M:ℝ) ≤ √M := by
      rw [Real.sqrt_eq_rpow]
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le big (by norm_num))
    apply Nat.le_sqrt'.mpr
    exact_mod_cast (Real.le_sqrt (by positivity) (by positivity)).mp h2
  let Z := (M:ℝ)/t
  have zl : (M:ℝ)^((1:ℝ)/2) ≤ Z := by
    rw [← Real.sqrt_eq_rpow]
    exact (le_div_iff₀ pos).mpr ((mul_le_mul_of_nonneg_left sq (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity)))
  have zu : Z ≤ M := div_le_self (by positivity) (by exact_mod_cast pt)
  have z1 := (Real.one_le_rpow big (by norm_num : (0:ℝ)≤1/2)).trans zl
  let r := if p=2 then 1 else 0
  obtain ⟨S,sz,good⟩ := sup Z zl zu p r hp (by unfold r; split <;> norm_num)
    (by intro e; simp [r,e])
  let N := ⌊Z⌋₊+1
  have nz : Z < N := by simpa [N] using Nat.lt_floor_add_one Z
  have nu : (N:ℝ) ≤ 2*Z := by
    simp only [N,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans z1),z1]
  have nl : (M:ℝ)^((1:ℝ)/5) ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le big (by norm_num : (1:ℝ)/5 ≤ 1/2)).trans (zl.trans nz.le)
  have inside (j : ℕ) (hj : j ∈ S) :
      j ∈ range N ∧ 0<j ∧ M<2*(t*j) ∧ t*j<M ∧ Even (t*j) ∧
      t.Coprime j ∧ j ∣ Nat.lcmUpto (cut M) := by
    obtain ⟨l,u,e,nd,dv⟩ := good j hj
    rw [one_mul] at u
    have uj := u.trans nz
    have lj : 0 < (j:ℝ) := by linarith only [l,z1]
    have l' : Z < 2*(j:ℝ) := by linarith only [l]
    have a := (div_lt_iff₀ pos).mp l'
    rw [mul_assoc,mul_comm (j:ℝ)] at a
    have g := (lt_div_iff₀ pos).mp u
    rw [mul_comm] at g
    refine ⟨mem_range.mpr (by exact_mod_cast uj),Nat.cast_pos.mp lj,
      by exact_mod_cast a,by exact_mod_cast g,?_,
      (hp.coprime_iff_not_dvd.mpr nd).pow_left b,dv⟩
    by_cases q : p=2
    · have m : 2 ∣ t := by
        unfold t
        rw [q]
        exact dvd_pow_self _ (compat q).ne'
      exact even_iff_two_dvd.mpr (m.trans (dvd_mul_right _ _))
    · exact Even.mul_left (Nat.even_iff.mpr (by simpa [r,q] using e)) _
  let D := fun s : Bool => S.filter (fun j => form t j s ∈ F)
  have bd (s : Bool) : ((D s).card:ℝ) ≤ c/4*Z := by
    refine le_trans (bound t N pt mt nl s (D s) ?_ ?_) ?_
    · intro j hj
      exact (inside j (mem_filter.mp hj).1).1
    · intro j hj
      obtain ⟨js,jd⟩ := mem_filter.mp hj
      obtain ⟨_,_,l,u,e,_⟩ := inside j js
      have q := Nat.even_iff.mp e
      have m := hm.1
      refine ⟨?_,?_,hf.2.2 _ jd (Nat.odd_iff.mpr ?_)⟩ <;>
        unfold form <;> split <;> omega
    · linarith only [mul_le_mul_of_nonneg_left nu hc.le]
  have keep : S ⊆ cofList M F t ∪ (D false ∪ D true) := by
    intro j hj
    by_cases ex : j ∈ D false ∪ D true
    · exact mem_union_right _ ex
    obtain ⟨_,pj,l,u,e,co,dv⟩ := inside j hj
    have whole := co.mul_dvd_of_dvd_of_dvd (member_lcm pt ht) (dv.trans (mono_lcm cut_le))
    have lo := hm.2.2.2.2.2.2
    have jl : j ≤ M/t := (Nat.le_div_iff_mul_le pt).mpr (by rw [mul_comm];exact u.le)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨pj,jl⟩,co,dv,?_,?_,?_,e,l,u⟩)
    · exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,u.le⟩,fun f => (hf.1 _ f).2 whole⟩
    · exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        fun f => ex (mem_union_left _ (mem_filter.mpr ⟨hj,f⟩))⟩
    · exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        fun f => ex (mem_union_right _ (mem_filter.mpr ⟨hj,f⟩))⟩
  have count : (S.card:ℝ) ≤ (cofList M F t).card + (((D false).card:ℝ)+(D true).card) := by
    exact_mod_cast (card_le_card keep).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have lower : c*Z ≤ 2*((cofList M F t).card:ℝ) := by
    linarith only [sz,count,bd false,bd true]
  have den : Z ≤ C*((cofList M F t).card:ℝ) := by
    have v := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hC).le (zero_le_one.trans z1)
    linarith only [v,mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α:=ℝ) C)]
  have endp : ((M/t:ℕ):ℝ) ≤ C*((cofList M F t).card:ℝ) :=
    Nat.cast_div_le.trans den
  exact_mod_cast endp

theorem safe_lists :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ F, Allowed M F →
      (∃ U, Lists (J M \ F) M (cut M) (Nat.sqrt M) U ∧
        ∀ t, cut M < t → t ≤ Nat.sqrt M → ∀ p b : ℕ, p.Prime → t = p^(b+1) →
          M/t ≤ C*(U t).card ∧ ∀ j ∈ U t, j ≤ M/t ∧ ¬ p ∣ j) ∧
      ∃ S : Finset ℕ, M ≤ C*S.card ∧ ∀ z ∈ S, Safe M (J M \ F) z ∧
        z ∣ Nat.lcmUpto (cut M) := by
  obtain ⟨C,cp,main⟩ := abundant_rows
  refine ⟨C,cp,?_⟩
  filter_upwards [main,base] with M dense hm
  intro F hf
  have allowed (p b j : ℕ) (hp : p.Prime) (hj : j ∈ cofList M F (p^(b+1))) :
      ¬ p ∣ j := hp.coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_left (dvd_pow_self p (by omega : b+1 ≠ 0)) (mem_filter.mp hj).2.1)
  constructor
  · refine ⟨cofList M F,?_,?_⟩
    · intro t yt _ p b hp eq
      subst t
      constructor
      · intro j hj
        exact ⟨allowed p b j hp hj,(mem_filter.mp hj).2.2.1.trans (mono_lcm (by omega))⟩
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hj).2.2.2
    · intro t _ tm p b hp eq
      subst t
      refine ⟨dense F hf p (b+1) hp (by omega) tm,?_⟩
      intro j hj
      exact ⟨(mem_Icc.mp (mem_filter.mp hj).1).2,allowed p b j hp hj⟩
  · have big := hm.1
    have u := dense F hf 3 0 (by norm_num) (by norm_num)
      (by rw [Nat.le_sqrt];norm_num;omega)
    refine ⟨cofList M F 1,by simpa using u,?_⟩
    intro z hz
    obtain ⟨_,_,dv,good⟩ := mem_filter.mp hz
    exact ⟨by simpa using good,dv⟩

end
end Erdos287.Scheme15Completion
