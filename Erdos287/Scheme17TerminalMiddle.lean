import Erdos287.Scheme17TerminalScale

/-! Scheme 16's intermediate clearing lists require only M ≤ N³.
Each selected prime-power correction avoids multiples of d. -/
namespace Erdos287.Scheme17Terminal
open Finset Real Filter Scheme14 Scheme14Digit Scheme15Completion Scheme15Row
open Scheme16Pin (Core Quiet row middle AllReady Ample row_ready Ready)
open Scheme15Neighbor
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem abundant :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ d W : ℕ, Scale M d W →
      ∀ (p b : ℕ), p.Prime → cut W < p^(b+1) → p^(b+1) ≤ Nat.sqrt M →
      M/(p^(b+1)) ≤ C*(row M W (p^(b+1))).card := by
  obtain ⟨c,hc,h⟩ := Scheme16PinSupply.lcm_supply
    (by norm_num : (0:ℝ)<3/4) (by norm_num : (3:ℝ)/4<1)
  obtain ⟨C,hC⟩ := exists_nat_gt (2/c)
  obtain ⟨L,hL⟩ := eventually_atTop.mp h
  have cp : 0<C := Nat.cast_pos.mp (lt_trans (by positivity) hC)
  refine ⟨C,cp,?_⟩
  filter_upwards [base, (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L,
    Scheme15Neighbor.uniform (show 0<c/8 by positivity)] with M hm sup bound
  intro d W sc p b hp lt ht
  let t := p^(b+1)
  have pt : 0<t := pow_pos hp.pos (b+1)
  have mt := ht.trans (Nat.sqrt_le_self M)
  have big : 1 ≤ (M:ℝ) := by exact_mod_cast pt.trans_le mt
  have pos : 0 < (t:ℝ) := by positivity
  have sq : (t:ℝ) ≤ √M := (Real.le_sqrt pos.le (by positivity)).mpr
    (by exact_mod_cast Nat.le_sqrt'.mp ht)
  let Z := (M:ℝ)/t
  have zl : (M:ℝ)^((1:ℝ)/2) ≤ Z := by
    rw [← Real.sqrt_eq_rpow]
    exact (le_div_iff₀ pos).mpr ((mul_le_mul_of_nonneg_left sq (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity)))
  have zu : Z ≤ M := div_le_self (by positivity) (by exact_mod_cast pt)
  have z1 := (Real.one_le_rpow big (by norm_num : (0:ℝ)≤1/2)).trans zl
  let r := if p=2 then 1 else 0
  obtain ⟨S,sz,good⟩ := hL Z (sup.trans (by rwa [← Real.sqrt_eq_rpow] at zl))
    p r hp (by unfold r;split <;> norm_num) (by intro e; simp [r,e])
  have smooth : ⌊Z^((1:ℝ)/30)⌋₊ ≤ cut W := by
    apply Nat.floor_mono
    have cmp : Z ≤ (W:ℝ)^3 := zu.trans (by exact_mod_cast sc.smooth)
    refine (Real.rpow_le_rpow (by linarith) cmp (by norm_num : (0:ℝ) ≤ 1/30)).trans ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  let N := ⌊Z⌋₊+1
  have nz : Z < N := by simpa [N] using Nat.lt_floor_add_one Z
  have nu : (N:ℝ) ≤ 2*Z := by
    simp only [N,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans z1),z1]
  have nl : (M:ℝ)^((1:ℝ)/5) ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le big (by norm_num : (1:ℝ)/5 ≤ 1/2)).trans (zl.trans nz.le)
  have inside (j : ℕ) (hj : j ∈ S) :
      j ∈ range N ∧ 0<j ∧ M+4≤2*(t*j) ∧ t*j<M ∧ Even (t*j) ∧
      t.Coprime j ∧ j ∣ Nat.lcmUpto (cut W) := by
    obtain ⟨l,u,e,nd,dv⟩ := good j hj
    rw [one_mul] at u
    have uj := u.trans nz
    have lj : 0 < (j:ℝ) := by linarith only [l,z1]
    have l' : 3*Z < 4*(j:ℝ) := by linarith only [l]
    rw [show 3*Z = 3*M/(t:ℝ) by unfold Z; ring] at l'
    have a := (div_lt_iff₀ pos).mp l'
    rw [mul_assoc,mul_comm (j:ℝ)] at a
    have g := (lt_div_iff₀ pos).mp u
    rw [mul_comm] at g
    refine ⟨mem_range.mpr (by exact_mod_cast uj),Nat.cast_pos.mp lj,
      by have : 3*M < 4*(t*j) := by exact_mod_cast a
         have := hm.1; omega,by exact_mod_cast g,?_,
      (hp.coprime_iff_not_dvd.mpr nd).pow_left _,dv.trans (mono_lcm smooth)⟩
    by_cases q : p=2
    · have m : 2 ∣ t := by
        unfold t
        rw [q]
        exact dvd_pow_self _ (by omega : b+1 ≠ 0)
      exact even_iff_two_dvd.mpr (m.trans (dvd_mul_right _ _))
    · exact Even.mul_left (Nat.even_iff.mpr (by simpa [r,q] using e)) _
  let D := fun s : Bool => S.filter (fun j => huge M (form t j s))
  have bd (s : Bool) : ((D s).card:ℝ) ≤ c/4*Z := by
    refine le_trans (bound t N pt mt nl s (D s) ?_ ?_) ?_
    · intro j hj
      exact (inside j (mem_filter.mp hj).1).1
    · intro j hj
      obtain ⟨js,jd⟩ := mem_filter.mp hj
      obtain ⟨_,_,l,u,e,_⟩ := inside j js
      have m := hm.1
      refine ⟨?_,?_,jd⟩ <;> unfold form <;> split <;> omega
    · linarith only [mul_le_mul_of_nonneg_left nu hc.le]
  have keep : S ⊆ row M W t ∪ (D false ∪ D true) := by
    intro j hj
    by_cases ex : j ∈ D false ∪ D true
    · exact mem_union_right _ ex
    obtain ⟨_,pj,l,u,e,co,dv⟩ := inside j hj
    have whole := co.mul_dvd_of_dvd_of_dvd (member_lcm pt ht) (dv.trans (mono_lcm (lt.le.trans ht)))
    have jl : j ≤ M/t := (Nat.le_div_iff_mul_le pt).mpr (by rw [mul_comm];exact u.le)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨pj,jl⟩,co,dv,l,u,whole,e,?_,?_⟩)
    · exact fun f => ex (mem_union_left _ (mem_filter.mpr ⟨hj,f⟩))
    · exact fun f => ex (mem_union_right _ (mem_filter.mpr ⟨hj,f⟩))
  have count : (S.card:ℝ) ≤ (row M W t).card + (((D false).card:ℝ)+(D true).card) := by
    exact_mod_cast (card_le_card keep).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have lower : c*Z ≤ 2*((row M W t).card:ℝ) := by
    linarith only [sz,count,bd false,bd true]
  have den : Z ≤ C*((row M W t).card:ℝ) := by
    have v := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hC).le (zero_le_one.trans z1)
    linarith only [v,mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α:=ℝ) C)]
  have endp : ((M/t:ℕ):ℝ) ≤ C*((row M W t).card:ℝ) :=
    Nat.cast_div_le.trans den
  exact_mod_cast endp


open ArithmeticFunction hiding log

variable {M d W C : ℕ} {U : ℕ → Finset ℕ}
theorem middle_clear (sc : Scale M d W) (h : AllReady C M W U) {A : Finset ℕ}
    (safe : ∀ z ∈ middle M W U, Safe M A z)
    (den : (mass A).den ∣ Nat.lcmUpto (Nat.sqrt M)) :
    ∃ D ⊆ middle M W U, (mass (A \ D)).den ∣ Nat.lcmUpto (cut W) ∧ ∀ z ∈ D, ¬ d ∣ z := by
  have u : Lists A M (cut W) (Nat.sqrt M) U := by
    intro t l r p b hp eq
    constructor
    · intro j hj
      obtain ⟨co,dv,_⟩ := (mem_filter.mp ((h t l r).1 hj)).2
      rw [eq] at co
      exact ⟨hp.coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_left (dvd_pow_self p (by omega : b+1 ≠ 0)) co),
        dv.trans (mono_lcm (by omega))⟩
    intro z hz
    exact safe z (mem_biUnion.mpr ⟨t,mem_Ioc.mpr ⟨l,r⟩,hz⟩)
  have cov : Coverage (cut W) (Nat.sqrt M) U (fun t => (U t).card) :=
    fun t l r => (h t l r).2.2
  obtain ⟨D,_,hits,_,clean⟩ := descent u cov (fun _ hz _ => hz) den
  refine ⟨D,?_,clean,?_⟩
  · intro z hz
    obtain ⟨t,l,r,_,_,_,_,member⟩ := hits z hz
    exact mem_biUnion.mpr ⟨t,mem_Ioc.mpr ⟨l,r⟩,member⟩
  intro z hz
  obtain ⟨t,l,r,p,b,hp,eq,member⟩ := hits z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp member
  exact sc.avoid t p b j hp eq (mem_filter.mp ((h t l r).1 hj)).2.2.1

theorem middle_supply :
    ∃ C : ℕ, ∀ᶠ M : ℕ in atTop, ∀ d W, Scale M d W → ∃ U, AllReady C M W U := by
  obtain ⟨C,cp,good⟩ := abundant
  refine ⟨C,?_⟩
  filter_upwards [good,row_ready cp] with M h i d W sc
  have dense : Ample C M W := h d W sc
  choose U ok using i W dense
  exact ⟨U,ok⟩

end
end Erdos287.Scheme17Terminal
