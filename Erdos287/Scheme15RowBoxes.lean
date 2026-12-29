import Erdos287.Scheme15RowBoxBounds
import Erdos287.Scheme15SmoothSupply

/-! The unrestricted and conditioned boxes use a common last-three
factor interval. Each conditioned list embeds into the original list. -/
namespace Erdos287.Scheme15Pool
open Finset Real Filter Scheme15Smooth
noncomputable section
set_option maxHeartbeats 1800000

variable {M q : ℕ} {X : ℝ}

theorem quarter_lower (mp : 0<M) (qp : 0<q)
    (hq : q ≤ ⌊(M:ℝ)^((1:ℝ)/10)⌋₊) (xe : X=(M:ℝ)^((1:ℝ)/4)) :
    X^((1:ℝ)/2) ≤ X/q ∧ X/q ≤ X := by
  have pos : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M from mp)
  have minq : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q from qp)
  have xp : 1 ≤ X := xe.symm ▸ Real.one_le_rpow pos (by norm_num : 0 ≤ (1:ℝ)/4)
  have a : (q:ℝ) ≤ X^((1:ℝ)/2) := by
    rw [xe,← rpow_mul (by positivity)]
    exact ((Nat.cast_le.mpr hq).trans (Nat.floor_le (by positivity))).trans
      (Real.rpow_le_rpow_of_exponent_le pos (by norm_num))
  refine ⟨(le_div_iff₀ (by positivity : 0 < (q:ℝ))).mpr ?_,
    div_le_self (zero_le_one.trans xp) minq⟩
  have nn := zero_le_one.trans xp
  refine (mul_le_mul_of_nonneg_left a (Real.rpow_nonneg nn _)).trans ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le xp),show (1:ℝ)/2 + 1/2 = 1 by norm_num,
    Real.rpow_one]

theorem boxes :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ M : ℕ in atTop, ∃ A B : Finset ℕ, SupplyBox M 1 c A B ∧
      ∀ p k : ℕ, p.Prime → p^(k+1) ≤ ⌊(M:ℝ)^((1:ℝ)/10)⌋₊ →
        ∃ E T : Finset ℕ, T ⊆ B ∧ SupplyBox M (p^(k+1)) c E T := by
  obtain ⟨c,hc,main⟩ := uniform_smooth_supply
    (by norm_num : (0:ℝ)<9/10) (by norm_num : (9:ℝ)/10<1) (by norm_num : (0:ℝ)<1/2)
  have freq := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    tendsto_natCast_atTop_atTop
  refine ⟨min c (c^4),lt_min hc (pow_pos hc _),?_⟩
  filter_upwards [eventually_gt_atTop 0,freq.eventually main] with M mp h
  let X := (M:ℝ)^((1:ℝ)/4)
  let L := Nat.lcmUpto ⌊(M:ℝ)^((1:ℝ)/40)⌋₊
  have pos : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M from mp)
  have xp : 1 ≤ X := Real.one_le_rpow pos (by norm_num)
  have small : X^((1:ℝ)/10) = (M:ℝ)^((1:ℝ)/40) := by
    unfold X
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hX : X^((1:ℝ)/2) ≤ X := Real.rpow_le_self_of_one_le xp (by norm_num)
  have supply (Z : ℝ) (zl : X^((1:ℝ)/2) ≤ Z) (zu : Z ≤ X)
      (p r : ℕ) (pp : p.Prime) (hr : r < 2) (rp : p = 2 → r = 1) :
      ∃ S : Finset ℕ, c*Z ≤ S.card ∧ ∀ j ∈ S, 9/10*Z < j ∧ (j:ℝ) < Z ∧
        j%2 = r ∧ ¬ p ∣ j ∧ j ∣ L := by
    obtain ⟨S,s,g⟩ := h Z zl zu p r pp hr rp
    refine ⟨S,s,?_⟩
    intro j hj
    obtain ⟨l,u,a,b,d⟩ := g j hj
    rw [one_mul] at u
    change j ∣ Nat.lcmUpto ⌊X^((1:ℝ)/10)⌋₊ at d
    rw [small] at d
    exact ⟨l,u,a,b,d⟩
  let B := (range (⌊X⌋₊+1)).filter (fun j : ℕ => 9/10*X < j ∧ (j:ℝ) < X ∧ j ∣ L)
  have good (j : ℕ) (hj : j ∈ B) := (mem_filter.mp hj).2
  have sub (j : ℕ) (l : 9/10*X < j) (u : (j:ℝ) < X) (d : j ∣ L) : j ∈ B :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor u.le)),l,u,d⟩
  obtain ⟨A,ca,ea⟩ := supply X hX le_rfl 3 0 (by decide) (by decide) (by decide)
  have ab : A ⊆ B := by
    intro j hj
    obtain ⟨l,u,_,_,dv⟩ := ea j hj
    exact sub j l u dv
  refine ⟨A,B,?_,?_⟩
  · apply box_assemble hc (by decide) (zero_lt_one.trans_le xp) rfl
      (by simpa using ca) (ca.trans (Nat.cast_le.mpr (card_le_card ab)))
    · intro j hj
      obtain ⟨l,u,e,_,_⟩ := ea j hj
      simpa using And.intro l (And.intro u (Nat.even_iff.mpr e))
    · intro j hj
      exact ⟨(good _ hj).1,(good _ hj).2.1⟩
    · intro a ha b hb d hd t ht
      rw [one_mul]
      exact base_dvd mp (good _ (ab ha)).2.2 (good _ hb).2.2 (good _ hd).2.2 (good _ ht).2.2
  intro p k pp cut
  let q := p^(k+1)
  have qp : 0 < q := pow_pos pp.pos _
  obtain ⟨zl,zu⟩ := quarter_lower mp qp cut (show X = (M:ℝ)^((1:ℝ)/4) from rfl)
  let r := if p=2 then 1 else 0
  obtain ⟨E,ce,ee⟩ := supply (X/q) zl zu p r pp (by unfold r;split <;> decide)
    (by intro eq; simp [r,eq])
  obtain ⟨T,ct,et⟩ := supply X hX le_rfl p 1 pp (by decide) (fun _ => rfl)
  refine ⟨E,T,?_,box_assemble hc qp (zero_lt_one.trans_le xp) rfl ce ct ?_ ?_ ?_⟩
  · intro j hj
    obtain ⟨l,u,_,_,dv⟩ := et j hj
    exact sub j l u dv
  · intro j hj
    obtain ⟨l,u,e,_,_⟩ := ee j hj
    refine ⟨l,u,?_⟩
    by_cases two : p=2
    · have mul : 2 ∣ q := by
        unfold q
        rw [two]
        exact dvd_pow_self _ (Nat.succ_ne_zero k)
      exact even_iff_two_dvd.mpr (mul.trans (dvd_mul_right _ _))
    · exact Even.mul_left (Nat.even_iff.mpr (by simpa [r,two] using e)) _
  · intro j hj
    exact ⟨(et _ hj).1,(et _ hj).2.1⟩
  · intro a ha b hb d hd t ht
    obtain ⟨_,_,_,na,da⟩ := ee a ha
    obtain ⟨_,_,_,nb,db⟩ := et b hb
    obtain ⟨_,_,_,nd,dd⟩ := et d hd
    obtain ⟨_,_,_,nt,dt⟩ := et t ht
    exact product_dvd mp pp cut ⟨k,rfl⟩ na nb nd nt da db dd dt

end
end Erdos287.Scheme15Pool
