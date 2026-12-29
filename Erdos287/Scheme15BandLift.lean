import Erdos287.Scheme15BandGrid
namespace Erdos287.Scheme15Band
open Real Finset Filter Scheme14 Scheme14Digit Scheme15Completion
noncomputable section
set_option maxHeartbeats 1800000
variable {W D r : ℕ} {a : ℝ}

theorem lift_prime (g : Grid W D a) (dp : 0<D) (baseD : Nat.lcmUpto (cut W) ∣ D)
    (wp : 0<W) (hr : r.Prime) (nd : ¬r∣D) (short : (W:ℝ)/r ≤ cut W)
    (fill : Fill r ((W:ℝ)/r)) : Grid W (r*D) (a+2/r) := by
  have : Fact r.Prime := ⟨hr⟩
  have rp := hr.pos
  have rr : 0 < (r:ℝ) := by positivity
  have ww : 0 < (W:ℝ) := by positivity
  intro ξ d xl xh
  obtain ⟨m,hm⟩ := (grid (Nat.mul_pos rp dp)).mp d
  have nz : (D : ZMod r) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff]; exact nd
  obtain ⟨U,mem,ev⟩ := fill ((m:ZMod r)/D)
  have info (j) (hj : j ∈ U) :
      0<j ∧ j≤cut W ∧ W<2*(r*j) ∧ r*j<W := by
    obtain ⟨l,u⟩ := mem j hj
    have jp : 0 < (j:ℝ) := by linarith only [l,div_pos ww rr]
    rw [div_lt_iff₀ rr,mul_assoc,mul_comm (j:ℝ)] at l
    have v := (lt_div_iff₀ rr).mp u
    rw [mul_comm] at v
    exact ⟨Nat.cast_pos.mp jp,by exact_mod_cast u.le.trans short,by exact_mod_cast l,
      by exact_mod_cast v⟩
  have dv (j) (hj : j ∈ U) : j ∣ D :=
    (member_lcm (info j hj).1 (info j hj).2.1).trans baseD
  obtain ⟨w,hw,eq⟩ := weighted_row hr rp dp dv (fun j hj e => nd (e.trans (dv j hj)))
  rw [ev,mul_div_cancel₀ _ nz] at eq
  have congr : (r:ℤ) ∣ m-w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,eq,sub_self]
  obtain ⟨k,hk⟩ := congr
  let T := sites r U
  have dec : (ξ-mass T).den ∣ D := by
    refine (grid dp).mpr ⟨k,?_⟩
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne_zero : (r:ℚ) ≠ 0)
    rw [← mul_assoc,← Nat.cast_mul,mul_sub,hm,show ((r*D:ℕ):ℚ)*mass T=w from hw]
    exact_mod_cast hk
  have cost : (mass T:ℝ) ≤ 2/r := by
    have sz : (T.card:ℝ) ≤ (W:ℝ)/r := by
      have sub : U ⊆ Ioc 0 ⌊(W:ℝ)/r⌋₊ := fun j hj =>
        mem_Ioc.mpr ⟨(info j hj).1,Nat.le_floor (mem _ hj).2.le⟩
      have b := (show T.card ≤ U.card from card_image_le).trans (card_le_card sub)
      rw [Nat.card_Ioc,Nat.sub_zero] at b
      exact (Nat.cast_le.mpr b).trans (Nat.floor_le (by positivity))
    rw [cast_mass]
    calc
      _ ≤ ∑ _ ∈ T, (2:ℝ)/W := by
        apply sum_le_sum
        intro n hn
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
        have v : (W:ℝ)<2*↑(r*j:ℕ) := by exact_mod_cast (info j hj).2.2.1
        rw [div_le_div_iff₀ (by have := (info j hj).1; positivity) ww]
        linarith only [v]
      _ = (T.card:ℝ)*(2/W) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ((W:ℝ)/r)*(2/W) := mul_le_mul_of_nonneg_right sz (by positivity)
      _ = _ := by field_simp
  have nn : 0 ≤ (mass T:ℝ) := by rw [cast_mass]; exact sum_nonneg (fun _ _ => by positivity)
  obtain ⟨S,sd,es⟩ := g _ dec (by rw [Rat.cast_sub];linarith) (by rw [Rat.cast_sub];linarith)
  have dis : Disjoint T S := by
    refine disjoint_left.mpr ?_
    intro n hn sn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    exact nd ((dvd_mul_right _ _).trans (sd _ sn).2.2)
  refine ⟨T ∪ S,?_,?_⟩
  · intro n hn
    rcases mem_union.mp hn with u|u
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp u
      exact ⟨(info j hj).2.2.1,(info j hj).2.2.2,Nat.mul_dvd_mul_left _ (dv j hj)⟩
    exact ⟨(sd n u).1,(sd n u).2.1,(sd n u).2.2.trans (dvd_mul_left _ _)⟩
  rw [show mass (T ∪ S) = mass T + mass S from sum_union dis,es,add_sub_cancel]

end
end Erdos287.Scheme15Band
