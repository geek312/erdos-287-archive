import Erdos287.Scheme18APCubic

namespace Erdos287.Scheme18AP
open Finset Real Filter Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000



/-- Every positive ordered pair of APs can be normalized. No scale or
upper bound on either step is needed. -/
theorem ap_common_height :
    ∀ᶠ m : ℕ in atTop, ∀ x y A B L : ℕ, x < y → 0 < A → 0 < B → 0 < L →
    (∀ i < m, ∀ j < m, x + A*i < y + B*j ∧ y+B*j-(x+A*i) ∣ x+A*i) →
    (∀ i < m, x + A*i ∣ L) →
    log ((y-x:ℕ):ℝ) + (m:ℝ)^3/10 ≤ log L := by
  filter_upwards [cubic_AP,eventually_gt_atTop 0] with m cubic mp
  intro x y A B L xy ap bp lp edges left
  let g := Nat.gcd (Nat.gcd A B) (y-x)
  have ga : g ∣ A := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have gb : g ∣ B := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have gd : g ∣ y-x := Nat.gcd_dvd_right _ _
  have gp := Nat.pos_of_dvd_of_pos ga ap
  have gx : g ∣ x := gd.trans (by simpa using (edges 0 mp 0 mp).2)
  have gy : g ∣ y := by
    have h := dvd_add gx gd
    rwa [Nat.add_sub_of_le xy.le] at h
  obtain ⟨a,ha⟩ := ga
  obtain ⟨b,hb⟩ := gb
  obtain ⟨u,hu⟩ := gx
  obtain ⟨v,hv⟩ := gy
  have prim (p : ℕ) (hp : p.Prime) (pa : p ∣ a) (pb : p ∣ b) (pd : p ∣ v-u) : False := by
    have dd : g*p ∣ g := by
      apply Nat.dvd_gcd
      · exact Nat.dvd_gcd (ha.symm ▸ Nat.mul_dvd_mul_left g pa)
          (hb.symm ▸ Nat.mul_dvd_mul_left g pb)
      rw [hu,hv,←Nat.mul_sub];exact Nat.mul_dvd_mul_left g pd
    have h := Nat.le_of_dvd gp dd
    nlinarith [hp.two_le]
  have se (i j : ℕ) (hi : i < m) (hj : j < m) :
      u+a*i < v+b*j ∧ v+b*j-(u+a*i) ∣ u+a*i := by
    have hh := edges i hi j hj
    rw [hu,hv,ha,hb,mul_assoc,mul_assoc,←Nat.left_distrib,←Nat.left_distrib,←Nat.mul_sub] at hh
    exact ⟨(Nat.mul_lt_mul_left gp).mp hh.1,(Nat.mul_dvd_mul_iff_left gp).mp hh.2⟩
  have edge (z : ℕ × ℕ) (h : z ∈ pairs m) : u+a*z.1 < v+b*z.2 ∧ v+b*z.2-(u+a*z.1) ∣ u+a*z.1 :=
    se z.1 z.2 (mem_range.mp (mem_product.mp h).1) (mem_range.mp (mem_product.mp h).2)
  let R : Rows m := {
    x := u, y := v, A := a, B := b, h := fun z => v+b*z.2-(u+a*z.1)
    a := Nat.pos_of_mul_pos_left (show 0 < g*a by rwa [←ha])
    b := Nat.pos_of_mul_pos_left (show 0 < g*b by rwa [←hb])
    prim := prim
    pos := fun z h => Nat.sub_pos_of_lt (edge z h).1
    gap := fun z h => Nat.add_sub_of_le (edge z h).1.le
    good := fun z h => (edge z h).2 }
  obtain ⟨l,hl⟩ := (show g ∣ L from (show g ∣ x from ⟨u,hu⟩).trans
    (by simpa using left 0 mp))
  have ll : 0 < l := Nat.pos_of_mul_pos_left (show 0 < g*l by rwa [←hl])
  have common (z : ℕ × ℕ) (h : z ∈ pairs m) : R.h z ∣ l := by
    apply (R.good z h).trans
    apply (Nat.mul_dvd_mul_iff_left gp).mp
    change g*(u+a*z.1) ∣ g*l
    rw [Nat.left_distrib,←mul_assoc,←ha,←hu,←hl]
    exact left _ (mem_range.mp (mem_product.mp h).1)
  have c := cubic R l ll common
  have eq : y-x = g*R.h (0,0) := by simp [R,hu,hv,Nat.mul_sub]
  have pos : 0 < R.h (0,0) := R.pos _ (mem_product.mpr ⟨mem_range.mpr mp,mem_range.mpr mp⟩)
  rw [eq,hl,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  linarith

end
end Erdos287.Scheme18AP

