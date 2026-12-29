import Erdos287.Scheme19UpperAsymptotic
import Erdos287.Scheme19APSiteSharp

namespace Erdos287.Scheme19Upper
open Scheme18AP Scheme19AP
open Finset Real Filter Scheme17Prune
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000

/- Adapt the common-content normalization and lcm argument from
Scheme19APSiteSharp, keeping the additional ratio condition throughout. -/
theorem ap_radix_lcm {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x y A B L : ℕ, x < y → 0 < A → 0 < B → B = m*A → 0 < L →
    (∀ i < m, ∀ j < m, x + A*i < y + B*j ∧ y+B*j-(x+A*i) ∣ x+A*i) →
    (∀ i < m, ∀ j < m, y+B*j-(x+A*i) ∣ L) →
    log ((y-x:ℕ):ℝ) + (1/2-ε)*(m:ℝ)^4 ≤ log L := by
  filter_upwards [ap_radix_common_lower ep,eventually_gt_atTop 0] with m cubic mp
  intro x y A B L xy ap bp digit lp edges covered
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
  obtain ⟨l,hl⟩ := gd.trans (show y-x ∣ L by simpa using covered 0 mp 0 mp)
  have ll : 0 < l := Nat.pos_of_mul_pos_left (show 0 < g*l by rwa [←hl])
  have common (z : ℕ × ℕ) (h : z ∈ pairs m) : R.h z ∣ l := by
    have hh := covered z.1 (mem_range.mp (mem_product.mp h).1)
      z.2 (mem_range.mp (mem_product.mp h).2)
    rw [hu,hv,ha,hb,mul_assoc,mul_assoc,←Nat.left_distrib,←Nat.left_distrib,←Nat.mul_sub,hl] at hh
    exact (Nat.mul_dvd_mul_iff_left gp).mp hh
  have ratio : R.B = m*R.A := by
    change b = m*a
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [←hb,digit,ha,mul_left_comm]
  have c := cubic R ratio l ll common
  have eq : y-x = g*R.h (0,0) := by simp [R,hu,hv,Nat.mul_sub]
  have pos : 0 < R.h (0,0) := R.pos _ (mem_product.mpr ⟨mem_range.mpr mp,mem_range.mpr mp⟩)
  rw [eq,hl,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  linarith

theorem ap_radix_to_site {m x A Z y : ℕ} {ε : ℝ} (mp : 0 < m) (xy : x < y)
    (z : ∀ i < m, x+A*i ≤ Z)
    (lp : 0 < rowLcm x A m)
    (h : log ((y-x:ℕ):ℝ)+(1/2-ε)*(m:ℝ)^4 ≤ log (rowLcm x A m)) :
    (1/2-ε)*(m:ℝ)^3 ≤ log Z := by
  have ub : rowLcm x A m ≤ Z^m := by
    calc
      _ ≤ ∏ i ∈ range m, (x+A*i) := Nat.le_of_dvd (by
            apply prod_pos
            intro i hi
            exact Nat.pos_of_dvd_of_pos (dvd_lcm (f:=fun j => x+A*j) hi) lp) (lcm_dvd_prod _ _)
      _ ≤ ∏ _i ∈ range m, Z :=
        prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => z i (mem_range.mp hi))
      _ = _ := by simp
  have ll := Real.log_le_log (show (0:ℝ) < rowLcm x A m by positivity)
    (show (rowLcm x A m:ℝ) ≤ (Z:ℝ)^m by exact_mod_cast ub)
  rw [log_pow] at ll
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  linarith [log_nonneg (show 1 ≤ ((y-x:ℕ):ℝ) by exact_mod_cast Nat.sub_pos_of_lt xy)]

theorem ap_radix_both_sites {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x y A B Z W : ℕ, 0 < x → x < y → 0 < A → 0 < B → B = m*A →
    (∀ i < m, ∀ j < m, x + A*i < y + B*j ∧ y+B*j-(x+A*i) ∣ x+A*i) →
    (∀ i < m, x+A*i ≤ Z) → (∀ j < m, y+B*j ≤ W) →
    (1/2-ε)*(m:ℝ)^3 ≤ log Z ∧ (1/2-ε)*(m:ℝ)^3 ≤ log W := by
  filter_upwards [ap_radix_lcm ep,eventually_gt_atTop 0] with m h mp
  intro x y A B Z W xp xy a b digit edges z w
  have vl : 0 < rowLcm x A m := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr (fun i _ => by positivity))
  have wr : 0 < rowLcm y B m := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr (fun j _ => by have : 0 < y := by omega
                                        positivity))
  have v := h x y A B _ xy a b digit vl edges (fun i hi j hj =>
    (edges i hi j hj).2.trans (dvd_lcm (mem_range.mpr hi)))
  have u := h x y A B _ xy a b digit wr edges (fun i hi j hj => by
    obtain ⟨less,dvd⟩ := edges i hi j hj
    have dv := dvd_add dvd (dvd_refl (y+B*j-(x+A*i)))
    rw [Nat.add_sub_of_le less.le] at dv
    exact dv.trans (dvd_lcm (mem_range.mpr hj)))
  refine ⟨ap_radix_to_site mp xy z vl v,?_⟩
  apply ap_radix_to_site (y:=y+1) mp (by omega) w wr
  rw [Nat.add_sub_cancel_left,Nat.cast_one,log_one,zero_add]
  linarith only [u,log_nonneg (show 1 ≤ ((y-x:ℕ):ℝ) by exact_mod_cast Nat.sub_pos_of_lt xy)]
end
end Erdos287.Scheme19Upper
