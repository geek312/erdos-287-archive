import Erdos287.Scheme11GroupedSieve

/-!
# Exact progression cells for mass and one marked prime

Both transforms use one and the same residue class before dilation.
The zero branch treats collisions before any analytic estimate.
The expansion holds for every support subset, including the marked one.
-/

namespace Erdos287.Scheme11Single
open Finset Erdos287GapTheory.AffineSieve LocalModel
open Scheme11Grouped (System separated prime presieve)
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → ℕ} {P T n : ℕ} {i : ι} {d e : ι → ℕ}

def cell (A d e : ι → ℕ) (P n : ℕ) : Prop :=
  P ∣ n ∧ ∀ x, lcms d e x ∣ form A x n

def row (A d e : ι → ℕ) (P L U : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ (Icc L U).filter (cell A d e P), f n

omit [Fintype ι] [DecidableEq ι] in
theorem cell_compatible (s : System A P) (h : cell A d e P n) :
    compatible (lcms d e) := by
  intro x y ne
  exact ((separated s h.1 ne).of_dvd_left (h.2 x)).of_dvd_right (h.2 y)

private theorem unit_of_dvd {a z : ℕ} (hz : z ∣ a) : (a+1).Coprime z :=
  Nat.coprime_of_dvd fun _ hp u v => hp.not_dvd_one (by simpa using Nat.dvd_sub u (v.trans hz))

private theorem joint_coprime (hd : d ∈ support T P) (he : e ∈ support T P) :
    (jointMod (d,e)).Coprime P := by
  apply Nat.coprime_prod_left_iff.mpr
  intro x _
  exact Nat.coprime_of_dvd fun p hp hi hpP => (hp.dvd_iff_not_coprime.mp hpP)
    ((mem_filter.mp ((lcm_factors hd he x).2 (Nat.mem_primeFactors.mpr
      ⟨hp,hi,(lcm_factors hd he x).1.ne_zero⟩))).2.2).symm

omit [Fintype ι] [DecidableEq ι] in
private theorem dilate {v q a : ℕ} (ha : 0 < a) (L U : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ (Icc L U).filter (fun n => n ≡ v [MOD q]), f (a*n+1)) =
      ∑ p ∈ (Ioc (a*L) (a*U+1)).filter (fun p => p ≡ a*v+1 [MOD a*q]), f p := by
  refine sum_bij (fun n _ => a*n+1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨h,hc⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_left a lo),
      Nat.add_le_add_right (Nat.mul_le_mul_left a hi) 1⟩,(hc.mul_left' a).add_right 1⟩
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel h)
  · intro p hp
    obtain ⟨h,hc⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp h
    have hq : p-1 ≡ a*v [MOD a*q] := by
      apply Nat.ModEq.add_right_cancel' 1
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have dv : a ∣ p-1 := Nat.modEq_zero_iff_dvd.mp
      ((hq.of_dvd (dvd_mul_right a q)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a v)))
    let n := (p-1)/a
    have hn : a*n=p-1 := Nat.mul_div_cancel' dv
    refine ⟨n,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,Nat.ModEq.mul_left_cancel' ha.ne' (hn ▸ hq)⟩,?_⟩
    · apply Nat.le_of_mul_le_mul_left _ ha; rw [hn]; omega
    · apply Nat.le_of_mul_le_mul_left _ ha; rw [hn]; omega
    · rw [hn]; omega

theorem cell_crt (s : System A P) (hd : d ∈ support T P) (he : e ∈ support T P)
    (ok : compatible (lcms d e)) :
    0 < P * jointMod (d,e) ∧ ∃ v < P * jointMod (d,e),
      ∀ n, cell A d e P n ↔ n ≡ v [MOD P * jointMod (d,e)] := by
  let m := lcms d e
  have cp := joint_coprime hd he
  have ai (x : ι) : (A x).Coprime (m x) := by
    apply Nat.coprime_of_dvd
    intro p hp ha hm
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt
      (hm.trans (dvd_prod_of_mem m (mem_univ x))) (s.fixed x p hp ha)) cp
  have qp : 0 < P * ∏ x, m x := Nat.mul_pos s.pos
    (prod_pos fun x _ => Nat.pos_of_ne_zero (lcm_factors hd he x).1.ne_zero)
  obtain ⟨z,hz⟩ := presieved_crt A m cp.symm ai ok
  let : NeZero (P * ∏ x, m x) := ⟨qp.ne'⟩
  refine ⟨qp,z.val,ZMod.val_lt z,?_⟩
  intro u
  change (P ∣ u ∧ ∀ x, m x ∣ form A x u) ↔ u ≡ z.val [MOD P * ∏ x, m x]
  rw [hz,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]

theorem mass_transform (s : System A P) (hd : d ∈ support T P) (he : e ∈ support T P) :
    let M := P * jointMod (d,e)
    (compatible (lcms d e) → ∃ r < M, ∀ L U f,
      row A d e P L U f =
        ∑ n ∈ (Icc L U).filter (fun n => n ≡ r [MOD M]), f n) ∧
    (¬compatible (lcms d e) → ∀ L U f, row A d e P L U f = 0) := by
  intro M
  constructor
  · intro ok
    obtain ⟨_,v,hv,law⟩ := cell_crt s hd he ok
    refine ⟨v,hv,?_⟩
    intro L U f
    unfold row
    simp_rw [law]
    rfl
  · intro h L U f
    have no (n : ℕ) : ¬ cell A d e P n := fun hn => h (cell_compatible s hn)
    simp [row,no]

theorem single_transform (s : System A P) (hd : d ∈ support T P) (he : e ∈ support T P)
    (hi : lcms d e i = 1) :
    let M := A i * (P * jointMod (d,e))
    (compatible (lcms d e) → ∃ r < M, r.Coprime M ∧ ∀ (L U : ℕ) (f : ℕ → ℝ),
      row A d e P L U (fun n => f (form A i n)) =
        ∑ p ∈ (Ioc (A i*L) (A i*U+1)).filter (fun p => p ≡ r [MOD M]), f p) ∧
    (¬compatible (lcms d e) → ∀ L U f, row A d e P L U f = 0) := by
  intro M
  refine ⟨?_,(mass_transform s hd he).2⟩
  intro ok
  obtain ⟨hq,v,_,law⟩ := cell_crt s hd he ok
  have hit := (law v).mpr (Nat.ModEq.refl v)
  have hr : (form A i v).Coprime M := by
    apply Nat.Coprime.mul_right (unit_of_dvd (dvd_mul_right (A i) v))
    apply Nat.Coprime.mul_right (unit_of_dvd (hit.1.trans (dvd_mul_left v (A i))))
    apply Nat.coprime_prod_right_iff.mpr
    intro x _
    by_cases hx : i = x
    · rw [← hx]
      simp [hi]
    exact (separated s hit.1 hx).of_dvd_right (hit.2 x)
  refine ⟨form A i v % M,Nat.mod_lt _ (Nat.mul_pos (s.slope i) hq),?_,?_⟩
  · rw [Nat.Coprime,← Nat.gcd_rec,Nat.gcd_comm]; exact hr
  intro L U f
  unfold row
  simp_rw [law]
  unfold form
  rw [dilate (s.slope i)]
  apply sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro p _
  simp only [Nat.ModEq,Nat.mod_mod,M]

omit [DecidableEq ι] in
theorem transform_identity (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (S : Finset (ι → ℕ))
    (P L U : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc L U, presieve P n * weight A S l n * f n) =
    ∑ d ∈ S, ∑ e ∈ S, l d * l e * row A d e P L U f := by
  simp_rw [quadratic_expansion,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  unfold row
  rw [sum_filter,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [lcm_conditions,cell,lcms,presieve]
  split_ifs <;> simp_all

end
end Erdos287.Scheme11Single
