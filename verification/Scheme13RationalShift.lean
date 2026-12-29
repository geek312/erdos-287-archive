import Erdos287.Scheme13Strip

/-! Rational shifts for the actual residues chosen by the signed-row
construction. The equivalence acts on prime candidates, including any
integer above zero. No inverse of a slope is chosen. -/
namespace Erdos287.Scheme13RationalShift
open Finset Erdos287GapTheory.AffineSieve LocalModel
open Scheme11Grouped Scheme13Strip
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A d e : ι → ℕ}
  {P T t : ℕ} {i j : ι}

/-- A common rational numerator on all the moduli from site j. -/
def shifted (a c q p : ℕ) : Prop := c*p+a ≡ c [MOD q]

lemma shift_iff {a c q n : ℕ} (ha : q.Coprime a) :
    shifted a c q (a*n+1) ↔ q ∣ c*n+1 := by
  unfold shifted
  rw [show c*(a*n+1)+a=a*(c*n+1)+c by ring,Nat.add_modEq_right_iff]
  exact ⟨ha.dvd_of_dvd_mul_left,fun h => h.trans (dvd_mul_left _ _)⟩

omit [Fintype ι] [DecidableEq ι] in
lemma unit (s : System A P) (i : ι) {u : ℕ} (hu : u.Coprime P) : u.Coprime (A i) := by
  apply Nat.coprime_of_dvd
  intro p hp hl hr
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hl (s.fixed i p hp hr)) hu

theorem incidence (s : System A P) (ne : i ≠ j) (hd : d ∈ marked T P i j)
    (he : e ∈ marked T P i j) (ht : 0 < t) (ok : allowed d e P t) (n : ℕ) :
    form A i n ≡ res A d e i j P t [MOD A i * modulus d e P t] ↔
      cell A d e j P t n := by
  have v := (match_row s ne hd he ht ok).2.2 n n (fun _ => (1:ℝ))
  rw [row,Icc_self,Nat.Ioc_succ_singleton] at v
  by_cases m : cell A d e j P t n <;>
    by_cases a : form A i n ≡ res A d e i j P t [MOD A i * modulus d e P t]
  · exact iff_of_true a m
  · have z : ¬ A i*n+1 ≡ res A d e i j P t [MOD A i*modulus d e P t] := a
    simp [Finset.filter_singleton,m,z] at v
  · have z : A i*n+1 ≡ res A d e i j P t [MOD A i*modulus d e P t] := a
    simp [Finset.filter_singleton,m,z] at v
  · exact iff_of_false a m

theorem at_base (s : System A P) (ne : i ≠ j) (hd : d ∈ marked T P i j)
    (he : e ∈ marked T P i j) (ht : 0 < t) (ok : allowed d e P t) :
    res A d e i j P t ≡ 1 [MOD A i * P] := by
  obtain ⟨d₀,d₁,d₂⟩ := mem_filter.mp hd
  obtain ⟨e₀,e₁,e₂⟩ := mem_filter.mp he
  obtain ⟨_,v,_,_,law⟩ := cell_crt s d₀ e₀ ne (by simp [lcms,d₁,e₁])
    (by simp [lcms,d₂,e₂]) ht ok
  have cv := (law v).mpr (Nat.ModEq.refl _)
  have z := (incidence s ne hd he ht ok v).mpr cv
  have h : A i * P ∣ A i * modulus d e P t := Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
  refine (z.symm.of_dvd h).trans ?_
  simpa [form] using (Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left (A i) cv.1)).add_right 1

def shifts (A d e : ι → ℕ) (i j : ι) (P t p : ℕ) : Prop :=
  p ≡ 1 [MOD A i * P] ∧ (∀ a, shifted (A i) (A a) (lcms d e a) p) ∧
    shifted (A i) (A j) t p

theorem residue_law (s : System A P) (ne : i ≠ j) (hd : d ∈ marked T P i j)
    (he : e ∈ marked T P i j) (ht : 0 < t) (ok : allowed d e P t)
    {p : ℕ} (hp : 0 < p) :
    p ≡ res A d e i j P t [MOD A i*modulus d e P t] ↔ shifts A d e i j P t p := by
  by_cases h : p ≡ 1 [MOD A i * P]
  · obtain ⟨u,hu⟩ := h.symm.dvd'
    have pe : p = form A i (P*u) := by unfold form; rw [← mul_assoc,← hu]; omega
    rw [pe,incidence s ne hd he ht ok]
    have cp := (modulus_specs (v:=(d,e)) (mem_filter.mp hd).1 (mem_filter.mp he).1 ok.1).2.2.1
    have cop (a : ι) : (lcms d e a).Coprime (A i) :=
      unit s i (cp.of_dvd_left (dvd_prod_of_mem (lcms d e) (mem_univ a)))
    have pr : form A i (P*u) ≡ 1 [MOD A i * P] := by rw [← pe]; exact h
    unfold cell shifts
    rw [and_iff_right (dvd_mul_right P u), and_iff_right pr]
    simp only [form,shift_iff (unit s i ok.2.1)]
    exact and_congr (forall_congr' (fun a => (shift_iff (cop a)).symm)) Iff.rfl
  · refine iff_of_false (fun v => h ?_) (fun v => h v.1)
    exact (v.of_dvd (Nat.mul_dvd_mul_left (A i) (dvd_mul_right P _))).trans
      (at_base s ne hd he ht ok)

def background (A d e : ι → ℕ) (i : ι) (P p : ℕ) : Prop :=
  p ≡ 1 [MOD A i * P] ∧ ∀ a, shifted (A i) (A a) (lcms d e a) p

def delta (A d e : ι → ℕ) (i j : ι) (P x t : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE x,
    ((if background A d e i P p ∧ t ∣ A j*(p-1)+A i then (1:ℝ) else 0) -
      1/(A i * modulus d e P t).totient)

lemma shifted_dvd {a c p q : ℕ} (hp : 0 < p) :
    shifted a c q p ↔ q ∣ c*(p-1)+a := by
  unfold shifted
  rw [show c*p+a=c*(p-1)+a+c by
    calc
      c*p+a = c*((p-1)+1)+a := by rw [Nat.sub_add_cancel hp]
      _ = _ := by ring,Nat.add_modEq_right_iff]

theorem error_identity (s : System A P) (ne : i ≠ j) (hd : d ∈ marked T P i j)
    (he : e ∈ marked T P i j) (ht : 0 < t) (ok : allowed d e P t) (x : ℕ) :
    Scheme13Endpoint.error x (A i*modulus d e P t) (res A d e i j P t) =
      delta A d e i j P x t := by
  have hc := (match_row s ne hd he ht ok).2.1
  have id := OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1.residue_sum
    x _ (ZMod.unitOfCoprime _ hc)
  rw [ZMod.coe_unitOfCoprime] at id
  unfold Scheme13Endpoint.error delta
  rw [← id]
  apply sum_congr rfl
  intro p h
  have hp := (Nat.prime_of_mem_primesLE h).pos
  simp only [ZMod.natCast_eq_natCast_iff, residue_law s ne hd he ht ok hp,
    shifts,background,shifted_dvd hp,and_assoc]

theorem independent (s : System A P) (ne : i ≠ j) (hd : d ∈ marked T P i j)
    (he : e ∈ marked T P i j) (ht : 0 < t) (ok : allowed d e P t)
    {p : ℕ} (hp : 0 < p) :
    p ≡ res A d e i j P t [MOD A i * modulus d e P t] ↔
    p ≡ res A d e i j P 1 [MOD A i * (P * jointMod (d,e))] ∧
      t ∣ A j * (p-1) + A i := by
  have ok' : allowed d e P 1 := ⟨ok.1, Nat.coprime_one_left _, Nat.coprime_one_left _⟩
  rw [residue_law s ne hd he ht ok hp]
  have z := residue_law s ne hd he one_pos ok' hp
  rw [show modulus d e P 1 = P * jointMod (d,e) by simp [modulus]] at z
  rw [z]
  simp only [shifts,shifted_dvd hp,one_dvd,and_true,and_assoc]

/-- After conditioning on the small modulus, the only dependence
on t is through a single divisibility test and its local mean. -/
def centered (A d e : ι → ℕ) (i j : ι) (P x t : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (background A d e i P),
    ((if t ∣ A j * (p-1) + A i then (1:ℝ) else 0) - 1/t.totient)

lemma phi (s : System A P) (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j)
    (ok : allowed d e P t) :
    (A i * modulus d e P t).totient = (A i * modulus d e P 1).totient * t.totient := by
  have ok' : allowed d e P 1 := ⟨ok.1, Nat.coprime_one_left _, Nat.coprime_one_left _⟩
  have d₀ := (mem_filter.mp hd).1
  have e₀ := (mem_filter.mp he).1
  rw [totient_split s d₀ e₀ ok,totient_split s d₀ e₀ ok',Nat.totient_one,mul_one]
  simp only [mul_assoc]

theorem conditional_center (s : System A P) (ne : i ≠ j) (hd : d ∈ marked T P i j)
    (he : e ∈ marked T P i j) (ht : 0 < t) (ok : allowed d e P t) (x : ℕ) :
    Scheme13Endpoint.error x (A i*modulus d e P t) (res A d e i j P t) =
      centered A d e i j P x t +
      Scheme13Endpoint.error x (A i*modulus d e P 1) (res A d e i j P 1) / t.totient := by
  have ok' : allowed d e P 1 := ⟨ok.1, Nat.coprime_one_left _, Nat.coprime_one_left _⟩
  rw [error_identity s ne hd he ht ok,error_identity s ne hd he one_pos ok']
  unfold centered delta
  rw [sum_filter, sum_div, ← sum_add_distrib,phi s hd he ok, Nat.cast_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : background A d e i P p
  · simp only [h,if_true,true_and,one_dvd,div_mul_eq_div_div]
    ring
  · simp only [h,if_false,false_and,div_mul_eq_div_div]
    ring

end
end Erdos287.Scheme13RationalShift
