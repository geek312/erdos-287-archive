import verification.Scheme13LogBV

/-! Adaptive choice of logarithmic saving. A finite union of cutoffs
is legitimate because the number of sites is fixed before x tends to infinity.
All estimates are uniform in the dilation D. -/
namespace Erdos287.Scheme13Adaptive
open Finset Real Filter Erdos287GapTheory ElliottHalberstamConjecture
open Erdos287GapTheory.AffineSieve Scheme13LogBV
open scoped Classical
noncomputable section

def bin (k a j x D q : ℕ) : Prop :=
  D*q ≤ cut ((j:ℝ) + a + 5) x ∧ (k:ℝ)^q.primeFactors.card ≤ (log x)^j

def acceptable (k a x D q : ℕ) : Prop :=
  covered k a x D q ∨ ∃ j ≤ exponent k a, bin k a j x D q

def Saving (k a : ℕ) (p : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ c > (0:ℝ), ∀ x : ℕ, 2 < x → ∀ D : ℕ, 0 < D → ∀ S : Finset ℕ,
    (∀ q ∈ S, Squarefree q) → (∀ q ∈ S, p x D q) →
    (∑ q ∈ S, E x (D*q)*(k:ℝ)^q.primeFactors.card) ≤ c*(x/(log x)^a)

variable {k a : ℕ} {p r : ℕ → ℕ → ℕ → Prop}

theorem Saving.union (h : Saving k a p) (g : Saving k a r) :
    Saving k a (fun x D q => p x D q ∨ r x D q) := by
  obtain ⟨C,hC,e⟩ := h
  obtain ⟨B,hB,z⟩ := g
  refine ⟨C+B,by positivity,?_⟩
  intro x hx D hd S hs hp
  have one := e x hx D hd (S.filter (p x D)) (fun _ hq => hs _ (mem_filter.mp hq).1)
    (fun _ hq => (mem_filter.mp hq).2)
  have two := z x hx D hd (S.filter fun q => ¬p x D q) (fun _ hq => hs _ (mem_filter.mp hq).1)
    (fun _ hq => (hp _ (mem_filter.mp hq).1).resolve_left (mem_filter.mp hq).2)
  rw [add_mul, ← sum_filter_add_sum_filter_not S (p x D)]
  exact add_le_add one two

theorem bin_saving (k a j : ℕ) (ha : 0 < a) : Saving k a (bin k a j) := by
  obtain ⟨C,hC,bv⟩ := log_bv ((j:ℝ)+a) (by positivity)
  refine ⟨C,hC,?_⟩
  intro x hx D hd S hs hbin
  have hqpos (q : ℕ) (hq : q ∈ S) := Nat.mul_pos hd (Nat.pos_of_ne_zero (hs _ hq).ne_zero)
  have h' := dilated_BV_sum hd (Q:=cut ((j:ℝ)+a+5) x) (S:=S)
    (fun q hq => mem_Icc.mpr ⟨hqpos _ hq,(hbin q hq).1⟩)
    (E x) (fun l hl => count_error_minorant (mem_Icc.mp hl).1)
  have L : 0 < log x := zero_lt_one.trans_le (Scheme13LogBV.log_one hx)
  calc
    _ ≤ ∑ q ∈ S, E x (D*q)*(log x)^j :=
      sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hbin q hq).2 (count_error_minorant (hqpos q hq))
    _ = (∑ q ∈ S, E x (D*q))*(log x)^j := (sum_mul ..).symm
    _ ≤ C*x/(log x)^((j:ℝ)+a)*(log x)^j :=
      mul_le_mul_of_nonneg_right (h'.trans (bv x hx)) (by positivity)
    _ = _ := by rw [rpow_add L, rpow_natCast,rpow_natCast]; field_simp

theorem bins_saving (k a : ℕ) (ha : 0 < a) (J : ℕ) :
    Saving k a (fun x D q => ∃ j ≤ J, bin k a j x D q) := by
  induction J with
  | zero => simpa [Saving] using bin_saving k a 0 ha
  | succ n ih =>
    have eq : (fun x D q => ∃ j ≤ n+1, bin k a j x D q) =
        (fun x D q => (∃ j ≤ n, bin k a j x D q) ∨ bin k a (n+1) x D q) := by
      funext x D q
      apply propext
      constructor
      · rintro ⟨j,hj,hb⟩
        rcases hj.eq_or_lt with rfl|lt
        · exact .inr hb
        · exact .inl ⟨j,by omega,hb⟩
      · rintro (⟨j,hj,hb⟩|hb)
        · exact ⟨j,by omega,hb⟩
        · exact ⟨n+1,le_rfl,hb⟩
    rw [eq]
    exact ih.union (bin_saving k a (n+1) ha)

theorem saving (k a : ℕ) (ha : 0 < a) : Saving k a (acceptable k a) :=
  Saving.union (p:=covered k a) (Scheme13LogBV.log_saving k a ha)
    (bins_saving k a ha (exponent k a))

lemma length {x D q : ℕ} (hx : 2 < x) (h : acceptable k a x D q) : D*q ≤ x := by
  rcases h with h|⟨j,_,h⟩
  · exact covered_length hx h
  · exact h.1.trans (cut_le hx (by positivity))

lemma first_bin (L v : ℝ) (hL : 1 ≤ L) (hv : 1 ≤ v) (M : ℕ) (h : v ≤ L^M) :
    ∃ j ≤ M, v ≤ L^j ∧ L^j ≤ v*L := by
  have ex : ∃ j : ℕ, v ≤ L^j := ⟨M,h⟩
  let j := Nat.find ex
  refine ⟨j,Nat.find_min' ex h,Nat.find_spec ex,?_⟩
  rcases Nat.eq_zero_or_pos j with hj|hj
  · rw [hj,pow_zero]
    exact one_le_mul_of_one_le_of_one_le hv hL
  · have lt : L^(j-1) < v := lt_of_not_ge (Nat.find_min ex (show j-1 < j by omega))
    have re : L^j = L^(j-1)*L := by rw [← pow_succ,Nat.sub_add_cancel hj]
    rw [re]
    exact mul_le_mul_of_nonneg_right lt.le (zero_le_one.trans hL)

/-- A residual term must exceed both the common logarithmic threshold
and the weight-dependent threshold. -/
theorem residual {x D q : ℕ} (hx : 2 < x) (hk : 0 < k) (hqx : D*q ≤ x)
    (h : ¬acceptable k a x D q) :
    cut (exponent k a) x < D*q ∧ (3:ℝ)^q.primeFactors.card < (log x)^(3*k+a) ∧
    (x:ℝ)^(1/2:ℝ) < (D*q:ℕ) * (k:ℝ)^q.primeFactors.card * (log x)^(a+6) := by
  have b := outside (k:=k) (a:=a) (x:=x) (D:=D) (q:=q) (fun u => h (.inl u))
  refine ⟨b.1,b.2 hqx,?_⟩
  have hl := Scheme13LogBV.log_one hx
  have lp : 0 < log x := zero_lt_one.trans_le hl
  let n := q.primeFactors.card
  let m := Nat.log 3 k + 1
  have hk3 : k ≤ 3^m := (Nat.lt_pow_succ_log_self (by decide : 1<3) k).le
  have hk' : 1 ≤ (k:ℝ)^n := one_le_pow₀ (by exact_mod_cast hk)
  have ht : (k:ℝ)^n ≤ (log x)^(exponent k a) := by
    calc
      _ ≤ ((3:ℝ)^m)^n := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk3) _
      _ = ((3:ℝ)^n)^m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm m n]
      _ ≤ ((log x)^(3*k+a))^m := pow_le_pow_left₀ (by positivity) (b.2 hqx).le _
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hl (by unfold exponent loss m; omega)
  obtain ⟨j,hj,hb,hc⟩ := first_bin _ _ hl hk' _ ht
  by_contra! small
  apply h
  refine .inr ⟨j,hj,?_,hb⟩
  apply Nat.le_floor
  refine (le_div_iff₀ (rpow_pos_of_pos lp _)).mpr ?_
  have eq : (log x)^((j:ℝ)+a+5) = (log x)^j * (log x)^(a+5) := by
    rw [← show ((j+(a+5):ℕ):ℝ) = (j:ℝ)+a+5 by push_cast; ring,rpow_natCast,pow_add]
  rw [eq]
  refine le_trans ?_ small
  calc
    _ ≤ ((D*q:ℕ):ℝ) * (((k:ℝ)^n * log x) * (log x)^(a+5)) := by gcongr
    _ = _ := by rw [show a+6=(a+5)+1 by omega, pow_succ _ (a+5)]; unfold n; ring

end
end Erdos287.Scheme13Adaptive
