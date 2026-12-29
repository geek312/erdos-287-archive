import Erdos287GapTheory.GuidedConstellation

namespace Erdos287GapTheory.Constellation

private noncomputable def selectOffset (S : Set ℝ) (v t d : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ z, d ≤ z ∧ z ≤ d+t ∧ v-z ∈ S then h.choose else d

private theorem select_spec {S : Set ℝ} {v t d : ℝ}
    (h : ∃ z, d ≤ z ∧ z ≤ d+t ∧ v-z ∈ S) :
    d ≤ selectOffset S v t d ∧ selectOffset S v t d ≤ d+t ∧
      v-selectOffset S v t d ∈ S := by
  simpa [selectOffset,dif_pos h] using h.choose_spec

private noncomputable def offsets (S : Set ℝ) (v t : ℝ) (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => selectOffset S v t (B (r+1)+(r+1:ℕ)*offsets S v t B r)

/-- If every t-window below the anchor meets S, recursively choose points in S
whose logarithmic distances accommodate the growth of the lcm. -/
theorem log_targets {S : Set ℝ} {v l t : ℝ} {k : ℕ} (ht : 0 < t) (hv : v ∈ S)
    (room : l+3*(k.factorial:ℝ)*t ≤ v)
    (dense : ∀ x : ℝ, l ≤ x → x+t ≤ v → ∃ y ∈ S, x ≤ y ∧ y ≤ x+t)
    (B : ℕ → ℝ) (hB : ∀ j ≤ k, 0 ≤ B j ∧ B j ≤ t/2) :
    ∃ z : ℕ → ℝ, z 0=0 ∧ (∀ r ≤ k, v-z r ∈ S ∧ 0 ≤ z r ∧
      z r ≤ (3*(r.factorial:ℝ)-3/2)*t) ∧
      ∀ r < k, B (r+1)+(r+1:ℕ)*z r ≤ z (r+1) := by
  let z := offsets S v t B
  have h0 : z 0 = 0 := rfl
  have H (r : ℕ) (hr : r ≤ k) : (v-z r ∈ S ∧ 0 ≤ z r ∧
      z r ≤ (3*(r.factorial:ℝ)-3/2)*t) ∧
      (∀ j < r, B (j+1)+(j+1:ℕ)*z j ≤ z (j+1)) := by
    induction r with
    | zero =>
      rw [h0]
      refine ⟨⟨by simpa using hv, le_rfl, ?_⟩,by simp⟩
      norm_num; linarith
    | succ r ih =>
      obtain ⟨⟨_,hpos,hs⟩,hsteps⟩ := ih (by omega)
      obtain ⟨hc,hc'⟩ := hB (r+1) hr
      let d : ℝ := B (r+1)+(r+1:ℕ)*z r
      have hd : 0 ≤ d := add_nonneg hc (mul_nonneg (by positivity) hpos)
      have hb : d+t ≤ (3*((r+1).factorial:ℝ)-3/2)*t := by
        dsimp [d]
        cases r with
        | zero => rw [h0]; norm_num; linarith
        | succ r =>
          rw [Nat.factorial_succ (r+1)]
          push_cast at *
          have hm := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ (r+1)+1)
          nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) ht.le]
      have hfact : (((r+1).factorial:ℕ):ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hr
      have hfit := mul_le_mul_of_nonneg_right hfact ht.le
      obtain ⟨y,hy,hy₁,hy₂⟩ := dense (v-d-t) (by nlinarith) (by linarith)
      have hex : ∃ x, d ≤ x ∧ x ≤ d+t ∧ v-x ∈ S :=
        ⟨v-y,by linarith,by linarith,by simpa using hy⟩
      have hh := select_spec hex
      change d ≤ z (r+1) ∧ z (r+1) ≤ d+t ∧ v-z (r+1) ∈ S at hh
      refine ⟨⟨hh.2.2,hd.trans hh.1,hh.2.1.trans hb⟩,?_⟩
      intro j hj
      by_cases h : j = r
      · subst j; exact hh.1
      · exact hsteps _ (by omega)
  exact ⟨z,h0,fun r hr => (H r hr).1,(H k le_rfl).2⟩

/-- Translate the additive logarithmic targets into a single tree with every
difference layer in the prescribed multiplicative interval. -/
theorem log_embedding {S : Set ℝ} {v l t : ℝ} {k : ℕ} (ht : 0 < t) (hv : v ∈ S)
    (room : l+3*(k.factorial:ℝ)*t ≤ v)
    (dense : ∀ x : ℝ, l ≤ x → x+t ≤ v → ∃ y ∈ S, x ≤ y ∧ y ≤ x+t)
    (margin : Real.log 100+(k:ℝ)*Real.log (51/50) ≤ t/2) :
    ∃ z : ℕ → ℝ, ∃ q : ℕ → ℕ, (∀ j,100 ≤ q j) ∧
      ∀ r ≤ k, v-z r ∈ S ∧ z r ≤ (3*(r.factorial:ℝ)-3/2)*t ∧
        ∀ d ∈ D q r, Real.exp (z r) ≤ d ∧ (d:ℝ) ≤ 51/50*Real.exp (z r) := by
  let B := fun j : ℕ => Real.log 100+(j:ℝ)*Real.log (51/50)
  have hlog : 0 ≤ Real.log (51/50) := Real.log_nonneg (by norm_num)
  have hB (j : ℕ) (hj : j ≤ k) : 0 ≤ B j ∧ B j ≤ t/2 := by
    refine ⟨add_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg (by positivity) hlog),?_⟩
    have hm := mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ k) hlog
    dsimp [B]
    linarith
  obtain ⟨z,hz,hS,hstep⟩ := log_targets ht hv room dense B hB
  let U := fun j => Real.exp (z j)
  have hinit : U 0 = 1 := by simp [U,hz]
  have growth (j : ℕ) (hj : j<k) : 100*((51/50:ℝ)*U j)^(j+1) ≤ U (j+1) := by
    have hh := Real.exp_le_exp.mpr (hstep j hj)
    change Real.exp ((Real.log 100+((j+1:ℕ):ℝ)*Real.log (51/50))+((j+1:ℕ):ℝ)*z j) ≤ _ at hh
    rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<100),
      Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<51/50)] at hh
    simpa only [U,mul_pow,mul_assoc] using hh
  refine ⟨z,guidedQ U,guidedQ_ge U,fun r hr => ⟨(hS r hr).1,(hS r hr).2.2,?_⟩⟩
  exact prescribed_layers U hinit r (fun j hj => growth j (lt_of_lt_of_le hj hr))

end Erdos287GapTheory.Constellation
