import Erdos287.Scheme13ExpThird
import Erdos287.Scheme13ClosedGRHFar

/-! A single rounded window for consecutive profiles. The floor error and
the additive site term are charged separately. -/
namespace Erdos287.Scheme14
open Finset Filter Real Scheme5 Scheme9Isolation Scheme12ExplicitFar
open Scheme13Near Scheme13Omission
noncomputable section
set_option maxHeartbeats 1600000

variable {N₀ U M n x Δ r t : ℕ}

def trialStart (U M : ℕ) := 3999*(2*M)/(4000*U)

theorem trial_bounds (pu : 0 < U) (hm : 1000000*U ≤ M)
    (hn : U*(N₀+BThreshold U+1) ≤ M) :
    N₀ ≤ trialStart U M ∧ BThreshold U < trialStart U M ∧
    ∀ n ∈ sampleWindow (trialStart U M), M < U*n ∧
      3999*(2*M) ≤ 4000*(U*n) + 4000*U ∧ 40000000*(U*n) ≤ 39993999*(2*M) := by
  let N := trialStart U M
  have low : 3999*(2*M) < 4000*(U*N) + 4000*U := by
    have a := Nat.lt_mul_div_succ (3999*(2*M)) (show 0<4000*U by positivity)
    dsimp [N,trialStart]
    rw [Nat.mul_succ, Nat.mul_assoc] at a
    exact a
  have high : 4000*(U*N) ≤ 3999*(2*M) := by
    dsimp [N,trialStart];rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have big : U*(N₀+BThreshold U+1) ≤ U*N := by omega
  have large := Nat.le_of_mul_le_mul_left big pu
  change N₀ ≤ N ∧ BThreshold U < N ∧ ∀ n ∈ sampleWindow N, _
  refine ⟨by omega,by omega,?_⟩
  intro n h
  obtain ⟨nl,nr⟩ := mem_Icc.mp h
  have hi : 10000*n ≤ 10001*N := by omega
  have lo := Nat.mul_le_mul_left U nl
  have up := Nat.mul_le_mul_left U hi
  rw [Nat.mul_left_comm, Nat.mul_left_comm U 10001] at up
  omega

theorem common_hit (pu : 0 < U) (dp : 0 < Δ) (hm : 1000000*U ≤ M)
    (hn : U*(N₀+BThreshold U+1) ≤ M)
    (mem : n ∈ sampleWindow (trialStart U M)) (lb : 2 ≤ x) (ub : x ≤ 8)
    (rp : 0 < r) (tp : 0 < t) (ru : r ≤ U)
    (dr : r ∣ U*Δ) (dt : t ∣ U*Δ)
    (sp : (t-r) ∣ r ∧ 9999*(x*Δ) ≤ 10000*(t-r) ∧ 10000*(t-r) ≤ 10001*(x*Δ))
    (pr : Nat.Prime (U*Δ/r*n+1)) (pt : Nat.Prime (U*Δ/t*n+1)) :
    ∃ z : ℕ, 9996*(2*M) ≤ 10000*(x*z) ∧ z < M ∧ Missing M z := by
  obtain ⟨_,small,f⟩ := trial_bounds pu hm hn
  obtain ⟨size,low,high⟩ := f n mem
  let q := t-r
  obtain ⟨dv,hlo,hhi⟩ := sp
  have qp : 0 < q := by
    have := Nat.mul_pos (show 0 < x by omega) dp
    unfold q;omega
  obtain ⟨k,hk⟩ := dv
  change r = q*k at hk
  have hk' : t = q*(k+1) := by
    rw [Nat.mul_succ,← hk];dsimp [q] at qp ⊢;omega
  have ku : k ≤ U := (Nat.le_mul_of_pos_left k qp).trans (hk ▸ ru)
  let s := k*(U*Δ/r)
  have hs : q*s = U*Δ := by
    dsimp only [s]; rw [← Nat.mul_assoc,← hk];exact Nat.mul_div_cancel' dr
  have hs' : (k+1)*(U*Δ/t) = s := by
    apply Nat.eq_of_mul_eq_mul_left qp
    rw [hs,← Nat.mul_assoc,← hk'];exact Nat.mul_div_cancel' dt
  change 9999 * (x * Δ) ≤ 10000*q at hlo
  change 10000*q ≤ 10001 * (x * Δ) at hhi
  have a := Nat.mul_le_mul_right s hlo
  have b := Nat.mul_le_mul_right s hhi
  rw [Nat.mul_assoc 10000, hs, Nat.mul_assoc 9999, Nat.mul_assoc x,
    Nat.mul_comm Δ, ← Nat.mul_assoc x, ← Nat.mul_assoc 9999 (x*s), ← Nat.mul_assoc 10000 U] at a
  rw [Nat.mul_assoc 10000, hs, Nat.mul_assoc 10001, Nat.mul_assoc x,
    Nat.mul_comm Δ, ← Nat.mul_assoc x, ← Nat.mul_assoc 10001 (x*s), ← Nat.mul_assoc 10000 U] at b
  have l := Nat.mul_le_mul_right n (Nat.le_of_mul_le_mul_right a dp)
  have u := Nat.mul_le_mul_right n (Nat.le_of_mul_le_mul_right b dp)
  rw [Nat.mul_assoc,Nat.mul_assoc x,Nat.mul_assoc 10000] at l
  rw [Nat.mul_assoc,Nat.mul_assoc 10001,Nat.mul_assoc x] at u
  have hi := Nat.mul_le_mul ub ku
  refine ⟨s*n+k,?_,?_,?_⟩
  · rw [Nat.mul_add x]
    omega
  · have two := Nat.mul_le_mul_right M lb
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    rw [Nat.mul_add]
    omega
  · intro A ha ma
    have avoid (v : ℕ) (vp : 0 < v) (dv : v ∣ U*Δ) (p : Nat.Prime (U*Δ/v*n+1)) :
        ∀ a ∈ A, ¬ (U*Δ/v*n+1 ∣ a) := by
      have sp := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos pu dp) dv) vp
      have le := Nat.le_mul_of_pos_left n sp
      have bound := Nat.mul_le_mul_left U le
      have nl := (mem_Icc.mp mem).1
      apply prime_multiple_excluded ha p (C:=U) pu _ (by omega)
      rw [Nat.add_mul,Nat.mul_add U];omega
    constructor
    · intro h
      exact avoid r rp dr pr _ h ⟨k,by dsimp [s];ring⟩
    · intro h
      exact avoid t tp dt pt _ h ⟨k+1,by rw [← hs'];ring⟩

def Locked (a : ℝ) (M : ℕ) : Prop :=
  ∃ z : ℕ, a*M ≤ z ∧ z < M ∧ Missing M z

theorem locked_hit {a : ℝ} (_ap : 0 < a) (up : a*x ≤ (9996:ℝ)*2/10000) (xp : 0 < x)
    (hit : ∃ z : ℕ, 9996*(2*M) ≤ 10000*(x*z) ∧ z < M ∧ Missing M z) : Locked a M := by
  obtain ⟨z,l,u,v⟩ := hit
  have b : (9996:ℝ)*(2*M) ≤ 10000*(x*(z:ℝ)) := by exact_mod_cast l
  refine ⟨z,?_,u,v⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr xp : (0:ℝ)<x)
  linarith only [b,mul_le_mul_of_nonneg_right up (Nat.cast_nonneg (α:=ℝ) M)]

theorem Locked.low {a : ℝ} (l : Locked a M) {A : Finset ℕ}
    (h : IsExceptionalSet A) (hm : A.max' h.nonempty = M) :
    a*M ≤ (A.min' h.nonempty:ℝ)-1 := by
  subst M
  obtain ⟨_,v,u,m⟩ := l
  exact v.trans (lower_of_miss h m le_rfl u)

theorem Locked.exclude {a r : ℝ} (l : Locked a M) (ap : 0 < a)
    (ar : 1 ≤ a*r*exp 1) {X : ℕ} (h : X ≤ M)
    (lo : r*X ≤ M) (hi : (M:ℝ) ≤ 2*X) : ¬ (ExceptionalMax X ∧ ExceptionalMax M) := by
  rintro ⟨ex,ey⟩
  obtain ⟨z,b,c,miss⟩ := l
  rcases lt_or_ge z X with u|u
  · apply rule_out miss h _ (by exact_mod_cast u) ex
    rw [div_le_iff₀ (exp_pos 1)]
    linarith only [mul_le_mul_of_nonneg_right ar (Nat.cast_nonneg (α:=ℝ) X),
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left lo ap.le).trans b) (exp_pos 1).le]
  · apply rule_out miss le_rfl _ (by exact_mod_cast c) ey
    rw [div_le_iff₀ (exp_pos 1)]
    exact hi.trans (by rw [mul_comm (z:ℝ)];gcongr;linarith [exp_one_gt_d9])

end
end Erdos287.Scheme14

