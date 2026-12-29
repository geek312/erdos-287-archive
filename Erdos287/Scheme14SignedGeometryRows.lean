import Erdos287.Scheme14Language

/-!
An edge contributes a whole arithmetic progression of disjoint pairs.
The only uniform data required from the chosen window are a linear
comparison of the parameter and the target, and two endpoint bounds.
-/
namespace Erdos287.Scheme14
open Finset Filter Real Erdos287GapTheory Scheme5 Scheme13Window
noncomputable section

set_option maxHeartbeats 1200000

variable {K N M U s k a b : ℕ} {c : ℝ}

theorem signed_edge {x y V : ℕ} (hx : 0 < x) (h : x < y) (dv : y-x ∣ x)
    (ex : x*a = V) (ey : y*b = V) (hv : 0 < V) :
    ∃ k s : ℕ, 2 ≤ s ∧ k < s ∧ k*a = s ∧ (k+1)*b = s ∧ (y-x)*s = V := by
  obtain ⟨k,hk⟩ := dv
  have hk' : y = (y-x)*(k+1) := by rw [Nat.mul_succ,← hk];omega
  let s := k*a
  have e : (y-x)*s = V := by rw [show s = k*a from rfl,← mul_assoc,← hk,ex]
  have f : (k+1)*b = s := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt h)
    rw [e,← mul_assoc,← hk',ey]
  have kp : 0 < k := Nat.pos_of_mul_pos_left (hx.trans_eq hk : 0 < (y-x)*k)
  have bp : 0 < b := Nat.pos_of_mul_pos_left (ey.symm ▸ hv : 0 < y*b)
  have ks := Nat.le_mul_of_pos_right (k+1) bp
  rw [f] at ks
  exact ⟨k,s,by omega,by omega,rfl,f,e⟩

theorem signed_scale (up : 0 < U) (r : ℕ) (hr : 10000 ≤ r) (hr' : r ≤ 10100)
    (n₀ : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∃ N : ℕ, n₀ ≤ N ∧ 10000 ≤ N ∧ N ≤ M ∧
      r*(U*N) ≤ 10000*M ∧ 10000*M ≤ (r+4)*(U*N) := by
  filter_upwards [eventually_ge_atTop ((r*U)*(n₀+10000))] with M large
  let N := 10000*M/(r*U)
  have e : 0 < r*U := Nat.mul_pos (by omega) up
  have hn : n₀+10000 ≤ N := (Nat.le_div_iff_mul_le e).mpr
    ((Nat.mul_comm _ _).trans_le (large.trans (by omega)))
  have lo : r*(U*N) ≤ 10000*M := by rw [← mul_assoc]; exact Nat.mul_div_le _ _
  have hi : 10000*M < (N+1)*(r*U) := (Nat.div_lt_iff_lt_mul e).mp (Nat.lt_succ_self N)
  rw [mul_comm (N+1),mul_assoc r, mul_add U,mul_one,mul_add r] at hi
  have d : r*U ≤ 4*(U*N) := by
    rw [mul_comm r U, mul_left_comm 4 U]
    exact Nat.mul_le_mul_left U (by omega)
  have w := (Nat.mul_le_mul_right (U*N) hr).trans lo
  have h := Nat.le_mul_of_pos_left N up
  refine ⟨N, by omega, by omega, by omega,lo,?_⟩
  rw [add_mul];omega

theorem missing_at_scale {p z : ℕ} (hp : p.Prime) (hd : p ∣ z) (hM : M ≤ U*N)
    (hn : B U < N) (hnp : N ≤ p) {S : Finset ℕ}
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) (h : mass S = 1) :
    z ∉ S := by
  have bound : M/p ≤ U :=
    Nat.div_le_of_le_mul (hM.trans ((Nat.mul_le_mul_left U hnp).trans (mul_comm U p).le))
  have hb := (B_mono bound).trans_lt (hn.trans_le hnp)
  intro hz
  have q := (survives hp hS hb).mpr ⟨z,hz,hd⟩
  rw [h] at q
  exact hp.not_dvd_one q

theorem pack_affine (hc : 0 < c) (up : 0 < U) (hn : B U < N) (hm : N ≤ M)
    (ht : M ≤ U*N) (hs : 2 ≤ s) (a₁ : k*a = s) (b₁ : (k+1)*b = s)
    (Z : Finset ℕ) (hz : Size K c N Z.card)
    (data : ∀ n ∈ Z, N ≤ n ∧ (a*n+1).Prime ∧ (b*n+1).Prime ∧
      36790*M ≤ 100000*(s*n+k) ∧ s*n+k < M) :
    Pack K (c/(U*2^(17*K))) M := by
  have hn' : 0 < N := (Nat.zero_le _).trans_lt hn
  have hm' := hn'.trans_le hm
  have sp : 0 < s := by omega
  let f := fun n : ℕ => s*n+k
  have inc : StrictMono f := fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h sp) k
  have nsq : N ≤ M^2 := hm.trans (by rw [sq]; exact Nat.le_mul_of_pos_left _ hm')
  refine ⟨Z.image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inc.injective]
    exact hz.move hc hn' hm' up ht nsq
  · intro z hz hz'
    obtain ⟨n,_,rfl⟩ := mem_image.mp hz
    obtain ⟨m,_,h⟩ := mem_image.mp hz'
    have nm : n < m := inc.lt_iff_lt.mp (by omega)
    have h' := Nat.mul_le_mul_left s nm
    rw [Nat.mul_succ] at h'
    unfold f at h
    omega
  · intro z hz
    obtain ⟨n,hnz,rfl⟩ := mem_image.mp hz
    obtain ⟨lo,p,q,x,y⟩ := data n hnz
    refine ⟨?_, y, ?_⟩
    · have l : (36790:ℝ)*M ≤ 100000*(f n:ℝ) := by exact_mod_cast x
      have hM : 0 < (M:ℝ) := by positivity
      have e := mul_le_mul_of_nonneg_left Real.exp_one_gt_d9.le
        (Nat.cast_nonneg (α:=ℝ) (f n))
      exact (div_lt_iff₀ (exp_pos _)).mpr (by linarith only [e,l,hM])
    · intro S hS h
      have a₀ : 0 < a := Nat.pos_of_mul_pos_left (a₁.symm ▸ sp : 0 < k*a)
      have b₀ : 0 < b := Nat.pos_of_mul_pos_left (b₁.symm ▸ sp : 0 < (k+1)*b)
      constructor
      · apply missing_at_scale p _ ht hn (by have := Nat.le_mul_of_pos_left n a₀;omega) hS h
        exact ⟨k,by unfold f;rw [mul_comm _ k,mul_add, ← mul_assoc,a₁,mul_one]⟩
      · apply missing_at_scale q _ ht hn (by have := Nat.le_mul_of_pos_left n b₀;omega) hS h
        exact ⟨k+1,by unfold f;rw [mul_comm _ (k+1),mul_add, ← mul_assoc,b₁,mul_one,← add_assoc]⟩

end
end Erdos287.Scheme14
